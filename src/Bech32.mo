// Bech32 (BIP173) and Bech32m (BIP350) strings, and segwit addresses in
// them, following the BIPs' reference implementations. Pure: no state.
//
// encodeSegwit and decodeSegwit, which Address uses, don't go through
// encode, decode and convertBits. They regroup the program's bits straight
// into the output while running the checksum, five bytes (eight
// characters) a step, take the polymod state of the common hrps from
// constants, and look characters and values up in Nat64 words rather than
// Blobs. Counters are Nat32: in Motoko a Nat addition or comparison costs
// several times as much. The polymod state is a Nat32, which is cheaper to
// pass to and from `step` than a Nat64, and a Nat64 where the step runs
// inline.

import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Nat16 "mo:core/Nat16";
import Nat32 "mo:core/Nat32";
import Nat64 "mo:core/Nat64";
import Runtime "mo:core/Runtime";
import Text "mo:core/Text";
import VarArray "mo:core/VarArray";

module {

  public type Encoding = { #bech32; #bech32m };

  // BIP173's limit on the whole string.
  public let MAX_LENGTH : Nat = 90;

  let CHARSET : Blob = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";

  // CHARSET eight characters to a word: value v is byte v % 8 (from the
  // least significant) of word v / 8. A character without a Blob read.
  let CHARS0 : Nat64 = 0x3878_3979_727a_7071; // q p z r y 9 x 8
  let CHARS1 : Nat64 = 0x3077_6476_7432_6667; // g f 2 t v d w 0
  let CHARS2 : Nat64 = 0x686b_3435_6e6a_3373; // s 3 j n 5 4 k h
  let CHARS3 : Nat64 = 0x6c37_6175_6d36_6563; // c e 6 m u a 7 l

  // The charset's values by character, either case, eight to a word:
  // character c is slot ((c >> 1) & 0x20) | (c & 0x1f), byte slot % 8 of
  // word slot / 8, 0x80 if it isn't in the charset. Digits are slots 16
  // to 25 and letters 33 to 58; slots 0 to 15 hold no character. Bytes
  // under 0x20 or from 0x80 share slots with characters, so `valueOf`
  // rejects them first, and decodeSegwit flags them by their top 3 bits.
  let NO_VALUES : Nat64 = 0x8080_8080_8080_8080;
  let VALUES2 : Nat64 = 0x1e1a_1415_110a_800f; // 0 - 2 3 4 5 6 7
  let VALUES3 : Nat64 = 0x8080_8080_8080_0507; // 8 9 - - - - - -
  let VALUES4 : Nat64 = 0x0809_190d_1880_1d80; // - a - c d e f g
  let VALUES5 : Nat64 = 0x8013_1b1f_1612_8017; // h - j k l m n -
  let VALUES6 : Nat64 = 0x0e0c_1c0b_1003_0001; // p q r s t u v w
  let VALUES7 : Nat64 = 0x8080_8080_8002_0406; // x y z - - - - -

  // The polymod state after the expanded hrps "bc", "tb" and "bcrt".
  let STATE_BC : Nat32 = 0x231_8043;
  let STATE_TB : Nat32 = 0x231_8282;
  let STATE_BCRT : Nat32 = 0x1775_e10d;

  // hrpState's results for an invalid hrp; a state is under 2^30.
  let BAD_LENGTH : Nat32 = 0x4000_0000;
  let BAD_CHARACTER : Nat32 = 0x8000_0000;

  // The constant the checksum polymod must leave (BIP350).
  func constant(e : Encoding) : Nat32 {
    switch (e) {
      case (#bech32) 1;
      case (#bech32m) 0x2bc8_30a3;
    };
  };

  func n64(b : Nat8) : Nat64 = b.toNat16().toNat32().toNat64();

  func n8(x : Nat64) : Nat8 = x.toNat32().toNat16().toNat8();

  func n32(b : Nat8) : Nat32 = b.toNat16().toNat32();

  // One step of BIP173's `bech32_polymod`. putChecksum and the loops over
  // the program in encodeSegwit and decodeSegwit repeat it inline: a call
  // adds about a third.
  func step(chk : Nat32, v : Nat32) : Nat32 {
    let b = chk >> 25;
    var c = ((chk & 0x1ff_ffff) << 5) ^ v;
    if (b & 1 != 0) c ^= 0x3b6a_57b2;
    if (b & 2 != 0) c ^= 0x2650_8e6d;
    if (b & 4 != 0) c ^= 0x1ea1_19fa;
    if (b & 8 != 0) c ^= 0x3d42_33dd;
    if (b & 16 != 0) c ^= 0x2a14_62b3;
    c;
  };

  // The character of 5-bit value `v`.
  func charOf(v : Nat64) : Nat64 {
    let w = if (v < 16) { if (v < 8) CHARS0 else CHARS1 } else {
      if (v < 24) CHARS2 else CHARS3;
    };
    (w >> ((v & 7) << 3)) & 0xff;
  };

  // The 5-bit value of character `c`, either case; 0x80 if it isn't in
  // the charset.
  func valueOf(c : Nat64) : Nat64 {
    if (c < 0x20 or c >= 0x80) return 0x80;
    let slot = ((c >> 1) & 0x20) | (c & 0x1f);
    let w = if (slot < 32) { if (slot < 16) NO_VALUES else if (slot < 24) VALUES2 else VALUES3 } else {
      if (slot < 48) { if (slot < 40) VALUES4 else VALUES5 } else { if (slot < 56) VALUES6 else VALUES7 };
    };
    (w >> ((slot & 7) << 3)) & 0xff;
  };

  // The polymod state after the expansion of `h` (BIP173's
  // `bech32_hrp_expand`: the high three bits of each character, a zero,
  // then the low five bits of each). BAD_LENGTH unless `h` has 1 to 83
  // characters, BAD_CHARACTER unless they are of codes 33 to 126 and not
  // uppercase.
  func hrpState(h : Blob) : Nat32 {
    let n = h.size();
    if (n == 2) {
      let c0 = h[0];
      let c1 = h[1];
      if (c0 == 0x62 and c1 == 0x63) return STATE_BC;
      if (c0 == 0x74 and c1 == 0x62) return STATE_TB;
    } else if (n == 4 and h == ("bcrt" : Blob)) return STATE_BCRT;
    if (n < 1 or n > 83) return BAD_LENGTH;
    let end = n.toNat32();
    var chk : Nat32 = 1;
    var i : Nat32 = 0;
    while (i < end) {
      let c = h[i.toNat()];
      if (c < 33 or c > 126 or (c >= 0x41 and c <= 0x5a)) return BAD_CHARACTER;
      chk := step(chk, n32(c >> 5));
      i +%= 1;
    };
    chk := step(chk, 0);
    i := 0;
    while (i < end) {
      chk := step(chk, n32(h[i.toNat()] & 31));
      i +%= 1;
    };
    chk;
  };

  // `h`, then the separator '1', into `out` from index 0.
  func putHrp(out : [var Nat8], h : Blob) {
    let n32 = h.size().toNat32();
    var i : Nat32 = 0;
    while (i < n32) {
      out[i.toNat()] := h[i.toNat()];
      i +%= 1;
    };
    out[n32.toNat()] := 0x31; // '1'
  };

  // The six checksum characters for state `chk` after the data, into
  // `out` from index `at`: six steps with value 0, the constant, then the
  // state's 30 bits from the top.
  func putChecksum(out : [var Nat8], at : Nat32, chk : Nat64, encoding : Encoding) {
    var c = chk;
    var k : Nat32 = 0;
    while (k < 6) {
      let b = c >> 25;
      c := (c & 0x1ff_ffff) << 5;
      if (b & 1 != 0) c ^= 0x3b6a_57b2;
      if (b & 2 != 0) c ^= 0x2650_8e6d;
      if (b & 4 != 0) c ^= 0x1ea1_19fa;
      if (b & 8 != 0) c ^= 0x3d42_33dd;
      if (b & 16 != 0) c ^= 0x2a14_62b3;
      k +%= 1;
    };
    c ^= constant(encoding).toNat64();
    var chars : Nat64 = 0;
    var shift : Nat64 = 30;
    while (shift > 0) {
      shift -%= 5;
      chars := (chars << 8) | charOf((c >> shift) & 31);
    };
    let (_, _, c0, c1, c2, c3, c4, c5) = Nat64.explode(chars);
    out[at.toNat()] := c0;
    out[(at +% 1).toNat()] := c1;
    out[(at +% 2).toNat()] := c2;
    out[(at +% 3).toNat()] := c3;
    out[(at +% 4).toNat()] := c4;
    out[(at +% 5).toNat()] := c5;
  };

  func ascii(bytes : [var Nat8]) : Text {
    switch (bytes.toBlob().decodeUtf8()) {
      case (?t) t;
      case null Runtime.trap("Bech32: unreachable (pure ASCII)");
    };
  };

  // The string of human-readable part `hrp` (lowercase ASCII, 1 to 83
  // characters of codes 33 to 126) and 5-bit values `data`, with the
  // checksum of `encoding`. Traps on an invalid `hrp` or a value above 31.
  // Doesn't enforce MAX_LENGTH.
  public func encode(hrp : Text, data : [Nat8], encoding : Encoding) : Text {
    let h = hrp.encodeUtf8();
    let hn = h.size();
    var chk = hrpState(h);
    if (chk == BAD_LENGTH) Runtime.trap("Bech32.encode: hrp length");
    if (chk == BAD_CHARACTER) Runtime.trap("Bech32.encode: hrp character");
    let out = VarArray.repeat<Nat8>(0, hn + 1 + data.size() + 6);
    putHrp(out, h);
    var o = (hn + 1).toNat32();
    for (v in data.values()) {
      if (v > 31) Runtime.trap("Bech32.encode: value above 31");
      chk := step(chk, n32(v));
      out[o.toNat()] := CHARSET[v.toNat()];
      o +%= 1;
    };
    putChecksum(out, o, chk.toNat64(), encoding);
    ascii(out);
  };

  // Decode a Bech32 or Bech32m string: (lowercase hrp, 5-bit values
  // without the checksum, encoding), or null if it isn't valid in either
  // (BIP173's `bech32_decode` with BIP350's two constants): longer than
  // MAX_LENGTH, a character outside codes 33–126, mixed case, no
  // separator, an empty hrp, fewer than 6 data characters, a data
  // character outside the charset, or a wrong checksum.
  public func decode(text : Text) : ?(Text, [Nat8], Encoding) {
    let s = text.encodeUtf8();
    if (s.size() > MAX_LENGTH) return null;
    let n = s.size().toNat32();
    var hasLower = false;
    var hasUpper = false;
    var sep = n; // the last '1'; n if there is none
    var i : Nat32 = 0;
    while (i < n) {
      let c = s[i.toNat()];
      if (c < 33 or c > 126) return null;
      if (c >= 0x61 and c <= 0x7a) hasLower := true else if (c >= 0x41 and c <= 0x5a) hasUpper := true else if (c == 0x31) sep := i;
      i +%= 1;
    };
    if (hasLower and hasUpper) return null;
    if (sep == n or sep < 1 or sep +% 7 > n) return null;
    let hrp = VarArray.tabulate<Nat8>(sep.toNat(), func(i) { let c = s[i]; if (c >= 0x41 and c <= 0x5a) c + 0x20 else c });
    var chk = hrpState(hrp.toBlob());
    let values = VarArray.repeat<Nat8>(0, (n -% sep -% 7).toNat());
    i := sep +% 1;
    while (i < n) {
      let c = s[i.toNat()];
      if (c < 0x30) return null; // as in decodeInto; c <= 126 here
      let x = c.toNat16().toNat32().toNat64(); // not n64(c): a call returning a Nat64 costs about 30 more
      let slot = ((x >> 1) & 0x20) | (x & 0x1f);
      let w = if (slot < 48) { if (slot < 24) VALUES2 else if (slot < 32) VALUES3 else if (slot < 40) VALUES4 else VALUES5 } else { if (slot < 56) VALUES6 else VALUES7 };
      let v = ((w >> ((slot & 7) << 3)) & 0xff).toNat32();
      if (v == 0x80) return null;
      chk := step(chk, v);
      if (i +% 6 < n) values[(i -% sep -% 1).toNat()] := v.toNat16().toNat8();
      i +%= 1;
    };
    let encoding = if (chk == constant(#bech32)) #bech32 else if (chk == constant(#bech32m)) #bech32m else return null;
    ?(ascii(hrp), Array.fromVarArray<Nat8>(values), encoding);
  };

  // Regroup bits (BIP173's `convertbits`) from `from`-bit to `to`-bit
  // values. With `pad`, a last partial group is zero-padded; without, a
  // padding of `from` bits or more, or non-zero padding, gives null.
  public func convertBits(values : [Nat8], from : Nat, to : Nat, pad : Bool) : ?[Nat8] {
    let fromBits = from.toNat32();
    let toBits = to.toNat32();
    let maxv : Nat32 = (1 << toBits) - 1;
    let maxAcc : Nat32 = (1 << (fromBits + toBits - 1)) - 1;
    var acc : Nat32 = 0;
    var bits : Nat32 = 0;
    let out = VarArray.repeat<Nat8>(0, (values.size() * from + to - 1) / to);
    var k = 0;
    for (v in values.values()) {
      let x = v.toNat16().toNat32();
      if (x >> fromBits != 0) return null;
      acc := ((acc << fromBits) | x) & maxAcc;
      bits += fromBits;
      while (bits >= toBits) {
        bits -= toBits;
        out[k] := ((acc >> bits) & maxv).toNat16().toNat8();
        k += 1;
      };
    };
    if (pad) {
      if (bits > 0) {
        out[k] := ((acc << (toBits - bits)) & maxv).toNat16().toNat8();
        k += 1;
      };
    } else if (bits >= fromBits or ((acc << (toBits - bits)) & maxv) != 0) {
      return null;
    };
    ?Array.tabulate<Nat8>(k, func(i) = out[i]);
  };

  // ---------------------------------------------------------------------
  // Segwit addresses (BIP173, BIP350).
  // ---------------------------------------------------------------------

  // The address of witness `version` (0–16) and `program`: Bech32 for
  // version 0, Bech32m for the others. Traps on a version above 16 and on
  // an hrp `encode` rejects; the program's length isn't checked.
  public func encodeSegwit(hrp : Text, version : Nat8, program : Blob) : Text = encodeSegwitSlice(hrp, version, program, 0, program.size());

  // `encodeSegwit` of the `length` bytes of `bytes` from `offset`, without
  // copying them out first: Address.fromScript passes the output script.
  // Traps if they aren't all in `bytes`.
  public func encodeSegwitSlice(hrp : Text, version : Nat8, bytes : Blob, offset : Nat, length : Nat) : Text {
    if (version > 16) Runtime.trap("Bech32.encodeSegwit: version above 16");
    let h = hrp.encodeUtf8();
    let hn = h.size();
    let state = hrpState(h);
    if (state == BAD_LENGTH) Runtime.trap("Bech32.encode: hrp length");
    if (state == BAD_CHARACTER) Runtime.trap("Bech32.encode: hrp character");
    if (offset + length > bytes.size()) Runtime.trap("Bech32.encodeSegwitSlice: out of range");
    let out = VarArray.repeat<Nat8>(0, hn + 2 + (length * 8 + 4) / 5 + 6);
    putHrp(out, h);
    var chk = step(state, n32(version)).toNat64();
    out[hn + 1] := CHARSET[version.toNat()];
    var o = (hn + 2).toNat32(); // the next character
    let pn32 = (offset + length).toNat32(); // the program's end
    var p = offset.toNat32(); // the next program byte
    // Five bytes are eight 5-bit values, the 40 bits of `x` from the top;
    // the last 1 to 4 bytes, zero-padded to five, are 2, 4, 5 or 7.
    while (p < pn32) {
      var x : Nat64 = 0;
      var count : Nat64 = 8;
      if (pn32 -% p >= 5) {
        x := (bytes[p.toNat()].toNat16().toNat32().toNat64() << 32) | (bytes[(p +% 1).toNat()].toNat16().toNat32().toNat64() << 24) | (bytes[(p +% 2).toNat()].toNat16().toNat32().toNat64() << 16) | (bytes[(p +% 3).toNat()].toNat16().toNat32().toNat64() << 8) | bytes[(p +% 4).toNat()].toNat16().toNat32().toNat64();
        p +%= 5;
      } else {
        var bits : Nat64 = 0;
        while (p < pn32) {
          x := (x << 8) | bytes[p.toNat()].toNat16().toNat32().toNat64();
          bits +%= 8;
          p +%= 1;
        };
        x <<= 40 -% bits;
        count := (bits +% 4) / 5;
      };
      var chars : Nat64 = 0; // their characters, the first in the top byte
      var shift : Nat64 = 40;
      let stop = 40 -% count * 5;
      while (shift > stop) {
        shift -%= 5;
        let v = (x >> shift) & 31;
        let b = chk >> 25;
        chk := ((chk & 0x1ff_ffff) << 5) ^ v;
        if (b & 1 != 0) chk ^= 0x3b6a_57b2;
        if (b & 2 != 0) chk ^= 0x2650_8e6d;
        if (b & 4 != 0) chk ^= 0x1ea1_19fa;
        if (b & 8 != 0) chk ^= 0x3d42_33dd;
        if (b & 16 != 0) chk ^= 0x2a14_62b3;
        let w = if (v < 16) { if (v < 8) CHARS0 else CHARS1 } else {
          if (v < 24) CHARS2 else CHARS3;
        };
        chars := (chars << 8) | ((w >> ((v & 7) << 3)) & 0xff);
      };
      // All eight bytes, also after a last group of fewer: the surplus
      // (at most six, as the group has at least two) lands where
      // putChecksum writes next.
      let (c0, c1, c2, c3, c4, c5, c6, c7) = Nat64.explode(chars << ((8 -% count) << 3));
      out[o.toNat()] := c0;
      out[(o +% 1).toNat()] := c1;
      out[(o +% 2).toNat()] := c2;
      out[(o +% 3).toNat()] := c3;
      out[(o +% 4).toNat()] := c4;
      out[(o +% 5).toNat()] := c5;
      out[(o +% 6).toNat()] := c6;
      out[(o +% 7).toNat()] := c7;
      o +%= count.toNat32();
    };
    putChecksum(out, o, chk, if (version == 0) #bech32 else #bech32m);
    ascii(out);
  };

  // (version, program) of a segwit address for human-readable part `hrp`
  // (lowercase), or null (BIP350's reference `decode`): not Bech32 or
  // Bech32m, another hrp, an empty data part, a version above 16, a
  // program under 2 or over 40 bytes, a version-0 program other than 20
  // or 32 bytes, bad padding, or the wrong encoding for the version.
  public func decodeSegwit(hrp : Text, address : Text) : ?(Nat8, Blob) {
    let ?(version, out) = decodeInto(hrp, address, 0) else return null;
    ?(version, out.toBlob());
  };

  // The output script of the segwit address `decodeSegwit` reads
  // (`Script.witness` of its version and program), or null: the program is
  // decoded into the script.
  public func decodeSegwitScript(hrp : Text, address : Text) : ?Blob {
    let ?(version, out) = decodeInto(hrp, address, 2) else return null;
    out[0] := if (version == 0) 0 else 0x50 + version; // OP_0, OP_1 … OP_16
    out[1] := (out.size() - 2 : Nat).toNat8(); // the push of the program
    ?out.toBlob();
  };

  // decodeSegwit's version, and its program from index `at` of an array of
  // `at` more bytes.
  //
  // The same as `decode`, then `convertBits` of the data after the
  // version, in one pass. No character of the charset is '1', so the
  // separator of a valid address is the one right after `hrp`, and the
  // program's length follows from the address's.
  func decodeInto(hrp : Text, address : Text, at : Nat) : ?(Nat8, [var Nat8]) {
    let s = address.encodeUtf8();
    let n = s.size();
    if (n > MAX_LENGTH) return null;
    let h = hrp.encodeUtf8();
    let hn = h.size();
    let state = hrpState(h);
    if (state >= BAD_LENGTH) return null; // no address has this hrp
    // The hrp, the separator, the version, the program, 6 checksum values.
    if (n < hn + 8) return null;
    let m = n - hn - 8 : Nat; // the program's 5-bit values
    let len = m * 5 / 8;
    let padding = (m * 5 % 8).toNat64();
    if (len < 2 or len > 40 or padding >= 5) return null;
    // `flags` collects 0x80 from a character outside the charset, and
    // 0x100 << (its top 3 bits) from each character: 0x400 for uppercase
    // letters, 0x800 for lowercase ones, and 0x100 or 0x1000 and up for
    // bytes under 0x20 or from 0x80.
    var flags : Nat64 = 0;
    // The hrp, in either case.
    let hn32 = hn.toNat32();
    var i : Nat32 = 0;
    while (i < hn32) {
      let c = s[i.toNat()];
      let l = if (c >= 0x41 and c <= 0x5a) { flags |= 0x400; c + 0x20 } else {
        if (c >= 0x61 and c <= 0x7a) flags |= 0x800;
        c;
      };
      if (l != h[i.toNat()]) return null;
      i +%= 1;
    };
    if (s[hn] != 0x31) return null;
    let cv = n64(s[hn + 1]);
    let tv = valueOf(cv);
    flags |= tv | (0x100 << (cv >> 5));
    let version = tv & 31;
    if (version > 16) return null;
    var chk = step(state, version.toNat32()).toNat64();
    i +%= 2;
    let out = VarArray.repeat<Nat8>(0, at + len);
    let len32 = (at + len).toNat32(); // the program's end
    var o = at.toNat32(); // the next program byte
    let n32 = n.toNat32();
    let programEnd = n32 -% 6;
    // The program, then the checksum. The values since the last flush are
    // the low bits of `x`: eight are five bytes, and the last 2, 4, 5 or 7
    // of the program are 1 to 4 bytes and 2, 4, 1 or 3 bits of padding,
    // which must be zero.
    var x : Nat64 = 0;
    var flush = if (i +% 8 < programEnd) i +% 8 else programEnd;
    while (i < n32) {
      // valueOf without the range check: `flags` has it.
      let c = s[i.toNat()].toNat16().toNat32().toNat64();
      let slot = ((c >> 1) & 0x20) | (c & 0x1f);
      let w = if (slot < 32) { if (slot < 16) NO_VALUES else if (slot < 24) VALUES2 else VALUES3 } else {
        if (slot < 48) { if (slot < 40) VALUES4 else VALUES5 } else { if (slot < 56) VALUES6 else VALUES7 };
      };
      let t = (w >> ((slot & 7) << 3)) & 0xff;
      flags |= t | (0x100 << (c >> 5));
      let v = t & 31;
      let b = chk >> 25;
      chk := ((chk & 0x1ff_ffff) << 5) ^ v;
      if (b & 1 != 0) chk ^= 0x3b6a_57b2;
      if (b & 2 != 0) chk ^= 0x2650_8e6d;
      if (b & 4 != 0) chk ^= 0x1ea1_19fa;
      if (b & 8 != 0) chk ^= 0x3d42_33dd;
      if (b & 16 != 0) chk ^= 0x2a14_62b3;
      x := (x << 5) | v;
      i +%= 1;
      if (i == flush) {
        if (len32 -% o >= 5) {
          let (_, _, _, b0, b1, b2, b3, b4) = Nat64.explode(x);
          out[o.toNat()] := b0;
          out[(o +% 1).toNat()] := b1;
          out[(o +% 2).toNat()] := b2;
          out[(o +% 3).toNat()] := b3;
          out[(o +% 4).toNat()] := b4;
          o +%= 5;
        } else {
          if (x & ((1 << padding) - 1) != 0) return null;
          x >>= padding;
          var j = len32;
          while (j > o) {
            j -%= 1;
            out[j.toNat()] := (x & 0xff).toNat32().toNat16().toNat8();
            x >>= 8;
          };
        };
        x := 0;
        // After the program's end, `flush` is behind `i`.
        flush := if (i +% 8 < programEnd) i +% 8 else programEnd;
      };
    };
    if (flags & 0xf180 != 0) return null; // a byte outside the charset
    if (flags & 0xc00 == 0xc00) return null; // mixed case
    if (chk != (if (version == 0) 1 else 0x2bc8_30a3)) return null; // Bech32 for version 0, Bech32m for the others
    if (version == 0 and len != 20 and len != 32) return null;
    ?(n8(version), out);
  };

};
