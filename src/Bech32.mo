// Bech32 (BIP173) and Bech32m (BIP350) strings, and segwit addresses in
// them, following the BIPs' reference implementations. Pure: no state.
//
// encodeSegwit and decodeSegwit, which Address uses, regroup the program's
// bits in the same pass that runs the checksum, without going through
// encode, decode and convertBits, and look characters and values up in
// Nat64 words rather than Blobs. Counters are Nat32: in Motoko a Nat
// addition or comparison costs several times as much. The polymod state is
// a Nat32, which is cheaper to pass to and from `step` than a Nat64, and a
// Nat64 in the two loops that run the step inline.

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

  // The charset's values by character, either case, eight to a word, for
  // characters 0x30 to 0x7f: character c is slot ((c >> 1) & 0x20) |
  // (c & 0x1f), byte slot % 8 of word slot / 8, 0x80 if it isn't in the
  // charset. Digits are slots 16 to 25 and letters 33 to 58.
  let VALUES2 : Nat64 = 0x1e1a_1415_110a_800f; // 0 - 2 3 4 5 6 7
  let VALUES3 : Nat64 = 0x8080_8080_8080_0507; // 8 9 - - - - - -
  let VALUES4 : Nat64 = 0x0809_190d_1880_1d80; // - a - c d e f g
  let VALUES5 : Nat64 = 0x8013_1b1f_1612_8017; // h - j k l m n -
  let VALUES6 : Nat64 = 0x0e0c_1c0b_1003_0001; // p q r s t u v w
  let VALUES7 : Nat64 = 0x8080_8080_8002_0406; // x y z - - - - -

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

  // One step of BIP173's `bech32_polymod`. The loops of encodeSegwitSlice
  // and decodeInto repeat it inline: a call adds about a third.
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

  // The polymod state after the expansion of `h` (BIP173's
  // `bech32_hrp_expand`). BAD_LENGTH unless `h` has 1 to 83 characters,
  // BAD_CHARACTER unless they are of codes 33 to 126 and not uppercase.
  // "bc", "tb" and "bcrt" come from constants.
  func hrpState(h : Blob) : Nat32 {
    let n = h.size();
    if (n == 2) {
      if (h[0] == 0x62 and h[1] == 0x63) return 0x231_8043; // bc
      if (h[0] == 0x74 and h[1] == 0x62) return 0x231_8282; // tb
    } else if (n == 4 and h == ("bcrt" : Blob)) return 0x1775_e10d;
    if (n < 1 or n > 83) return BAD_LENGTH;
    var chk : Nat32 = 1;
    for (c in h.values()) {
      if (c < 33 or c > 126 or (c >= 0x41 and c <= 0x5a)) return BAD_CHARACTER;
      chk := step(chk, n32(c >> 5));
    };
    chk := step(chk, 0);
    for (c in h.values()) chk := step(chk, n32(c & 31));
    chk;
  };

  // The output for `hrp`: room for `values` 5-bit values and the checksum,
  // the hrp and the separator '1' written, and the hrp's polymod state.
  // Traps on an invalid hrp.
  func start(hrp : Text, values : Nat) : ([var Nat8], Nat32) {
    let h = hrp.encodeUtf8();
    let chk = hrpState(h);
    if (chk == BAD_LENGTH) Runtime.trap("Bech32.encode: hrp length");
    if (chk == BAD_CHARACTER) Runtime.trap("Bech32.encode: hrp character");
    let n = h.size();
    let out = VarArray.repeat<Nat8>(0, n + 1 + values + 6);
    var i = 0;
    while (i < n) { out[i] := h[i]; i += 1 };
    out[n] := 0x31; // '1'
    (out, chk);
  };

  // The six checksum characters for state `chk` after the data, at the
  // end of `out`, and `out` as Text.
  func finish(out : [var Nat8], chk : Nat32, encoding : Encoding) : Text {
    var c = chk;
    var k : Nat32 = 0;
    while (k < 6) { c := step(c, 0); k +%= 1 };
    c ^= constant(encoding);
    let at = out.size() - 6 : Nat;
    k := 0;
    while (k < 6) {
      out[at + k.toNat()] := CHARSET[((c >> (25 -% 5 *% k)) & 31).toNat()];
      k +%= 1;
    };
    ascii(out);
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
    let (out, chk0) = start(hrp, data.size());
    var chk = chk0;
    var o = (out.size() - data.size() - 6 : Nat).toNat32();
    for (v in data.values()) {
      if (v > 31) Runtime.trap("Bech32.encode: value above 31");
      chk := step(chk, n32(v));
      out[o.toNat()] := CHARSET[v.toNat()];
      o +%= 1;
    };
    finish(out, chk, encoding);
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
    if (offset + length > bytes.size()) Runtime.trap("Bech32.encodeSegwitSlice: out of range");
    let values = 1 + (length * 8 + 4) / 5;
    let (out, chk0) = start(hrp, values);
    var chk = chk0.toNat64();
    var o = (out.size() - values - 6 : Nat).toNat32(); // the next character
    // The version, then the program's bits five at a time (BIP173's
    // `convertbits` with padding): the low `bits` bits of `acc` are next.
    var acc = n64(version);
    var bits : Nat64 = 5;
    var p = offset.toNat32();
    let end = (offset + length).toNat32();
    loop {
      while (bits >= 5) {
        bits -%= 5;
        let v = (acc >> bits) & 31;
        let b = chk >> 25;
        chk := ((chk & 0x1ff_ffff) << 5) ^ v;
        if (b & 1 != 0) chk ^= 0x3b6a_57b2;
        if (b & 2 != 0) chk ^= 0x2650_8e6d;
        if (b & 4 != 0) chk ^= 0x1ea1_19fa;
        if (b & 8 != 0) chk ^= 0x3d42_33dd;
        if (b & 16 != 0) chk ^= 0x2a14_62b3;
        let w = if (v < 16) { if (v < 8) CHARS0 else CHARS1 } else { if (v < 24) CHARS2 else CHARS3 };
        out[o.toNat()] := ((w >> ((v & 7) << 3)) & 0xff).toNat32().toNat16().toNat8();
        o +%= 1;
      };
      if (p < end) {
        acc := (acc << 8) | bytes[p.toNat()].toNat16().toNat32().toNat64();
        bits +%= 8;
        p +%= 1;
      } else if (bits > 0) {
        acc <<= 5 -% bits; // the last group, zero-padded
        bits := 5;
      } else return finish(out, chk.toNat32(), if (version == 0) #bech32 else #bech32m);
    };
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
    var chk = state.toNat64();
    // The hrp, the separator, the version, the program, 6 checksum values.
    if (n < hn + 8) return null;
    let m = n - hn - 8 : Nat; // the program's 5-bit values
    let len = m * 5 / 8;
    if (len < 2 or len > 40 or m * 5 % 8 >= 5) return null;
    var lower = false;
    var upper = false;
    var i = 0;
    while (i < hn) {
      let c = s[i];
      if (c >= 0x41 and c <= 0x5a) upper := true else if (c >= 0x61 and c <= 0x7a) lower := true;
      if ((if (c >= 0x41 and c <= 0x5a) c + 0x20 else c) != h[i]) return null;
      i += 1;
    };
    if (s[hn] != 0x31) return null;
    // The version, then the program's values regrouped into bytes (the
    // low `bits` bits of `acc` are left over), then the checksum.
    let out = VarArray.repeat<Nat8>(0, at + len);
    var o = at.toNat32();
    var version : Nat64 = 0;
    var acc : Nat64 = 0;
    var bits : Nat64 = 0;
    let first = (hn + 1).toNat32();
    let programEnd = (n - 6 : Nat).toNat32();
    var j = first;
    let n32 = n.toNat32();
    while (j < n32) {
      let c = s[j.toNat()];
      if (c < 0x30 or c >= 0x80) return null;
      let x = c.toNat16().toNat32().toNat64();
      let slot = ((x >> 1) & 0x20) | (x & 0x1f);
      let w = if (slot < 48) { if (slot < 24) VALUES2 else if (slot < 32) VALUES3 else if (slot < 40) VALUES4 else VALUES5 } else { if (slot < 56) VALUES6 else VALUES7 };
      let v = (w >> ((slot & 7) << 3)) & 0xff;
      if (v == 0x80) return null;
      if (c >= 0x61) lower := true else if (c >= 0x41) upper := true;
      let b = chk >> 25;
      chk := ((chk & 0x1ff_ffff) << 5) ^ v;
      if (b & 1 != 0) chk ^= 0x3b6a_57b2;
      if (b & 2 != 0) chk ^= 0x2650_8e6d;
      if (b & 4 != 0) chk ^= 0x1ea1_19fa;
      if (b & 8 != 0) chk ^= 0x3d42_33dd;
      if (b & 16 != 0) chk ^= 0x2a14_62b3;
      if (j == first) version := v else if (j < programEnd) {
        acc := (acc << 5) | v;
        bits +%= 5;
        if (bits >= 8) {
          bits -%= 8;
          out[o.toNat()] := ((acc >> bits) & 0xff).toNat32().toNat16().toNat8();
          o +%= 1;
        };
      };
      j +%= 1;
    };
    if (lower and upper) return null;
    if (acc & ((1 << bits) - 1) != 0) return null; // non-zero padding
    if (version > 16) return null;
    if (chk != (if (version == 0) 1 else 0x2bc8_30a3)) return null; // Bech32 for version 0, Bech32m for the others
    if (version == 0 and len != 20 and len != 32) return null;
    ?(n8(version), out);
  };

};
