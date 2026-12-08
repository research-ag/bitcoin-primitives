// @testmode wasi
// Tests for Bech32: BIP173's and BIP350's test vectors (bech32 and
// bech32m strings, segwit addresses), convertBits, round trips, and the
// same results as main's implementation (Model, below). Compiled (wasi):
// the model tests take about a minute in the interpreter.

import { test; suite; expect } "mo:test";
import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Nat "mo:core/Nat";
import Nat16 "mo:core/Nat16";
import Nat32 "mo:core/Nat32";
import Nat8 "mo:core/Nat8";
import Runtime "mo:core/Runtime";
import Text "mo:core/Text";
import VarArray "mo:core/VarArray";

import Bech32 "../src/Bech32";
import Header "../src/Header";
import Script "../src/Script";

func hex(b : Blob) : Text = Header.bytesToHex(b);

func encodingText(e : Bech32.Encoding) : Text = switch (e) {
  case (#bech32) "bech32";
  case (#bech32m) "bech32m";
};

// BIP173: valid Bech32.
let VALID_BECH32 = [
  "A12UEL5L",
  "a12uel5l",
  "an83characterlonghumanreadablepartthatcontainsthenumber1andtheexcludedcharactersbio1tt5tgs",
  "abcdef1qpzry9x8gf2tvdw0s3jn54khce6mua7lmqqqxw",
  "11qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqc8247j",
  "split1checkupstagehandshakeupstreamerranterredcaperred2y9e3w",
  "?1ezyfcl",
];

// BIP350: valid Bech32m (and so invalid Bech32).
let VALID_BECH32M = [
  "A1LQFN3A",
  "a1lqfn3a",
  "an83characterlonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11sg7hg6",
  "abcdef1l7aum6echk45nj3s0wdvt2fg8x9yrzpqzd3ryx",
  "11llllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllludsr8",
  "split1checkupstagehandshakeupstreamerranterredcaperredlc445v",
  "?1v759aa",
];

// BIP173's and BIP350's invalid strings; each is invalid under both
// checksums. (0x80 is written as U+0080, two bytes in UTF-8, both
// outside 33–126.)
let INVALID = [
  " 1nwldj5", // HRP character out of range
  "\u{7f}1axkwrx",
  "\u{80}1eym55h",
  "an84characterslonghumanreadablepartthatcontainsthenumber1andtheexcludedcharactersbio1569pvx", // too long
  "pzry9x0s0muk", // no separator
  "1pzry9x0s0muk", // empty HRP
  "x1b4n0q5v", // invalid data character
  "li1dgmt3", // too short checksum
  "de1lg7wt\u{ff}", // invalid character in checksum
  "A1G7SGD8", // checksum of the uppercase HRP
  "10a06t8", // empty HRP
  "1qzzfhee", // empty HRP
  " 1xj0phk",
  "\u{7f}1g6xzxy",
  "\u{80}1vctc34",
  "an84characterslonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11d6pts4",
  "qyrz8wqd2c9m",
  "1qyrz8wqd2c9m",
  "y1b0jsk6g",
  "lt1igcx5c0",
  "in1muywd",
  "mm1crxm3i",
  "au1s5cgom",
  "M1VUXWEZ",
  "16plkw9",
  "1p2gdwpf",
];

// BIP350: valid segwit addresses (hrp, address, scriptPubKey).
let VALID_SEGWIT : [(Text, Text, Text)] = [
  ("bc", "BC1QW508D6QEJXTDG4Y5R3ZARVARY0C5XW7KV8F3T4", "0014751e76e8199196d454941c45d1b3a323f1433bd6"),
  ("tb", "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7", "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"),
  ("bc", "bc1pw508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7kt5nd6y", "5128751e76e8199196d454941c45d1b3a323f1433bd6751e76e8199196d454941c45d1b3a323f1433bd6"),
  ("bc", "BC1SW50QGDZ25J", "6002751e"),
  ("bc", "bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs", "5210751e76e8199196d454941c45d1b3a323"),
  ("tb", "tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy", "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"),
  ("tb", "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c", "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"),
  ("bc", "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0", "512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"),
];

// BIP350's invalid segwit addresses, then BIP173's (its v1+ addresses,
// valid before BIP350, are Bech32 and so invalid now).
let INVALID_SEGWIT = [
  "tc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq5zuyut", // invalid hrp
  "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqh2y7hd", // Bech32 for v1
  "tb1z0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqglt7rf", // Bech32 for v2
  "BC1S0XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ54WELL", // Bech32 for v16
  "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kemeawh", // Bech32m for v0
  "tb1q0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq24jc47", // Bech32m for v0
  "bc1p38j9r5y49hruaue7wxjce0updqjuyyx0kh56v8s25huc6995vvpql3jow4", // invalid character
  "BC130XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ7ZWS8R", // version 17
  "bc1pw5dgrnzv", // 1-byte program
  "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v8n0nx0muaewav253zgeav", // 41 bytes
  "BC1QR508D6QEJXTDG4Y5R3ZARVARYV98GJ9P", // v0, 16 bytes
  "tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq47Zagq", // mixed case
  "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v07qwwzcrf", // padding over 4 bits
  "tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vpggkg4j", // non-zero padding
  "bc1gmk9yu", // empty data
  "tc1qw508d6qejxtdg4y5r3zarvary0c5xw7kg3g4ty",
  "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t5",
  "BC13W508D6QEJXTDG4Y5R3ZARVARY0C5XW7KN40WF2",
  "bc1rw5uspcuh",
  "bc10w508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7kw5rljs90",
  "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sL5k7",
  "bc1zw508d6qejxtdg4y5r3zarvaryvqyzf3du",
  "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3pjxtptv",
  "bc1pw508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7k7grplx", // BIP173 v1
  "BC1SW50QA3JX3S", // BIP173 v16
  "bc1zw508d6qejxtdg4y5r3zarvaryvg6kdaj", // BIP173 v2
];

// main's src/Bech32.mo at 7ba0e46, as it was before encodeSegwit and
// decodeSegwit went one pass (and encode and decode lost their Nat
// counters): the model that they must equal.
module Model {
    public type Encoding = { #bech32; #bech32m };

    // BIP173's limit on the whole string.
    public let MAX_LENGTH : Nat = 90;

    let CHARSET : Blob = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";

    // ASCII code -> 5-bit value, either case; 0xff outside the charset.
    let REV : Blob = "\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\0f\ff\0a\11\15\14\1a\1e\07\05\ff\ff\ff\ff\ff\ff\ff\1d\ff\18\0d\19\09\08\17\ff\12\16\1f\1b\13\ff\01\00\03\10\0b\1c\0c\0e\06\04\02\ff\ff\ff\ff\ff\ff\1d\ff\18\0d\19\09\08\17\ff\12\16\1f\1b\13\ff\01\00\03\10\0b\1c\0c\0e\06\04\02\ff\ff\ff\ff\ff";

    // The constant the checksum polymod must leave (BIP350).
    func constant(e : Encoding) : Nat32 {
      switch (e) {
        case (#bech32) 1;
        case (#bech32m) 0x2bc8_30a3;
      };
    };

    // One step of BIP173's `bech32_polymod`.
    func step(chk : Nat32, v : Nat8) : Nat32 {
      let b = chk >> 25;
      var c = ((chk & 0x1ff_ffff) << 5) ^ v.toNat16().toNat32();
      if (b & 1 != 0) c ^= 0x3b6a_57b2;
      if (b & 2 != 0) c ^= 0x2650_8e6d;
      if (b & 4 != 0) c ^= 0x1ea1_19fa;
      if (b & 8 != 0) c ^= 0x3d42_33dd;
      if (b & 16 != 0) c ^= 0x2a14_62b3;
      c;
    };

    // The polymod state after the expanded human-readable part (BIP173's
    // `bech32_hrp_expand`), for lowercase ASCII `hrp`.
    func hrpState(hrp : Blob) : Nat32 {
      var chk : Nat32 = 1;
      for (c in hrp.values()) chk := step(chk, c >> 5);
      chk := step(chk, 0);
      for (c in hrp.values()) chk := step(chk, c & 31);
      chk;
    };

    func lower(c : Nat8) : Nat8 = if (c >= 0x41 and c <= 0x5a) c + 0x20 else c;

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
      if (hn < 1 or hn > 83) Runtime.trap("Bech32.encode: hrp length");
      for (c in h.values()) {
        if (c < 33 or c > 126 or (c >= 0x41 and c <= 0x5a)) Runtime.trap("Bech32.encode: hrp character");
      };
      let dn = data.size();
      let out = VarArray.repeat<Nat8>(0, hn + 1 + dn + 6);
      var chk = hrpState(h);
      var i = 0;
      while (i < hn) { out[i] := h[i]; i += 1 };
      out[hn] := 0x31; // '1'
      i := 0;
      while (i < dn) {
        let v = data[i];
        if (v > 31) Runtime.trap("Bech32.encode: value above 31");
        chk := step(chk, v);
        out[hn + 1 + i] := CHARSET[v.toNat()];
        i += 1;
      };
      i := 0;
      while (i < 6) { chk := step(chk, 0); i += 1 };
      chk ^= constant(encoding);
      i := 0;
      while (i < 6) {
        let v = (chk >> (5 * (5 - i : Nat)).toNat32()) & 31;
        out[hn + 1 + dn + i] := CHARSET[v.toNat()];
        i += 1;
      };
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
      let n = s.size();
      if (n > MAX_LENGTH) return null;
      var hasLower = false;
      var hasUpper = false;
      var sep : ?Nat = null;
      var i = 0;
      while (i < n) {
        let c = s[i];
        if (c < 33 or c > 126) return null;
        if (c >= 0x61 and c <= 0x7a) hasLower := true;
        if (c >= 0x41 and c <= 0x5a) hasUpper := true;
        if (c == 0x31) sep := ?i;
        i += 1;
      };
      if (hasLower and hasUpper) return null;
      let ?p = sep else return null;
      if (p < 1 or p + 7 > n) return null;
      let hrp = VarArray.repeat<Nat8>(0, p);
      i := 0;
      while (i < p) { hrp[i] := lower(s[i]); i += 1 };
      var chk = hrpState(hrp.toBlob());
      let values = VarArray.repeat<Nat8>(0, n - p - 1 : Nat);
      i := p + 1;
      while (i < n) {
        let v = REV[s[i].toNat()];
        if (v == 0xff) return null;
        chk := step(chk, v);
        values[i - p - 1 : Nat] := v;
        i += 1;
      };
      let encoding = if (chk == constant(#bech32)) #bech32 else if (chk == constant(#bech32m)) #bech32m else return null;
      let data = Array.tabulate<Nat8>(values.size() - 6 : Nat, func(k) = values[k]);
      ?(ascii(hrp), data, encoding);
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
    // version 0, Bech32m for the others. Traps on a version above 16; the
    // program's length isn't checked.
    public func encodeSegwit(hrp : Text, version : Nat8, program : Blob) : Text {
      if (version > 16) Runtime.trap("Bech32.encodeSegwit: version above 16");
      let ?five = convertBits(program.toArray(), 8, 5, true) else Runtime.trap("Bech32.encodeSegwit: unreachable");
      let data = Array.tabulate<Nat8>(five.size() + 1, func(i) = if (i == 0) version else five[i - 1 : Nat]);
      encode(hrp, data, if (version == 0) #bech32 else #bech32m);
    };

    // (version, program) of a segwit address for human-readable part `hrp`
    // (lowercase), or null (BIP350's reference `decode`): not Bech32 or
    // Bech32m, another hrp, an empty data part, a version above 16, a
    // program under 2 or over 40 bytes, a version-0 program other than 20
    // or 32 bytes, bad padding, or the wrong encoding for the version.
    public func decodeSegwit(hrp : Text, address : Text) : ?(Nat8, Blob) {
      let ?(got, data, encoding) = decode(address) else return null;
      if (got != hrp) return null;
      if (data.size() == 0) return null;
      let version = data[0];
      if (version > 16) return null;
      let rest = Array.tabulate<Nat8>(data.size() - 1 : Nat, func(i) = data[i + 1]);
      let ?program = convertBits(rest, 5, 8, false) else return null;
      let len = program.size();
      if (len < 2 or len > 40) return null;
      if (version == 0 and len != 20 and len != 32) return null;
      if ((version == 0) != (encoding == #bech32)) return null;
      ?(version, program.toBlob());
    };
};

func show(r : ?(Text, [Nat8], Bech32.Encoding)) : Text = switch (r) {
  case (?(h, _, e)) h # " " # encodingText(e);
  case null "null";
};

suite(
  "Bech32.decode",
  func() {
    test(
      "BIP173 strings are Bech32, BIP350 strings Bech32m; both re-encode",
      func() {
        for ((list, enc) in [(VALID_BECH32, #bech32), (VALID_BECH32M, #bech32m)].values()) {
          for (s in list.values()) {
            switch (Bech32.decode(s)) {
              case (?(h, data, e)) {
                expect.text(s # ": " # encodingText(e)).equal(s # ": " # encodingText(enc));
                expect.text(Bech32.encode(h, data, e)).equal(s.toLower());
              };
              case null expect.text(s).equal("(decoded)");
            };
          };
        };
      },
    );

    test(
      "invalid strings of both BIPs fail under both checksums",
      func() {
        for (s in INVALID.values()) expect.text(s # ": " # show(Bech32.decode(s))).equal(s # ": null");
      },
    );

    test(
      "a single changed character fails",
      func() {
        let s = "abcdef1qpzry9x8gf2tvdw0s3jn54khce6mua7lmqqqxw";
        let b = s.encodeUtf8();
        var i = 7;
        while (i < b.size()) {
          let c = Array.tabulate<Nat8>(b.size(), func(k) = if (k == i) (if (b[k] == 0x71) 0x70 else 0x71) else b[k]).toBlob();
          let ?t = c.decodeUtf8() else return;
          expect.text(t # ": " # show(Bech32.decode(t))).equal(t # ": null");
          i += 1;
        };
      },
    );

    test(
      "90 characters decode, 91 don't",
      func() {
        let s90 = "11qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqc8247j";
        expect.nat(s90.size()).equal(Bech32.MAX_LENGTH);
        assert Bech32.decode(s90) != null;
        // A valid 91-character string: encode doesn't limit the length.
        let data = Array.tabulate<Nat8>(83, func _ = 0);
        let s91 = Bech32.encode("1", data, #bech32);
        expect.nat(s91.size()).equal(91);
        assert Bech32.decode(s91) == null;
      },
    );
  },
);

suite(
  "Bech32.convertBits",
  func() {
    test(
      "8 to 5 and back, padding rules",
      func() {
        let cases : [([Nat8], Nat, Nat, Bool, ?[Nat8])] = [
          ([], 8, 5, true, ?[]),
          ([0xff], 8, 5, true, ?[31, 28]),
          ([31, 28], 5, 8, false, ?[0xff]),
          ([31, 29], 5, 8, false, null), // non-zero padding
          ([0, 0], 5, 8, false, ?[0]), // 2 bits of zero padding
          ([0, 0, 0], 5, 8, false, null), // 7 bits of padding: 5 or more
          ([0, 0, 0, 0, 0, 0, 0, 0], 5, 8, false, ?[0, 0, 0, 0, 0]),
          ([32], 5, 8, true, null), // value too wide
          ([0x75, 0x1e], 8, 5, true, ?[14, 20, 15, 0]), // "w50q", as in BC1SW50Q…
          ([14, 20, 15, 0], 5, 8, false, ?[0x75, 0x1e]),
          ([14, 20, 15, 7], 5, 8, false, null), // non-zero padding
        ];
        for ((v, from, to, pad, want) in cases.values()) {
          expect.text(debug_show (v, from, to, pad) # ": " # debug_show Bech32.convertBits(v, from, to, pad)).equal(debug_show (v, from, to, pad) # ": " # debug_show want);
        };
      },
    );
  },
);

suite(
  "Bech32 segwit addresses",
  func() {
    test(
      "BIP350 valid addresses decode to their scripts and re-encode",
      func() {
        for ((hrp, a, script) in VALID_SEGWIT.values()) {
          switch (Bech32.decodeSegwit(hrp, a)) {
            case (?(v, p)) {
              expect.text(hex(Script.witness(v, p))).equal(script);
              expect.text(Bech32.encodeSegwit(hrp, v, p)).equal(a.toLower());
            };
            case null expect.text(a).equal("(decoded)");
          };
          // The other network's hrp rejects it.
          assert Bech32.decodeSegwit(if (hrp == "bc") "tb" else "bc", a) == null;
        };
      },
    );

    test(
      "invalid addresses fail for both hrps",
      func() {
        for (a in INVALID_SEGWIT.values()) {
          for (hrp in ["bc", "tb"].values()) {
            if (Bech32.decodeSegwit(hrp, a) != null) expect.text(hrp # " " # a).equal("(rejected)");
          };
        };
      },
    );

    test(
      "encodeSegwit round trips every version and program size",
      func() {
        var v : Nat8 = 0;
        while (v <= 16) {
          var n = 2;
          while (n <= 40) {
            if (v != 0 or n == 20 or n == 32) {
              let p = Array.tabulate<Nat8>(n, func(i) = ((i * 37 + v.toNat()) % 256).toNat8()).toBlob();
              let a = Bech32.encodeSegwit("bcrt", v, p);
              switch (Bech32.decodeSegwit("bcrt", a)) {
                case (?(v2, p2)) assert v2 == v and p2 == p;
                case null expect.text(a).equal("(decoded)");
              };
            };
            n += 1;
          };
          v += 1;
        };
      },
    );
  },
);

func showSegwit(r : ?(Nat8, Blob)) : Text = switch (r) {
  case (?(v, p)) debug_show v # " " # hex(p);
  case null "null";
};

// Bytes from a linear congruential generator.
var seed = 0x2545_f491;
func next() : Nat8 {
  seed := (seed * 1_103_515_245 + 12_345) % 2_147_483_648;
  (seed / 65_536 % 256).toNat8();
};

// `n` bytes: random (fill 0), all 0x00 (1) or all 0xff (2).
func bytes(n : Nat, fill : Nat) : Blob = Array.tabulate<Nat8>(n, func _ = switch fill { case 0 next(); case 1 0; case _ 0xff }).toBlob();

// `s` with byte `at` replaced by the bytes of `c`; null if that isn't
// UTF-8 (a lone byte from 0x80).
func replaced(s : Text, at : Nat, c : Blob) : ?Text {
  let b = s.encodeUtf8();
  Array.flatten<Nat8>([Array.tabulate<Nat8>(at, func(i) = b[i]), c.toArray(), Array.tabulate<Nat8>(b.size() - at - 1 : Nat, func(i) = b[at + 1 + i])]).toBlob().decodeUtf8();
};

// The common hrps (constant polymod states), hrps of the same lengths
// (none), and others: one character, a non-letter, a '1' inside, and the
// longest (no address fits in 90 characters with it).
let HRPS = ["bc", "tb", "bcrt", "bd", "ab", "bcrs", "a", "?", "a1b", "an83characterlonghumanreadablepartthatcontainsthenumber1andtheexcludedcharactersbio"];

suite(
  "Bech32: the same as the model (main's implementation)",
  func() {
    // decodeSegwit, and decodeSegwitScript: Script.witness of the same.
    func checkSegwit(h : Text, s : Text) {
      let want = Model.decodeSegwit(h, s);
      expect.text(h # " " # s # ": " # showSegwit(Bech32.decodeSegwit(h, s))).equal(h # " " # s # ": " # showSegwit(want));
      let script = switch (Bech32.decodeSegwitScript(h, s)) { case (?b) hex(b); case null "null" };
      let wantScript = switch (want) { case (?(v, p)) hex(Script.witness(v, p)); case null "null" };
      expect.text(h # " " # s # ": " # script).equal(h # " " # s # ": " # wantScript);
    };

    test(
      "encodeSegwit and decodeSegwit: every hrp, version and program length to 42, both cases",
      func() {
        for (hrp in HRPS.values()) {
          for (v in Nat.range(0, 17)) {
            for (n in Nat.range(0, 43)) {
              for (fill in (if (hrp == "bc") [0, 1, 2] else [0]).values()) {
                let p = bytes(n, fill);
                let a = Bech32.encodeSegwit(hrp, v.toNat8(), p);
                expect.text(a).equal(Model.encodeSegwit(hrp, v.toNat8(), p));
                // The same program between other bytes.
                let around = Array.flatten<Nat8>([[0x51, 0x00, 0xff], p.toArray(), [0x87]]).toBlob();
                expect.text(Bech32.encodeSegwitSlice(hrp, v.toNat8(), around, 3, n)).equal(a);
                for (s in [a, a.toUpper()].values()) {
                  for (h in [hrp, "bc", "tb"].values()) checkSegwit(h, s);
                };
              };
            };
          };
        };
      },
    );

    test(
      "decodeSegwit: an hrp that no address has",
      func() {
        // An hrp that no address has: decodeSegwit takes lowercase only.
        let a = Bech32.encodeSegwit("bc", 0, bytes(20, 0));
        for (h in ["BC", "Bc", "", "b c", "b\u{e9}"].values()) {
          expect.text(showSegwit(Bech32.decodeSegwit(h, a))).equal("null");
          expect.text(showSegwit(Model.decodeSegwit(h, a))).equal("null");
        };
      },
    );

    test(
      "decodeSegwit and decode: a bad byte or character at any position, one removed or doubled",
      func() {
        let addresses = [
          ("bc", Bech32.encodeSegwit("bc", 0, bytes(20, 0))), // P2WPKH: 4 groups of 8 values
          ("bc", Bech32.encodeSegwit("bc", 0, bytes(20, 0)).toUpper()),
          ("tb", Bech32.encodeSegwit("tb", 0, bytes(32, 0))), // P2WSH: 6 groups and 4 values
          ("bc", Bech32.encodeSegwit("bc", 1, bytes(32, 0))), // P2TR
          ("bc", Bech32.encodeSegwit("bc", 2, bytes(40, 0))), // 8 groups
          ("bcrt", Bech32.encodeSegwit("bcrt", 16, bytes(2, 0))), // a last group of 4 values
          ("bc", Bech32.encodeSegwit("bc", 3, bytes(4, 0))), // 7 values
          ("a1b", Bech32.encodeSegwit("a1b", 1, bytes(3, 0))), // 5 values, a '1' in the hrp
        ];
        // Bytes under 0x20 share packed-table slots with charset
        // characters (0x10 with 'p', 0x19 with '9'); then a space, the
        // separator, characters outside the charset (B I O b), another
        // case, another charset character, and the edges of the ranges.
        let singles : [Nat8] = [0x00, 0x01, 0x0a, 0x10, 0x12, 0x19, 0x1f, 0x20, 0x21, 0x2f, 0x30, 0x31, 0x32, 0x39, 0x3a, 0x40, 0x41, 0x42, 0x49, 0x4f, 0x50, 0x51, 0x5a, 0x5b, 0x60, 0x61, 0x62, 0x69, 0x6f, 0x70, 0x71, 0x7a, 0x7b, 0x7e, 0x7f];
        // Characters of two and three bytes, whose bytes (from 0x80) share
        // slots too: é (c3 a9), ° (c2 b0), İ (c4 b0), ÿ (c3 bf), € (e2 82 ac).
        let multis : [Blob] = ["\c3\a9", "\c2\b0", "\c4\b0", "\c3\bf", "\e2\82\ac"];
        for ((hrp, a) in addresses.values()) {
          assert Bech32.decodeSegwit(hrp, a) != null;
          let b = a.encodeUtf8();
          func check(r : ?Text) {
            let ?s = r else return;
            checkSegwit(hrp, s);
            expect.text(s # ": " # show(Bech32.decode(s))).equal(s # ": " # show(Model.decode(s)));
          };
          for (at in Nat.range(0, b.size())) {
            for (c in singles.values()) check(replaced(a, at, [c].toBlob()));
            for (c in multis.values()) check(replaced(a, at, c));
            check(replaced(a, at, ""));
            check(replaced(a, at, [b[at], b[at]].toBlob()));
          };
        };
      },
    );

    test(
      "encode and decode: data of every length to 83, both cases",
      func() {
        for (hrp in HRPS.values()) {
          for (n in Nat.range(0, 84)) {
            let data = Array.tabulate<Nat8>(n, func _ = next() % 32);
            for (e in [#bech32, #bech32m].values()) {
              let s = Bech32.encode(hrp, data, e);
              expect.text(s).equal(Model.encode(hrp, data, e));
              for (t in [s, s.toUpper()].values()) {
                let got = Bech32.decode(t);
                let want = Model.decode(t);
                expect.text(t # ": " # show(got) # " " # debug_show got).equal(t # ": " # show(want) # " " # debug_show want);
              };
            };
          };
        };
      },
    );
  },
);
