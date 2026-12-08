// Tests for Base58: Bitcoin Core's base58_encode_decode.json and
// base58_tests.cpp, and Base58Check round trips.

import { test; suite; expect } "mo:test";
import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Char "mo:core/Char";
import Iter "mo:core/Iter";
import Nat "mo:core/Nat";
import Nat16 "mo:core/Nat16";
import Nat32 "mo:core/Nat32";
import Nat8 "mo:core/Nat8";
import Text "mo:core/Text";
import VarArray "mo:core/VarArray";

import Base58 "../src/Base58";
import Header "../src/Header";

func hex(b : Blob) : Text = Header.bytesToHex(b);
func unhex(t : Text) : Blob = Header.hexToBlob(t);

func shown(r : ?Blob) : Text = switch (r) { case (?b) hex(b); case null "null" };

// Core's src/test/data/base58_encode_decode.json: (hex, base58).
let CORE : [(Text, Text)] = [
  ("", ""),
  ("61", "2g"),
  ("626262", "a3gV"),
  ("636363", "aPEr"),
  ("73696d706c792061206c6f6e6720737472696e67", "2cFupjhnEsSn59qHXstmK2ffpLv2"),
  ("00eb15231dfceb60925886b67d065299925915aeb172c06647", "1NS17iag9jJgTHD1VXjvLCEnZuQ3rJDE9L"),
  ("516b6fcd0f", "ABnLTmg"),
  ("bf4f89001e670274dd", "3SEo3LWLoPntC"),
  ("572e4794", "3EFU7m"),
  ("ecac89cad93923c02321", "EJDM8drfXA6uyA"),
  ("10c8511e", "Rt5zm"),
  ("00000000000000000000", "1111111111"),
  ("00000000000000000000000000000000000000000000000000000000000000000000000000000000", "1111111111111111111111111111111111111111"),
  ("00000000000000000000000000000000000000000000000000000000000000000000000000000001", "1111111111111111111111111111111111111112"),
  ("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec39d04c37e71e5d591881f6", "111111111111111111111111111111111111111111111111111111111111111111111111111111111111115TYzLYH1udmLdzCLM"),
  ("000111d38e5fc9071ffcd20b4a763cc9ae4f252bb4e48fd66a835e252ada93ff480d6dd43dc62a641155a5", "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"),
  ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff", "1cWB5HCBdLjAuqGGReWE3R3CguuwSjw6RHn39s2yuDRTS5NsBgNiFpWgAnEx6VQi8csexkgYw3mdYrMHr8x9i7aEwP8kZ7vccXWqKDvGv3u1GxFKPuAkn8JCPPGDMf3vMMnbzm6Nh9zh1gcNsMvH3ZNLmP5fSG6DGbbi2tuwMWPthr4boWwCxf7ewSgNQeacyozhKDDQQ1qL5fQFUW52QKUZDZ5fw3KXNQJMcNTcaB723LchjeKun7MuGW5qyCBZYzA1KjofN1gYBV3NqyhQJ3Ns746GNuf9N2pQPmHz4xpnSrrfCvy6TVVz5d4PdrjeshsWQwpZsZGzvbdAdN8MKV5QsBDY"),
  ("271f359e", "zzzzy"),
  ("271f359f", "zzzzz"),
  ("271f35a0", "211111"),
  ("271f35a1", "211112"),
];

// Core's `EncodeBase58` as it is, a byte at a time on base-58 digits: the
// model that `Base58.encode`, four bytes at a time on limbs, must equal.
func coreEncode(bytes : Blob) : Text {
  let alphabet : Blob = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let n = bytes.size();
  var zeroes = 0;
  while (zeroes < n and bytes[zeroes] == 0) zeroes += 1;
  let size = (n - zeroes : Nat) * 138 / 100 + 1;
  let b58 = VarArray.repeat<Nat8>(0, size);
  var length = 0;
  var i = zeroes;
  while (i < n) {
    var carry : Nat32 = bytes[i].toNat16().toNat32();
    var k = 0;
    var j = size;
    while ((carry != 0 or k < length) and j > 0) {
      j -= 1;
      carry += 256 * b58[j].toNat16().toNat32();
      b58[j] := (carry % 58).toNat16().toNat8();
      carry /= 58;
      k += 1;
    };
    length := k;
    i += 1;
  };
  var it = size - length : Nat;
  while (it < size and b58[it] == 0) it += 1;
  var out = "";
  for (_ in Nat.range(0, zeroes)) out #= "1";
  while (it < size) {
    out #= Text.fromChar(Char.fromNat32(alphabet[b58[it].toNat()].toNat32()));
    it += 1;
  };
  out;
};

// Core's `DecodeBase58` as it is, a digit at a time on base-256 digits:
// the model that `Base58.decode`, five digits at a time on limbs, must
// equal. Null on any character outside the alphabet.
func coreDecode(text : Text) : ?Blob {
  let alphabet : Blob = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let s = text.encodeUtf8();
  let n = s.size();
  var zeroes = 0;
  while (zeroes < n and s[zeroes] == 0x31) zeroes += 1;
  let size = (n - zeroes : Nat) * 733 / 1000 + 1;
  let b256 = VarArray.repeat<Nat8>(0, size);
  var length = 0;
  var i = zeroes;
  while (i < n) {
    var d = 0;
    while (d < 58 and alphabet[d] != s[i]) d += 1;
    if (d == 58) return null;
    var carry : Nat32 = d.toNat32();
    var k = 0;
    var j = size;
    while ((carry != 0 or k < length) and j > 0) {
      j -= 1;
      carry += 58 * b256[j].toNat16().toNat32();
      b256[j] := (carry % 256).toNat16().toNat8();
      carry /= 256;
      k += 1;
    };
    length := k;
    i += 1;
  };
  var it = size - length : Nat;
  while (it < size and b256[it] == 0) it += 1;
  ?Array.tabulate<Nat8>(zeroes + (size - it : Nat), func(x) = if (x < zeroes) 0 else b256[it + x - zeroes]).toBlob();
};

suite(
  "Base58",
  func() {
    test(
      "Core's base58_encode_decode.json, both ways",
      func() {
        for ((h, b58) in CORE.values()) {
          expect.text(Base58.encode(unhex(h))).equal(b58);
          expect.text(b58 # ": " # shown(Base58.decode(b58))).equal(b58 # ": " # h);
        };
      },
    );

    test(
      "characters outside the alphabet, NUL and whitespace are rejected",
      func() {
        // Core's base58_tests.cpp, except that whitespace around the
        // string isn't skipped (rust-bitcoin, which Esplora uses, doesn't).
        for (s in ["invalid", "invalid\u{0}", "\u{0}invalid", "bad0IOl", "goodbad0IOl", "good\u{0}bad0IOl", " skip ", "skip\n", "\tskip", "sk ip", "é", "1l"].values()) {
          expect.text(s # ": " # shown(Base58.decode(s))).equal(s # ": null");
        };
        assert Base58.decode("good") != null;
        expect.text(shown(Base58.decode("skip"))).equal("971a55");
      },
    );

    test(
      "the same as Core's byte-at-a-time encoding: every length to 64, leading zeros, 0xff runs",
      func() {
        var x = 0x2545_f491;
        func next() : Nat8 {
          x := (x * 1_103_515_245 + 12_345) % 2_147_483_648;
          (x / 65_536 % 256).toNat8();
        };
        for (len in Nat.range(0, 65)) {
          for (zeros in [0, 1, 3].values()) {
            for (fill in [0, 1, 2].values()) {
              let b = Array.tabulate<Nat8>(len, func(i) = if (i < zeros) 0 else switch fill { case 0 next(); case 1 0xff; case _ if (i == len - 1) 1 else 0 }).toBlob();
              expect.text(hex(b) # ": " # Base58.encode(b)).equal(hex(b) # ": " # coreEncode(b));
              expect.text(shown(Base58.decode(Base58.encode(b)))).equal(hex(b));
            };
          };
        };
      },
    );

    test(
      "the same as Core's digit-at-a-time decoding: every length to 90, leading 1s",
      func() {
        let alphabet : Blob = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        var x = 0x1b87_3593;
        func next() : Nat8 {
          x := (x * 1_103_515_245 + 12_345) % 2_147_483_648;
          alphabet[x / 65_536 % 58];
        };
        for (len in Nat.range(0, 91)) {
          for (ones in [0, 1, 3].values()) {
            for (fill in [0, 1, 2].values()) {
              let b = Array.tabulate<Nat8>(len, func(i) = if (i < ones) 0x31 else switch fill { case 0 next(); case 1 0x7a; case _ if (i == len - 1) 0x32 else 0x31 }).toBlob();
              let ?s = b.decodeUtf8() else return assert false;
              expect.text(s # ": " # shown(Base58.decode(s))).equal(s # ": " # shown(coreDecode(s)));
            };
          };
        };
      },
    );

    test(
      "a character outside the alphabet at any position: null",
      func() {
        // 23 characters: a head of 3, then batches of 5; 25: batches only.
        for (good in ["3QJmV3qfvL9SuYo34YihAf3sRCW", "1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa", "zzzzzzzzzzzzzzzzzzzzzzz", "1111111111111111111111111"].values()) {
          let g = good.encodeUtf8();
          assert Base58.decode(good) != null;
          for (bad in ([0x30, 0x49, 0x4f, 0x6c, 0x20, 0x00, 0x2b, 0x7f, 0x80, 0xff] : [Nat8]).values()) {
            for (at in Nat.range(0, g.size())) {
              let t = Array.tabulate<Nat8>(g.size(), func(i) = if (i == at) bad else g[i]).toBlob();
              switch (t.decodeUtf8()) {
                case (?s) expect.text(s # ": " # shown(Base58.decode(s))).equal(s # ": null");
                case null {}; // not UTF-8, so not a Text
              };
            };
          };
          // A two-byte character (é) at any position.
          for (at in Nat.range(0, g.size())) {
            let s = Text.fromIter(good.chars().take(at)) # "é" # Text.fromIter(good.chars().drop(at + 1));
            expect.text(s # ": " # shown(Base58.decode(s))).equal(s # ": null");
          };
        };
      },
    );

    test(
      "leading zero bytes are leading 1s, and back",
      func() {
        var k = 0;
        while (k < 6) {
          let b = Array.tabulate<Nat8>(k + 2, func(i) = if (i < k) 0 else 0x3a).toBlob();
          let s = Base58.encode(b);
          let ones = Array.tabulate<Nat8>(k, func _ = 0x31).toBlob();
          assert s.encodeUtf8().size() > k;
          assert Array.tabulate<Nat8>(k, func(i) = s.encodeUtf8()[i]).toBlob() == ones;
          expect.text(shown(Base58.decode(s))).equal(hex(b));
          k += 1;
        };
      },
    );
  },
);

suite(
  "Base58Check",
  func() {
    test(
      "a P2PKH address: genesis coinbase key's hash",
      func() {
        let payload = unhex("0062e907b15cbf27d5425399ebf6f0fb50ebb88f18");
        expect.text(Base58.encodeCheck(payload)).equal("1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa");
        expect.text(shown(Base58.decodeCheck("1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa"))).equal(hex(payload));
      },
    );

    test(
      "round trips, a changed character, too short",
      func() {
        for (h in ["", "00", "05" # "4913b5ec0b8a03049620c8521105d0d750aebb9d", "ff00ff00ff"].values()) {
          let s = Base58.encodeCheck(unhex(h));
          expect.text(shown(Base58.decodeCheck(s))).equal(h);
        };
        // The last character of a valid address, changed.
        for (s in ["1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNb", "1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfN", "2A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa"].values()) {
          expect.text(s # ": " # shown(Base58.decodeCheck(s))).equal(s # ": null");
        };
        // Fewer than 4 bytes can't hold the checksum; "zzzzy" is 4 bytes
        // that aren't the empty payload's checksum.
        for (s in ["", "1", "111", "2g", "zzzzy"].values()) {
          expect.text(s # ": " # shown(Base58.decodeCheck(s))).equal(s # ": null");
        };
      },
    );
  },
);
