// Base58 and Base58Check, as Bitcoin Core's base58.cpp: big-endian, each
// leading zero byte written as '1', and a checksum of the first 4 bytes of
// the payload's double SHA-256. Pure: no state.
//
// Unlike Core's `DecodeBase58`, decoding doesn't skip leading or trailing
// whitespace (nor does rust-bitcoin, which Esplora uses).

import Blob "mo:core/Blob";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Nat64 "mo:core/Nat64";
import Runtime "mo:core/Runtime";
import Text "mo:core/Text";
import VarArray "mo:core/VarArray";

import Sha256 "mo:sha2/Sha256";

import Bytes "Bytes";

module {

  let ALPHABET : Blob = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

  // ASCII code -> digit, 0xff for any byte outside the alphabet (codes
  // 0x80 and above are rejected before the lookup).
  let DIGIT : Blob = "\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\ff\00\01\02\03\04\05\06\07\08\ff\ff\ff\ff\ff\ff\ff\09\0a\0b\0c\0d\0e\0f\10\ff\11\12\13\14\15\ff\16\17\18\19\1a\1b\1c\1d\1e\1f\20\ff\ff\ff\ff\ff\ff\21\22\23\24\25\26\27\28\29\2a\2b\ff\2c\2d\2e\2f\30\31\32\33\34\35\36\37\38\39\ff\ff\ff\ff\ff";

  // 58^5: a limb of five base-58 digits.
  let LIMB : Nat64 = 656_356_768;

  func ascii(bytes : [var Nat8]) : Text = switch (bytes.toBlob().decodeUtf8()) {
    case (?t) t;
    case null Runtime.trap("Base58: unreachable (pure ASCII)");
  };

  // Core's `EncodeBase58`, its "b58 = b58 * 256 + byte" taken four bytes
  // at a time on limbs of five digits: the same digits in a tenth of
  // Core's steps. A limb is under 2^30, so a limb times 2^32 plus a carry
  // fits in 64 bits: the wrapping operators never wrap, and skip the
  // overflow checks.
  public func encode(bytes : Blob) : Text {
    let n = bytes.size();
    var zeroes = 0;
    while (zeroes < n and bytes[zeroes] == 0) zeroes += 1;
    let digits = (n - zeroes : Nat) * 138 / 100 + 1; // log(256) / log(58), rounded up
    let size = digits / 5 + 1;
    let limbs = VarArray.repeat<Nat64>(0, size);
    var length = 0; // the limbs in use, at the end
    // b58 = b58 * scale + word: the limbs in use, then the carry into new ones.
    func step(word : Nat64, scale : Nat64) {
      var carry = word;
      var j = size;
      let end = size - length : Nat;
      while (j > end) {
        j -= 1;
        carry +%= limbs[j] *% scale;
        let q = carry / LIMB;
        limbs[j] := carry -% q *% LIMB;
        carry := q;
      };
      while (carry != 0) {
        j -= 1;
        let q = carry / LIMB;
        limbs[j] := carry -% q *% LIMB;
        carry := q;
      };
      length := size - j : Nat;
    };
    // The 1 to 3 bytes over a multiple of 4 first: the number is 0 then,
    // so the step's scale doesn't matter.
    var i = zeroes;
    let head = (n - zeroes : Nat) % 4;
    if (head > 0) {
      var word : Nat64 = 0;
      while (i < zeroes + head) {
        word := word << 8 | bytes[i].toNat64();
        i += 1;
      };
      step(word, 1);
    };
    while (i < n) {
      step((bytes[i].toNat64() << 24) | (bytes[i + 1].toNat64() << 16) | (bytes[i + 2].toNat64() << 8) | bytes[i + 3].toNat64(), 0x1_0000_0000);
      i += 4;
    };
    if (length == 0) return ascii(VarArray.repeat<Nat8>(0x31, zeroes)); // '1'
    // The digits, most significant first, straight into the text: the top
    // limb's without its leading zeros (it isn't 0: the number only grows),
    // then five for each of the others.
    let first = size - length : Nat;
    var top = limbs[first];
    var lead = 0;
    var t = top;
    while (t != 0) {
      lead += 1;
      t /= 58;
    };
    let out = VarArray.repeat<Nat8>(0x31, zeroes + lead + 5 * (length - 1 : Nat));
    var o = zeroes + lead;
    while (o > zeroes) {
      o -= 1;
      out[o] := ALPHABET[(top % 58).toNat()];
      top /= 58;
    };
    o := zeroes + lead;
    var j = first + 1;
    while (j < size) {
      var limb = limbs[j];
      var q = o + 5;
      while (q > o) {
        q -= 1;
        out[q] := ALPHABET[(limb % 58).toNat()];
        limb /= 58;
      };
      o += 5;
      j += 1;
    };
    ascii(out);
  };

  // Core's `DecodeBase58`, its "b256 = b256 * 58 + digit" taken five
  // digits at a time on limbs of 32 bits: a limb times 58^5 plus a carry
  // fits in 64 bits. Null on any character outside the alphabet.
  public func decode(text : Text) : ?Blob {
    let s = text.encodeUtf8();
    let n = s.size();
    var zeroes = 0;
    while (zeroes < n and s[zeroes] == 0x31) zeroes += 1;
    let bytes = (n - zeroes : Nat) * 733 / 1000 + 1; // log(58) / log(256), rounded up
    let size = bytes / 4 + 1;
    let limbs = VarArray.repeat<Nat64>(0, size);
    var length = 0; // the limbs in use, at the end
    // b256 = b256 * scale + word: the limbs in use, then the carry into new ones.
    func step(word : Nat64, scale : Nat64) {
      var carry = word;
      var j = size;
      let end = size - length : Nat;
      while (j > end) {
        j -= 1;
        carry +%= limbs[j] *% scale;
        limbs[j] := carry & 0xffff_ffff;
        carry >>= 32;
      };
      while (carry != 0) {
        j -= 1;
        limbs[j] := carry & 0xffff_ffff;
        carry >>= 32;
      };
      length := size - j : Nat;
    };
    // A character's digit; 0xff outside the alphabet.
    func digit(c : Nat8) : Nat64 = if (c >= 0x80) 0xff else DIGIT[c.toNat()].toNat64();
    // The 1 to 4 digits over a multiple of 5 first, while the number is 0.
    var i = zeroes;
    let head = (n - zeroes : Nat) % 5;
    if (head > 0) {
      var word : Nat64 = 0;
      while (i < zeroes + head) {
        let d = digit(s[i]);
        if (d == 0xff) return null;
        word := word * 58 + d;
        i += 1;
      };
      step(word, 1);
    };
    while (i < n) {
      let d0 = digit(s[i]);
      let d1 = digit(s[i + 1]);
      let d2 = digit(s[i + 2]);
      let d3 = digit(s[i + 3]);
      let d4 = digit(s[i + 4]);
      // A digit is under 58, so only 0xff sets 0x40 or more.
      if ((d0 | d1 | d2 | d3 | d4) >= 0x40) return null;
      step((((d0 * 58 + d1) * 58 + d2) * 58 + d3) * 58 + d4, LIMB);
      i += 5;
    };
    // The bytes, most significant first: the top limb's without its
    // leading zeros, then four for each of the others.
    let first = size - length : Nat;
    var lead = 0;
    if (length > 0) {
      var t = limbs[first];
      while (t != 0) {
        lead += 1;
        t >>= 8;
      };
    };
    let total = zeroes + lead + 4 * (if (length > 0) length - 1 : Nat else 0);
    let out = VarArray.repeat<Nat8>(0, total);
    var o = total;
    var j = size;
    while (j > first) {
      j -= 1;
      var limb = limbs[j];
      var b = if (j == first) lead else 4;
      while (b > 0) {
        b -= 1;
        o -= 1;
        out[o] := (limb & 0xff).toNat8();
        limb >>= 8;
      };
    };
    ?out.toBlob();
  };

  // The 4-byte checksum: the first bytes of the double SHA-256.
  func checksum(payload : Blob) : Blob {
    let d = Sha256.new(#sha256);
    d.writeBlob(payload);
    Bytes.slice(d.sumDouble(), 0, 4);
  };

  // Core's `EncodeBase58Check`: `payload` followed by its checksum.
  public func encodeCheck(payload : Blob) : Text {
    encode(Bytes.concat([payload, checksum(payload)]));
  };

  // Core's `DecodeBase58Check`: the payload, or null if the text isn't
  // Base58, is shorter than the checksum, or the checksum doesn't match.
  public func decodeCheck(text : Text) : ?Blob {
    let ?all = decode(text) else return null;
    let n = all.size();
    if (n < 4) return null;
    let payload = Bytes.slice(all, 0, n - 4 : Nat);
    if (checksum(payload) != Bytes.slice(all, n - 4 : Nat, 4)) return null;
    ?payload;
  };

};
