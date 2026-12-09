// Signature verification on secp256k1 as Bitcoin's scripts need it, in
// Motoko, on the curve arithmetic of the `bitcoin` package
// (motoko-bitcoin's `ec` modules):
//
//   - ECDSA as Bitcoin Core's `CPubKey::Verify`: a public key in any
//     encoding libsecp256k1 parses (compressed, uncompressed, hybrid), a
//     DER signature parsed laxly (Core's `ecdsa_signature_parse_der_lax`),
//     S normalized to the lower half before verifying;
//   - BIP340 Schnorr;
//   - BIP341's taproot commitment, Core's `XOnlyPubKey::CheckTapTweak`
//     given the tweak (libsecp256k1's `xonly_pubkey_tweak_add_check`).
//
// No function traps on any input: a malformed key, signature or hash
// gives `false`.
//
// Cost (moc 2.2.8, wasm-opt -O3): an ECDSA check about 47M instructions
// with an uncompressed key, plus about 5M to decompress a compressed one;
// a Schnorr check about 52M. See bench/checks.bench.mo.

import Nat64 "mo:core/Nat64";
import Nat8 "mo:core/Nat8";

import Sha256 "mo:sha2/Sha256";

import Curves "mo:bitcoin/ec/Curves";
import Field "mo:bitcoin/ec/Field";
import FpBase "mo:bitcoin/ec/Fp";
import Jacobi "mo:bitcoin/ec/Jacobi";

module {

  let curve = Curves.secp256k1;

  // The field prime and the group order.
  public let P : Nat = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f;
  public let N : Nat = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;
  // N / 2: an S above it is "high" (BIP146's LOW_S).
  let HALF_N : Nat = 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0;

  // SHA256("BIP0340/challenge"), twice: the tagged hash's prefix.
  let CHALLENGE_TAG : Blob = "\7b\b5\2d\7a\9f\ef\58\32\3e\b1\bf\7a\40\7d\b3\82\d2\f3\f2\d8\1b\b1\22\4f\49\fe\51\8f\6d\48\d3\7c\7b\b5\2d\7a\9f\ef\58\32\3e\b1\bf\7a\40\7d\b3\82\d2\f3\f2\d8\1b\b1\22\4f\49\fe\51\8f\6d\48\d3\7c";

  // The 32 bytes of `b` at `offset`, big-endian. `b` must hold them.
  func be256(b : Blob, offset : Nat) : Nat {
    var x : Nat64 = 0;
    var acc : Nat = 0;
    // Four 64-bit limbs, most significant first.
    var limb = 0;
    while (limb < 4) {
      x := 0;
      var i = offset + 8 * limb;
      let end = i + 8;
      while (i < end) {
        x := x << 8 | b[i].toNat64();
        i += 1;
      };
      acc := acc * 0x1_0000_0000_0000_0000 + x.toNat();
      limb += 1;
    };
    acc;
  };

  func fmul(a : Nat, b : Nat) : Nat = Field.mul(a, b, P);

  // The y with y² = x³ + 7 and the given parity, if x is on the curve.
  // `x` must be below P.
  func liftY(x : Nat, odd : Bool) : ?Nat {
    let c = (fmul(fmul(x, x), x) + 7) % P;
    let y = FpBase.Fp(c, P).sqrt().value;
    if (fmul(y, y) != c) return null;
    if ((y % 2 == 1) == odd) ?y else ?(P - y : Nat);
  };

  func onCurve(x : Nat, y : Nat) : Bool {
    fmul(y, y) == (fmul(fmul(x, x), x) + 7) % P;
  };

  // A public key as libsecp256k1's `ec_pubkey_parse` takes it, after Core's
  // size rule (`CPubKey::IsValid`): 33 bytes with prefix 02 or 03, or 65
  // bytes with prefix 04, 06 or 07 (hybrid: 06 for an even y, 07 for an
  // odd one). Coordinates must be below P and on the curve. The affine
  // point, or null.
  public func parsePubKey(key : Blob) : ?(Nat, Nat) {
    let size = key.size();
    if (size == 33) {
      let prefix = key[0];
      if (prefix != 0x02 and prefix != 0x03) return null;
      let x = be256(key, 1);
      if (x >= P) return null;
      switch (liftY(x, prefix == 0x03)) {
        case (?y) ?(x, y);
        case null null;
      };
    } else if (size == 65) {
      let prefix = key[0];
      if (prefix != 0x04 and prefix != 0x06 and prefix != 0x07) return null;
      let x = be256(key, 1);
      let y = be256(key, 33);
      if (x >= P or y >= P) return null;
      if (prefix != 0x04 and (y % 2 == 1) != (prefix == 0x07)) return null;
      if (not onCurve(x, y)) return null;
      ?(x, y);
    } else null;
  };

  // Core's `ecdsa_signature_parse_der_lax` (pubkey.cpp), byte for byte:
  // DER with negative integers, excess padding, trailing garbage and long
  // length descriptors allowed. null where it returns 0. Where it returns
  // 1 but R or S overflows (more than 32 bytes, or at least N), the
  // signature is (0, 0), which no check accepts.
  public func parseDerLax(sig : Blob) : ?(Nat, Nat) {
    let len = sig.size();
    var pos = 0;
    // Sequence tag and length.
    if (pos == len or sig[pos] != 0x30) return null;
    pos += 1;
    if (pos == len) return null;
    var lenbyte = sig[pos].toNat();
    pos += 1;
    if (lenbyte >= 0x80) {
      lenbyte := lenbyte - 0x80 : Nat;
      if (lenbyte > (len - pos : Nat)) return null;
      pos += lenbyte;
    };
    // R: integer tag, length.
    let ?(rpos, rlen) = integer(sig, pos) else return null;
    pos := rpos + rlen;
    // S: integer tag, length.
    let ?(spos, slen) = integer(sig, pos) else return null;
    let ?r = derValue(sig, rpos, rlen) else return ?(0, 0);
    let ?s = derValue(sig, spos, slen) else return ?(0, 0);
    if (r >= N or s >= N) return ?(0, 0);
    ?(r, s);
  };

  // An integer's tag byte and length at `pos`, as the lax parser reads
  // them: (start of the value, length), or null.
  func integer(sig : Blob, at : Nat) : ?(Nat, Nat) {
    let len = sig.size();
    var pos = at;
    if (pos == len or sig[pos] != 0x02) return null;
    pos += 1;
    if (pos == len) return null;
    var lenbyte = sig[pos].toNat();
    pos += 1;
    var vlen = 0;
    if (lenbyte >= 0x80) {
      lenbyte := lenbyte - 0x80 : Nat;
      if (lenbyte > (len - pos : Nat)) return null;
      while (lenbyte > 0 and sig[pos] == 0) {
        pos += 1;
        lenbyte := lenbyte - 1 : Nat;
      };
      if (lenbyte >= 4) return null;
      while (lenbyte > 0) {
        vlen := vlen * 256 + sig[pos].toNat();
        pos += 1;
        lenbyte := lenbyte - 1 : Nat;
      };
    } else {
      vlen := lenbyte;
    };
    if (vlen > (len - pos : Nat)) return null;
    ?(pos, vlen);
  };

  // The value of `len` bytes at `pos`, big-endian, leading zeros ignored;
  // null if it takes more than 32 bytes.
  func derValue(sig : Blob, at : Nat, l : Nat) : ?Nat {
    var pos = at;
    var len = l;
    while (len > 0 and sig[pos] == 0) {
      pos += 1;
      len := len - 1 : Nat;
    };
    if (len > 32) return null;
    var v = 0;
    let end = pos + len;
    while (pos < end) {
      v := v * 256 + sig[pos].toNat();
      pos += 1;
    };
    ?v;
  };

  // Core's `CPubKey::CheckLowS` on a DER signature without its hash type:
  // it parses laxly and S is at most N / 2. A signature that doesn't parse
  // isn't low.
  public func isLowS(sig : Blob) : Bool {
    switch (parseDerLax(sig)) {
      case (?(_, s)) s <= HALF_N;
      case null false;
    };
  };

  // r == x(R) mod N for the Jacobian sum R, without inverting Z: on
  // secp256k1 N < P < 2N, so x(R) is r or r + N (when that is below P).
  func xMatches(sum : Jacobi.Point, r : Nat) : Bool {
    if (Jacobi.isInfinity(sum)) return false;
    let #point(x, _, z, _) = sum else return false;
    let zz = fmul(z.value, z.value);
    if (x.value == fmul(r, zz)) return true;
    let rn = r + N;
    rn < P and x.value == fmul(rn, zz);
  };

  // ECDSA as Core's `CPubKey::Verify(hash, sig)`: `key` as `parsePubKey`
  // takes it, `hash` 32 bytes (the signature hash), `sig` DER without the
  // hash type byte, parsed laxly. A high S is accepted (Core normalizes it
  // first); LOW_S is a script flag, not part of the check.
  //
  // A signature over MAX_SIG_SIZE bytes fails. No script can pass one:
  // a push or a witness item holds at most 520 bytes (Core's
  // MAX_SCRIPT_ELEMENT_SIZE), the hash type byte included. The bound
  // keeps a verifier's work per check constant whatever its input.
  public let MAX_SIG_SIZE = 519;

  public func verifyEcdsa(key : Blob, hash : Blob, sig : Blob) : Bool {
    if (hash.size() != 32 or sig.size() > MAX_SIG_SIZE) return false;
    let ?(px, py) = parsePubKey(key) else return false;
    let ?(r, s0) = parseDerLax(sig) else return false;
    if (r == 0 or s0 == 0) return false;
    let s = if (s0 > HALF_N) N - s0 : Nat else s0;
    let e = be256(hash, 0) % N;
    let ?w = Field.inverse(s, N) else return false;
    let u1 = Field.mul(e, w, N);
    let u2 = Field.mul(r, w, N);
    let sum = Jacobi.mulAdd(
      Jacobi.base(curve),
      u1,
      #point(curve.Fp(px), curve.Fp(py), curve.Fp(1), curve),
      u2,
    );
    xMatches(sum, r);
  };

  // BIP340 verification: `key` the 32-byte x-only public key, `msg` the
  // message (32 bytes in Bitcoin), `sig` 64 bytes (r, s).
  public func verifySchnorr(key : Blob, msg : Blob, sig : Blob) : Bool {
    if (key.size() != 32 or sig.size() != 64) return false;
    let px = be256(key, 0);
    if (px >= P) return false;
    let ?py = liftY(px, false) else return false;
    let r = be256(sig, 0);
    if (r >= P) return false;
    let s = be256(sig, 32);
    if (s >= N) return false;
    let d = Sha256.new();
    d.writeBlob(CHALLENGE_TAG);
    d.writeAccessor(func i = sig[i], 0, 32);
    d.writeBlob(key);
    d.writeBlob(msg);
    let e = be256(d.sum(), 0) % N;
    // R = s·G − e·P
    let sum = Jacobi.mulAdd(
      Jacobi.base(curve),
      s,
      #point(curve.Fp(px), curve.Fp(py), curve.Fp(1), curve),
      (N - e : Nat) % N,
    );
    switch (Jacobi.toAffine(sum)) {
      case (#point(x, y, _)) y.value % 2 == 0 and x.value == r;
      case (#infinity(_)) false;
    };
  };

  // BIP341's commitment check, as libsecp256k1's
  // `xonly_pubkey_tweak_add_check`: Q = P + t·G, with P the even-y point
  // of the x-only `internal` key and t the 32-byte `tweak` (the
  // TapTweak hash, computed by the caller), has x(Q) equal to `output`
  // and an odd y iff `odd`. False if P isn't on the curve, t is at least
  // N, or Q is infinity.
  public func checkTapTweak(internal : Blob, tweak : Blob, output : Blob, odd : Bool) : Bool {
    if (internal.size() != 32 or tweak.size() != 32 or output.size() != 32) return false;
    let px = be256(internal, 0);
    if (px >= P) return false;
    let ?py = liftY(px, false) else return false;
    let t = be256(tweak, 0);
    if (t >= N) return false;
    let sum = Jacobi.mulAdd(
      Jacobi.base(curve),
      t,
      #point(curve.Fp(px), curve.Fp(py), curve.Fp(1), curve),
      1,
    );
    switch (Jacobi.toAffine(sum)) {
      case (#point(x, y, _)) x.value == be256(output, 0) and (y.value % 2 == 1) == odd;
      case (#infinity(_)) false;
    };
  };

};
