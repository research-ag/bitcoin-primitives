// Signature verification on secp256k1 as Bitcoin's scripts need it, in
// Motoko, by the `bitcoin` package (motoko-bitcoin, pinned in mops.toml to
// its upstream-preview branch, which has its PRs #38 and #44):
//
//   - ECDSA as Bitcoin Core's `CPubKey::Verify`, motoko-bitcoin's
//     `Ecdsa.verifyBitcoin`: a public key in any encoding libsecp256k1
//     parses (compressed, uncompressed, hybrid), a DER signature parsed
//     laxly (Core's `ecdsa_signature_parse_der_lax`), a high S accepted;
//   - BIP340 Schnorr, motoko-bitcoin's `Schnorr.verifyBytes`;
//   - BIP341's taproot commitment, Core's `XOnlyPubKey::CheckTapTweak`
//     given the tweak (libsecp256k1's `xonly_pubkey_tweak_add_check`),
//     here on motoko-bitcoin's curve arithmetic (`ec` modules).
//
// No function traps on any input: a malformed key, signature or hash
// gives `false`.
//
// Cost (moc 2.2.8, wasm-opt -O3): an ECDSA check about 47M instructions
// with an uncompressed key, plus about 5M to decompress a compressed one;
// a Schnorr check about 52M. See bench/checks.bench.mo.

import Blob "mo:core/Blob";
import Nat64 "mo:core/Nat64";
import Nat8 "mo:core/Nat8";

import Curves "mo:bitcoin/ec/Curves";
import Field "mo:bitcoin/ec/Field";
import FpBase "mo:bitcoin/ec/Fp";
import Jacobi "mo:bitcoin/ec/Jacobi";
import Der "mo:bitcoin/ecdsa/Der";
import Ecdsa "mo:bitcoin/ecdsa/Ecdsa";
import Schnorr "mo:bitcoin/schnorr/Schnorr";

module {

  let curve = Curves.secp256k1;

  // The field prime and the group order.
  public let P : Nat = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f;
  public let N : Nat = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;
  // N / 2: an S above it is "high" (BIP146's LOW_S).
  let HALF_N : Nat = 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0;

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

  // Core's `CPubKey::CheckLowS` on a DER signature without its hash type:
  // it parses laxly and S is at most N / 2. A signature that doesn't parse
  // isn't low.
  public func isLowS(sig : Blob) : Bool {
    switch (Der.decodeSignatureLax(sig)) {
      case (#ok { s }) s <= HALF_N;
      case (#err _) false;
    };
  };

  // ECDSA as Core's `CPubKey::Verify(hash, sig)`: `key` as libsecp256k1's
  // `ec_pubkey_parse` takes it, `hash` 32 bytes (the signature hash),
  // `sig` DER without the hash type byte, parsed laxly. A high S is
  // accepted (Core normalizes it first); LOW_S is a script flag, not part
  // of the check.
  //
  // A signature over MAX_SIG_SIZE bytes fails. No script can pass one:
  // a push or a witness item holds at most 520 bytes (Core's
  // MAX_SCRIPT_ELEMENT_SIZE), the hash type byte included. The bound
  // keeps a verifier's work per check constant whatever its input.
  public let MAX_SIG_SIZE = 519;

  public func verifyEcdsa(key : Blob, hash : Blob, sig : Blob) : Bool {
    sig.size() <= MAX_SIG_SIZE and Ecdsa.verifyBitcoin(sig, key.toArray(), hash.toArray());
  };

  // BIP340 verification: `key` the 32-byte x-only public key, `msg` the
  // message (32 bytes in Bitcoin), `sig` 64 bytes (r, s). Exactly BIP340's
  // Verify, as motoko-bitcoin's `Schnorr.verifyBytes`.
  public func verifySchnorr(key : Blob, msg : Blob, sig : Blob) : Bool {
    Schnorr.verifyBytes(sig.toArray(), key.toArray(), msg.toArray());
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
