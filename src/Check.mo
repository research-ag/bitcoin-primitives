// The signature checks a script interpreter collects instead of verifying
// them (see `Interpreter`): what a verifier needs, and nothing more. No
// transaction, no spent output: every hash is computed by the collector.
//
// Four kinds:
//   - #ecdsa: a public key as pushed (33 or 65 bytes, as Core's
//     `CPubKey` takes it), the signature hash, and the DER signature
//     without its hash-type byte. Verified as Core's `CPubKey::Verify`:
//     lax DER, S normalized.
//   - #schnorr: a 32-byte x-only key, the BIP341 signature hash, and the
//     64-byte signature without its hash-type byte. BIP340, on a 32-byte
//     hash: a hash of any other size fails, as in Core.
//   - #multisig: legacy `OP_CHECKMULTISIG`, as one unit, since which key a
//     signature belongs to depends on earlier results. The keys and the
//     signatures in stack order, each signature with its own hash. The
//     verifier matches them in order as Core does: a signature is tried
//     against the next key; on a match both advance, otherwise only the
//     key. It fails when more signatures remain than keys. A signature
//     may be empty (`sig = ""`, and then `sighash = ""`): it matches no
//     key, as in Core, so the unit fails. The interpreter collects such a
//     unit only without NULLFAIL (with it, an empty signature among
//     non-empty ones is a script error).
//   - #taptweak: a taproot script-path spend's commitment, BIP341: the
//     internal x-only key, the TapTweak hash, the output key and its y
//     parity. It is the same kind of work as a signature check (a point
//     multiplication), so it is collected too.
//
// The kind is explicit, not inferred from sizes: a 32-byte push in a
// legacy script is an invalid ECDSA key, not a Schnorr one.

import Secp256k1 "Secp256k1";

module {

  public type Signed = { sighash : Blob; sig : Blob };

  public type Check = {
    #ecdsa : { key : Blob; sighash : Blob; sig : Blob };
    #schnorr : { key : Blob; sighash : Blob; sig : Blob };
    #multisig : { keys : [Blob]; sigs : [Signed] };
    #taptweak : { internal : Blob; tweak : Blob; output : Blob; odd : Bool };
  };

  // Whether the check passes.
  public func verify(c : Check) : Bool {
    switch c {
      case (#ecdsa { key; sighash; sig }) Secp256k1.verifyEcdsa(key, sighash, sig);
      // A signature hash is 32 bytes (Core's `XOnlyPubKey::VerifySchnorr`
      // takes a uint256); BIP340 itself allows any message size.
      case (#schnorr { key; sighash; sig }) sighash.size() == 32 and Secp256k1.verifySchnorr(key, sighash, sig);
      case (#multisig { keys; sigs }) matchInOrder(keys, sigs);
      case (#taptweak { internal; tweak; output; odd }) Secp256k1.checkTapTweak(internal, tweak, output, odd);
    };
  };

  // Core's CHECKMULTISIG loop, with every pair verified.
  func matchInOrder(keys : [Blob], sigs : [Signed]) : Bool {
    let m = sigs.size();
    let n = keys.size();
    var isig = 0;
    var ikey = 0;
    while (isig < m) {
      // More signatures left than keys: too many have failed.
      if ((m - isig : Nat) > (n - ikey : Nat)) return false;
      let s = sigs[isig];
      if (Secp256k1.verifyEcdsa(keys[ikey], s.sighash, s.sig)) isig += 1;
      ikey += 1;
    };
    true;
  };

  // The most signature verifications the check can take: 1, or a
  // multisig unit's key count (it may try every key).
  public func cost(c : Check) : Nat {
    switch c {
      case (#multisig { keys }) keys.size();
      case _ 1;
    };
  };

};
