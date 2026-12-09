// Check.verify on a sample of mainnet checks and variants derived from them
// (fixtures/MainnetChecks.mo, from scripts/sample-checks.py), which reach
// every branch of the Motoko verifier: each kind, both taproot parities,
// every way a taproot commitment fails, the signature size bound, multisig
// units matched in order, with a key skipped and with too many failing, and
// the ECDSA cases Bitcoin adds (high S, lax DER, hybrid keys). Whole blocks
// are verified by the block explorer's Rust verifier (dump-blocks.mo); every
// verdict here agrees with it, i.e. with libsecp256k1.

import { test; suite; expect } "mo:test";
import Array "mo:core/Array";

import Check "../src/Check";
import Header "../src/Header";
import M "fixtures/MainnetChecks";

func unhex(t : Text) : Blob = Header.hexToBlob(t);

func check(c : M.Check) : Check.Check {
  switch c {
    case (#ecdsa e) #ecdsa { key = unhex(e.key); sighash = unhex(e.sighash); sig = unhex(e.sig) };
    case (#schnorr s) #schnorr { key = unhex(s.key); sighash = unhex(s.sighash); sig = unhex(s.sig) };
    case (#taptweak t) #taptweak {
      internal = unhex(t.internal);
      tweak = unhex(t.tweak);
      output = unhex(t.output);
      odd = t.odd;
    };
    case (#multisig m) #multisig {
      keys = m.keys.map(unhex);
      sigs = m.sigs.map<M.Signed, Check.Signed>(func s = { sighash = unhex(s.sighash); sig = unhex(s.sig) });
    };
  };
};

suite(
  "Check.verify: mainnet sample",
  func() {
    for (c in M.CASES.values()) {
      test(c.name, func() = expect.bool(Check.verify(check(c.check))).equal(c.verdict));
    };
  },
);
