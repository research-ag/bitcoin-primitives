// Benchmarks for the Motoko verifier (src/Check, src/Secp256k1): one check
// of each kind, collected from mainnet inputs (fixtures/Inputs.mo).

import Array "mo:core/Array";
import List "mo:core/List";
import Runtime "mo:core/Runtime";
import Bench "mo:bench-helper";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Tx "../src/Tx";
import F "fixtures/Inputs";

module {
  public func init() : Bench.V1 {
    // The checks of input 0 of each fixture transaction, by its kind.
    func checks(kind : Text) : [Check.Check] {
      for ((name, _, raw, spent) in F.INPUTS.values()) {
        if (name == kind) {
          let tx = switch (Tx.parse(Header.hexToBlob(raw))) {
            case (#ok tx) tx;
            case (#err e) Runtime.trap(e);
          };
          let ctx = Interpreter.context(tx, spent.map<(Text, Nat64), Tx.Output>(func(s, v) = { script = Header.hexToBlob(s); value = v }));
          let out = List.empty<Check.Check>();
          switch (Interpreter.verifyInput(ctx, 0, Interpreter.STANDARD, out)) {
            case (#ok) return out.toArray();
            case (#err e) Runtime.trap(e);
          };
        };
      };
      Runtime.trap("no fixture " # kind);
    };

    let p2tr = checks("p2tr script path (inscription)");
    let cases : [(Text, Check.Check)] = [
      ("ecdsa, compressed key", checks("p2pkh")[0]),
      ("ecdsa, uncompressed key", checks("p2pkh, uncompressed key")[0]),
      ("multisig 2-of-3 (p2sh)", checks("p2sh 2-of-3")[0]),
      ("schnorr (key path)", checks("p2tr key path")[0]),
      ("taptweak (script path)", p2tr[0]),
      ("schnorr (tapscript)", p2tr[1]),
    ];
    for ((name, c) in cases.values()) {
      if (not Check.verify(c)) Runtime.trap(name # " fails");
    };

    let schema : Bench.Schema = {
      name = "Checks";
      description = "Check.verify on one check of each kind";
      rows = cases.map<(Text, Check.Check), Text>(func(n, _) = n);
      cols = ["Motoko"];
    };

    Bench.V1(
      schema,
      func(ri : Nat, _ : Nat) {
        ignore Check.verify(cases[ri].1);
      },
    );
  };
};
