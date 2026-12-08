// Benchmarks for the collecting interpreter (src/Interpreter): one input's
// scripts with its signature hashes, no signature verified.
//
// Rows are mainnet transactions, one per input kind (fixtures/Inputs.mo),
// run with Core's standard flags. "first input" is the transaction's
// context and its input 0, so it includes the hashes BIP143 and BIP341
// share across inputs; "next input" is input 1 once input 0 has run,
// i.e. without them ("-": a one-input transaction).

import Array "mo:core/Array";
import List "mo:core/List";
import Nat "mo:core/Nat";
import Runtime "mo:core/Runtime";
import Bench "mo:bench-helper";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Tx "../src/Tx";
import F "fixtures/Inputs";

module {
  public func init() : Bench.V1 {
    let schema : Bench.Schema = {
      name = "Interpreter";
      description = "One input's scripts and signature hashes, checks collected, not verified";
      rows = F.INPUTS.map<(Text, Text, Text, [(Text, Nat64)]), Text>(func(name, _, _, _) = name);
      cols = ["first input", "next input"];
    };

    let txs : [(Tx.Tx, [Tx.Output])] = F.INPUTS.map<(Text, Text, Text, [(Text, Nat64)]), (Tx.Tx, [Tx.Output])>(
      func(_, _, raw, spent) {
        let tx = switch (Tx.parse(Header.hexToBlob(raw))) {
          case (#ok tx) tx;
          case (#err e) Runtime.trap(e);
        };
        (tx, spent.map<(Text, Nat64), Tx.Output>(func(s, v) = { script = Header.hexToBlob(s); value = v }));
      }
    );

    func run(ctx : Interpreter.Context, i : Nat) {
      switch (Interpreter.verifyInput(ctx, i, Interpreter.STANDARD, List.empty<Check.Check>())) {
        case (#ok) {};
        case (#err e) Runtime.trap(e);
      };
    };

    // Contexts with input 0 already run, for "next input".
    let warm = txs.map<(Tx.Tx, [Tx.Output]), Interpreter.Context>(
      func(tx, spent) {
        let ctx = Interpreter.context(tx, spent);
        run(ctx, 0);
        ctx;
      }
    );

    Bench.V1(
      schema,
      func(ri : Nat, ci : Nat) {
        let (tx, spent) = txs[ri];
        if (ci == 0) {
          run(Interpreter.context(tx, spent), 0);
        } else if (tx.inputs.size() > 1) {
          run(warm[ri], 1);
        };
      },
    );
  };
};
