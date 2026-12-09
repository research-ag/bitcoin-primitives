// The legacy signature hash's worst case: it hashes the whole transaction
// once per signature, so a transaction of n P2PKH inputs costs about n
// times its own size. Columns are standard-size transactions (100 kB is
// the limit, 400,000 weight units) of copies of one mainnet P2PKH input
// (fixtures/Inputs.mo), each spending its own outpoint, one output.
//
// "first input" is the context and input 0, "all inputs" every input:
// interpreter and signature hashes, checks collected, not verified.

import Array "mo:core/Array";
import List "mo:core/List";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Runtime "mo:core/Runtime";
import Bench "mo:bench-helper";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Tx "../src/Tx";
import F "fixtures/Inputs";

module {
  public func init() : Bench.V1 {
    let sizes = [10_000, 50_000, 100_000];
    let schema : Bench.Schema = {
      name = "Legacy signature hash, worst case";
      description = "P2PKH-only transactions of 10, 50 and 100 kB";
      rows = ["first input", "all inputs"];
      cols = ["10 kB", "50 kB", "100 kB"];
    };

    let (_, _, raw, spent) = F.INPUTS[0];
    let template = switch (Tx.parse(Header.hexToBlob(raw))) {
      case (#ok tx) tx;
      case (#err e) Runtime.trap(e);
    };
    let scriptSig = template.inputs[0].scriptSig;
    let prev : Tx.Output = { script = Header.hexToBlob(spent[0].0); value = spent[0].1 };

    // version, inputs, one P2PKH output, locktime.
    func build(size : Nat) : (Tx.Tx, [Tx.Output]) {
      let inputSize = 32 + 4 + Tx.compactSizeBytes(scriptSig.size()).size() + scriptSig.size() + 4;
      let n = (size - 4 - 3 - 1 - 34 - 4 : Nat) / inputSize;
      let b = List.empty<Nat8>();
      func bytes(x : Blob) { for (v in x.values()) b.add(v) };
      bytes("\01\00\00\00");
      bytes(Tx.compactSizeBytes(n));
      for (i in Nat.range(0, n)) {
        bytes(Array.tabulate<Nat8>(32, func j = ((i / (256 ** (j % 4))) % 256).toNat8()).toBlob());
        bytes("\00\00\00\00");
        bytes(Tx.compactSizeBytes(scriptSig.size()));
        bytes(scriptSig);
        bytes("\ff\ff\ff\ff");
      };
      bytes("\01");
      bytes("\e8\03\00\00\00\00\00\00");
      bytes(Tx.compactSizeBytes(prev.script.size()));
      bytes(prev.script);
      bytes("\00\00\00\00");
      let tx = switch (Tx.parse(b.toArray().toBlob())) {
        case (#ok tx) tx;
        case (#err e) Runtime.trap(e);
      };
      (tx, Array.tabulate<Tx.Output>(n, func _ = prev));
    };
    let txs = sizes.map<Nat, (Tx.Tx, [Tx.Output])>(func s = build(s));

    func run(ctx : Interpreter.Context, i : Nat) {
      switch (Interpreter.verifyInput(ctx, i, Interpreter.STANDARD, List.empty<Check.Check>())) {
        case (#ok) {};
        case (#err e) Runtime.trap(e);
      };
    };

    Bench.V1(
      schema,
      func(ri : Nat, ci : Nat) {
        let (tx, spent) = txs[ci];
        let ctx = Interpreter.context(tx, spent);
        if (ri == 0) {
          run(ctx, 0);
        } else {
          for (i in Nat.range(0, tx.inputs.size())) run(ctx, i);
        };
      },
    );
  };
};
