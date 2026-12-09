// Runs every input of a staged mainnet block (scripts/.blocks/Block.mo,
// from scripts/stage-block.py) through the interpreter with consensus flags
// (Interpreter.MANDATORY) and verifies every check in Motoko: each input
// must return #ok and all its checks must pass. Also runs Core's standard
// flags and counts the inputs they reject (information, not a failure).
//
// Prints every distinct check with its verdict (Dump.mo's format, for the
// Rust verifier's crosscheck), then a summary per input kind; traps on any
// input that fails.
//
//   mkdir -p scripts/.blocks
//   python3 scripts/stage-block.py block.json.gz > scripts/.blocks/Block.mo
//   moc $(mops sources) -wasi-system-api -o blocks.wasm scripts/dump-blocks.mo
//   wasmtime blocks.wasm > checks-block.txt

import Array "mo:core/Array";
import Debug "mo:core/Debug";
import List "mo:core/List";
import Map "mo:core/Map";
import Nat "mo:core/Nat";
import Text "mo:core/Text";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Tx "../src/Tx";
import B ".blocks/Block";
import Dump "Dump";

func unhex(t : Text) : Blob = Header.hexToBlob(t);

type Tally = {
  var inputs : Nat;
  var checks : Nat;
  var nonStandard : Nat;
};

let printer = Dump.Printer();
let tallies = Map.empty<Text, Tally>();
func tally(kind : Text) : Tally {
  switch (tallies.get(Text.compare, kind)) {
    case (?t) t;
    case null {
      let t : Tally = { var inputs = 0; var checks = 0; var nonStandard = 0 };
      tallies.add(Text.compare, kind, t);
      t;
    };
  };
};

Dump.header("mainnet block " # B.HEIGHT.toText() # " " # B.HASH);

var failures = 0;
var nonStandard = 0;
for ((raw, prevouts) in B.TXS.values()) {
  let tx = switch (Tx.parse(unhex(raw))) {
    case (#ok tx) tx;
    case (#err e) Dump.fail("transaction doesn't parse: " # e);
  };
  let spent = prevouts.map<(Text, Nat64, Text), Tx.Output>(func(s, v, _) = { script = unhex(s); value = v });
  let ctx = Interpreter.context(tx, spent);
  for (i in Nat.range(0, tx.inputs.size())) {
    let t = tally(prevouts[i].2);
    t.inputs += 1;
    let out = List.empty<Check.Check>();
    switch (Interpreter.verifyInput(ctx, i, Interpreter.MANDATORY, out)) {
      case (#err e) {
        failures += 1;
        Debug.print("# FAIL input " # i.toText() # " of " # raw # ": " # e);
      };
      case (#ok) {};
    };
    for (c in out.values()) {
      t.checks += 1;
      if (not printer.print(c)) {
        failures += 1;
        Debug.print("# FAIL check of input " # i.toText() # " of " # raw);
      };
    };
    switch (Interpreter.verifyInput(ctx, i, Interpreter.STANDARD, List.empty())) {
      case (#err e) {
        t.nonStandard += 1;
        nonStandard += 1;
        Debug.print("# non-standard input " # i.toText() # " (" # prevouts[i].2 # "): " # e);
      };
      case (#ok) {};
    };
  };
};

printer.footer();
Debug.print("# block " # B.HEIGHT.toText() # ": " # B.TXS.size().toText() # " transactions");
for ((kind, t) in tallies.entries()) {
  Debug.print("# " # kind # ": " # t.inputs.toText() # " inputs, " # t.checks.toText() # " checks, " # t.nonStandard.toText() # " rejected by standard flags");
};
Debug.print("# failures: " # failures.toText() # ", non-standard inputs: " # nonStandard.toText());
if (failures > 0) Dump.fail("inputs failed");
