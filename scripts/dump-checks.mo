// Prints every distinct check the interpreter collects from the test
// vectors (test/fixtures/ScriptVectors.mo), each with Check.verify's
// verdict, for the Rust verifier to compare against (block-explorer's
// verifier/examples/crosscheck.rs reads this format):
//
//   moc $(mops sources) -wasi-system-api -o dump.wasm scripts/dump-checks.mo
//   wasmtime dump.wasm > checks.txt
//
// Every run of Interpreter.test.mo, plus the BIP340 vectors as Schnorr
// checks and the BIP341 commitments with both parities.

import Array "mo:core/Array";
import List "mo:core/List";
import Nat "mo:core/Nat";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Tx "../src/Tx";
import V "../test/fixtures/ScriptVectors";
import Dump "Dump";

func unhex(t : Text) : Blob = Header.hexToBlob(t);

let printer = Dump.Printer(true);
func emit(c : Check.Check) = ignore printer.print(c);

func parse(raw : Text) : Tx.Tx {
  switch (Tx.parse(unhex(raw))) {
    case (#ok tx) tx;
    case (#err _) Dump.fail("fixture transaction doesn't parse");
  };
};

func run(tx : Tx.Tx, spent : [Tx.Output], flags : Nat32) {
  let ctx = Interpreter.context(tx, spent);
  for (i in Nat.range(0, tx.inputs.size())) {
    let out = List.empty<Check.Check>();
    ignore Interpreter.verifyInput(ctx, i, flags, out);
    for (c in out.values()) emit(c);
  };
};

Dump.header("Core v31.3 script_tests.json, tx_valid.json, tx_invalid.json; BIP340; BIP341");

for (t in V.SCRIPT_TESTS.values()) {
  let tx = parse(t.tx);
  let spent = [{ script = unhex(t.script); value = t.value }];
  for (flags in ([t.flags].concat(t.variations)).values()) run(tx, spent, flags);
};

for (t in (V.TX_VALID.concat(V.TX_INVALID)).values()) {
  let tx = parse(t.tx);
  let spent = t.spent.map<(Text, Nat64), Tx.Output>(func(s, v) = { script = unhex(s); value = v });
  for ((flags, _) in t.runs.values()) run(tx, spent, flags);
};

for (t in V.BIP340.values()) {
  emit(#schnorr { key = unhex(t.key); sighash = unhex(t.msg); sig = unhex(t.sig) });
};

for (t in V.BIP341_KEYPATH.values()) {
  let tx = parse(t.tx);
  let spent = t.spent.map<(Text, Nat64), Tx.Output>(func(s, v) = { script = unhex(s); value = v });
  run(tx, spent, Interpreter.STANDARD);
};

for (t in V.BIP341_LEAVES.values()) {
  let c = Interpreter.taprootCommitment(unhex(t.control), unhex(t.output), Interpreter.tapleafHash(t.leafVersion, unhex(t.script)));
  emit(c);
  switch c {
    case (#taptweak tw) emit(#taptweak { tw with odd = not tw.odd });
    case _ {};
  };
};

printer.footer();
