// @testmode wasi
// Tests for the collecting script interpreter, its signature hashes and
// the Motoko verifier, on Bitcoin Core v31.3's vectors (script_tests.json,
// tx_valid.json, tx_invalid.json, sighash.json, bip341_wallet_vectors.json)
// and BIP340's (fixtures/ScriptVectors.mo).
//
// A run's result is ours: the interpreter's error, or else valid iff every
// check it collected verifies (Check.verify). Against Core's:
//   - Core invalid: ours must be invalid. For script_tests.json's main
//     runs the error must be Core's too, unless a collected check failed
//     (Core's error then comes from the failed signature: NULLFAIL,
//     EVAL_FALSE, ..., where ours comes from assuming it passed).
//   - Core valid: ours must be valid, except where the input is valid only
//     because a non-empty signature fails (`<sig> <key> CHECKSIG NOT`
//     without NULLFAIL). The interpreter assumes such a signature passes,
//     so it says invalid. Those runs are listed below, not skipped: the
//     test fails if the list is wrong in either direction, and each needs
//     a failing check and no NULLFAIL.

import { test; suite; expect } "mo:test";
import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Debug "mo:core/Debug";
import Runtime "mo:core/Runtime";
import List "mo:core/List";
import Map "mo:core/Map";
import Nat "mo:core/Nat";
import Nat32 "mo:core/Nat32";
import Text "mo:core/Text";

import Check "../src/Check";
import Header "../src/Header";
import Interpreter "../src/Interpreter";
import Secp256k1 "../src/Secp256k1";
import Sighash "../src/Sighash";
import Tx "../src/Tx";
import V "fixtures/ScriptVectors";

func unhex(t : Text) : Blob = Header.hexToBlob(t);
func hex(b : Blob) : Text = Header.bytesToHex(b);

func parse(raw : Text) : Tx.Tx {
  switch (Tx.parse(unhex(raw))) {
    case (#ok tx) tx;
    case (#err e) Runtime.trap("fixture transaction doesn't parse: " # e);
  };
};

func outputs(spent : [(Text, Nat64)]) : [Tx.Output] = spent.map<(Text, Nat64), Tx.Output>(func(s, v) = { script = unhex(s); value = v });

// Check.verify, memoized: the same checks recur across flag variations.
let memo = Map.empty<Text, Bool>();
var verifications = 0;
func verified(c : Check.Check) : Bool {
  let k = debug_show c;
  switch (memo.get(Text.compare, k)) {
    case (?r) r;
    case null {
      let r = Check.verify(c);
      verifications += 1;
      memo.add(Text.compare, k, r);
      r;
    };
  };
};

type Outcome = {
  valid : Bool;
  // The interpreter's error, or "" when it returned #ok.
  error : Text;
  // A collected check failed.
  failed : Bool;
};

func outcome(collected : List.List<Check.Check>, r : { #ok; #err : Text }) : Outcome {
  var failed = false;
  for (c in collected.values()) if (not verified(c)) failed := true;
  switch r {
    case (#err e) ({ valid = false; error = e; failed });
    case (#ok) ({ valid = not failed; error = ""; failed });
  };
};

func runInput(tx : Tx.Tx, spent : [Tx.Output], nIn : Nat, flags : Nat32) : Outcome {
  let ctx = Interpreter.context(tx, spent);
  let out = List.empty<Check.Check>();
  let r : { #ok; #err : Text } = switch (Interpreter.verifyInput(ctx, nIn, flags, out)) {
    case (#ok) #ok;
    case (#err e) #err e;
  };
  outcome(out, r);
};

// Core's CheckTxScripts: inputs in order, stopping at the first invalid.
func runTx(tx : Tx.Tx, spent : [Tx.Output], flags : Nat32) : Outcome {
  let ctx = Interpreter.context(tx, spent);
  var failed = false;
  for (i in Nat.range(0, tx.inputs.size())) {
    let out = List.empty<Check.Check>();
    let r : { #ok; #err : Text } = switch (Interpreter.verifyInput(ctx, i, flags, out)) {
      case (#ok) #ok;
      case (#err e) #err e;
    };
    let o = outcome(out, r);
    if (o.failed) failed := true;
    if (not o.valid) return { o with failed };
  };
  { valid = true; error = ""; failed };
};

func flagNames(f : Nat32) : Text {
  var t = "";
  for ((name, bit) in Interpreter.FLAG_NAMES.values()) {
    if (f & bit != 0) t := (if (t == "") "" else t # ",") # name;
  };
  if (t == "") "NONE" else t;
};

// ---------------------------------------------------------------------------
// The runs that are valid only because a non-empty signature fails.

// script_tests.json, by index (main run or a variation): each a
// CHECKSIG or CHECKMULTISIG on a signature that fails, then NOT (or a
// 0-of-n spend's signatures: 1268), without NULLFAIL.
let DIVERGENT_SCRIPT_TESTS : [Nat] = [591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 1_049, 1_061, 1_066, 1_074, 1_090, 1_097, 1_101, 1_268];
// tx_valid.json / tx_invalid.json, by index (any run Core expects valid):
// tx_valid.json 67 (CHECKSIG NOT on an empty key) and 73 (CHECKMULTISIG
// NOT with signatures that fail).
let DIVERGENT_TX_VALID : [Nat] = [67, 73];
let DIVERGENT_TX_INVALID : [Nat] = [];
// script_tests.json main runs where the interpreter's error differs from
// Core's: (index, ours).
let ERROR_NAMES : [(Nat, Text)] = [];

suite(
  "script_tests.json",
  func() {
    test(
      "every run as Core's DoTest",
      func() {
        let problems = List.empty<Text>();
        let divergent = List.empty<Nat>();
        let names = List.empty<(Nat, Text)>();
        var runs = 0;
        for (t in V.SCRIPT_TESTS.values()) {
          let tx = parse(t.tx);
          let spent = [{ script = unhex(t.script); value = t.value }];
          let expectValid = t.error == "OK";
          var diverged = false;
          for (flags in ([t.flags].concat(t.variations)).values()) {
            runs += 1;
            let o = runInput(tx, spent, 0, flags);
            let main = flags == t.flags;
            if (expectValid and not o.valid) {
              if (o.failed and flags & Interpreter.NULLFAIL == 0) {
                diverged := true;
              } else {
                problems.add("#" # t.index.toText() # " flags " # flagNames(flags) # ": invalid (" # o.error # "), Core: OK");
              };
            } else if (not expectValid and o.valid) {
              problems.add("#" # t.index.toText() # " flags " # flagNames(flags) # ": valid, Core: " # t.error);
            } else if (main and not expectValid and not o.failed and o.error != t.error) {
              names.add((t.index, o.error));
            };
          };
          if (diverged) divergent.add(t.index);
        };
        for (p in problems.values()) Debug.print(p);
        Debug.print("script_tests.json: " # V.SCRIPT_TESTS.size().toText() # " tests, " # runs.toText() # " runs, " # verifications.toText() # " checks verified so far");
        Debug.print("divergent: " # debug_show divergent.toArray());
        Debug.print("error names: " # debug_show names.toArray());
        expect.nat(problems.size()).equal(0);
        expect.text(debug_show divergent.toArray()).equal(debug_show DIVERGENT_SCRIPT_TESTS);
        expect.text(debug_show names.toArray()).equal(debug_show ERROR_NAMES);
      },
    );
  },
);

func txSuite(name : Text, vectors : [V.TxTest], listed : [Nat]) {
  suite(
    name,
    func() {
      test(
        "every run as Core's transaction_tests",
        func() {
          let problems = List.empty<Text>();
          let divergent = List.empty<Nat>();
          var runs = 0;
          for (t in vectors.values()) {
            let tx = parse(t.tx);
            let spent = outputs(t.spent);
            var diverged = false;
            for ((flags, expectValid) in t.runs.values()) {
              runs += 1;
              let o = runTx(tx, spent, flags);
              if (expectValid and not o.valid) {
                if (o.failed and flags & Interpreter.NULLFAIL == 0) {
                  diverged := true;
                } else {
                  problems.add("#" # t.index.toText() # " flags " # flagNames(flags) # ": invalid (" # o.error # "), Core: valid");
                };
              } else if (not expectValid and o.valid) {
                problems.add("#" # t.index.toText() # " flags " # flagNames(flags) # ": valid, Core: invalid");
              };
            };
            if (diverged) divergent.add(t.index);
          };
          for (p in problems.values()) Debug.print(p);
          Debug.print(name # ": " # vectors.size().toText() # " tests, " # runs.toText() # " runs");
          Debug.print("divergent: " # debug_show divergent.toArray());
          expect.nat(problems.size()).equal(0);
          expect.text(debug_show divergent.toArray()).equal(debug_show listed);
        },
      );
    },
  );
};

txSuite("tx_valid.json", V.TX_VALID, DIVERGENT_TX_VALID);
txSuite("tx_invalid.json", V.TX_INVALID, DIVERGENT_TX_INVALID);

suite(
  "sighash.json",
  func() {
    test(
      "legacy signature hashes",
      func() {
        var wrong = 0;
        for (t in V.SIGHASH.values()) {
          let tx = parse(t.tx);
          let h = Sighash.legacy(Sighash.cache(tx, []), unhex(t.script), t.nIn, t.hashType);
          if (hex(h) != t.hash) {
            wrong += 1;
            Debug.print("sighash: " # t.tx # " " # t.script # " " # t.nIn.toText() # " " # t.hashType.toText() # ": " # hex(h) # ", expected " # t.hash);
          };
        };
        expect.nat(wrong).equal(0);
      },
    );
  },
);

suite(
  "BIP340",
  func() {
    test(
      "test-vectors.csv",
      func() {
        for (t in V.BIP340.values()) {
          let r = Secp256k1.verifySchnorr(unhex(t.key), unhex(t.msg), unhex(t.sig));
          if (r != t.valid) Debug.print("BIP340 #" # t.index.toText() # " " # t.comment);
          expect.bool(r).equal(t.valid);
        };
      },
    );
    test(
      "Check.verify takes 32-byte messages only",
      func() {
        var other = 0;
        for (t in V.BIP340.values()) {
          let c = #schnorr { key = unhex(t.key); sighash = unhex(t.msg); sig = unhex(t.sig) };
          let size = t.msg.size() / 2;
          if (size != 32) other += 1;
          expect.bool(Check.verify(c)).equal(t.valid and size == 32);
        };
        // The vectors with 0, 1, 17 and 100-byte messages, all valid.
        expect.nat(other).equal(4);
      },
    );
  },
);

suite(
  "BIP341",
  func() {
    test(
      "key-path signature hashes and spends",
      func() {
        for (t in V.BIP341_KEYPATH.values()) {
          let tx = parse(t.tx);
          let spent = outputs(t.spent);
          let h = Sighash.taproot(Sighash.cache(tx, spent), t.nIn, t.hashType, null, null);
          expect.text(switch h { case (?h) hex(h); case null "null" }).equal(t.sighash);
          let out = List.empty<Check.Check>();
          let r = Interpreter.verifyInput(Interpreter.context(tx, spent), t.nIn, Interpreter.STANDARD, out);
          expect.bool(r == #ok).equal(true);
          expect.nat(out.size()).equal(1);
          switch (out.at(0)) {
            case (#schnorr c) {
              expect.text(hex(c.sighash)).equal(t.sighash);
              expect.bool(Check.verify(#schnorr c)).equal(true);
            };
            case _ expect.bool(false).equal(true);
          };
        };
      },
    );
    test(
      "script leaves: leaf hashes and commitments",
      func() {
        for (t in V.BIP341_LEAVES.values()) {
          let lh = Interpreter.tapleafHash(t.leafVersion, unhex(t.script));
          expect.text(hex(lh)).equal(t.leafHash);
          let c = Interpreter.taprootCommitment(unhex(t.control), unhex(t.output), lh);
          switch c {
            case (#taptweak tw) {
              expect.text(hex(tw.tweak)).equal(t.tweak);
              expect.text(hex(tw.internal)).equal(t.internal);
            };
            case _ expect.bool(false).equal(true);
          };
          expect.bool(Check.verify(c)).equal(true);
          // The other parity fails.
          switch c {
            case (#taptweak tw) expect.bool(Check.verify(#taptweak { tw with odd = not tw.odd })).equal(false);
            case _ {};
          };
        };
      },
    );
    test(
      "key-only outputs: tweaks",
      func() {
        for (t in V.BIP341_TWEAKS.values()) {
          let internal = unhex(t.internal);
          let tweak = Interpreter.tapTweak(internal, null);
          expect.text(hex(tweak)).equal(t.tweak);
          let even = Secp256k1.checkTapTweak(internal, tweak, unhex(t.output), false);
          let odd = Secp256k1.checkTapTweak(internal, tweak, unhex(t.output), true);
          expect.bool(even != odd).equal(true);
        };
      },
    );
  },
);

suite(
  "The caller's errors",
  func() {
    test(
      "spent outputs that don't match the inputs, an input that isn't there",
      func() {
        // A tx_valid.json entry with two inputs.
        let ?t = V.TX_VALID.find(func(t : V.TxTest) : Bool = t.spent.size() == 2) else Runtime.trap("no two-input vector");
        let tx = parse(t.tx);
        let spent = outputs(t.spent);
        switch (Interpreter.verifyTx(tx, [spent[0]], Interpreter.MANDATORY)) {
          case (#err(0, e)) expect.text(e).equal("SPENT_OUTPUTS_MISMATCH");
          case _ expect.bool(false).equal(true);
        };
        let out = List.empty<Check.Check>();
        switch (Interpreter.verifyInput(Interpreter.context(tx, spent), 2, Interpreter.MANDATORY, out)) {
          case (#err e) expect.text(e).equal("TX_INDEX");
          case (#ok) expect.bool(false).equal(true);
        };
      },
    );
  },
);
