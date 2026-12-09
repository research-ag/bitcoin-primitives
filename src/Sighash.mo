// The three signature-hash algorithms, as Bitcoin Core computes them
// (script/interpreter.cpp, `SignatureHash` and `SignatureHashSchnorr`):
//
//   - legacy, for bare and P2SH scripts (`SigVersion::BASE`);
//   - BIP143, for witness v0 (P2WPKH, P2WSH);
//   - BIP341, for taproot key paths, and with BIP342's extension for
//     tapscript.
//
// A `Cache` holds a transaction's shared data: its serialized pieces and
// the hashes BIP143 and BIP341 share across inputs, each computed once, on
// first use (Core's `PrecomputedTransactionData`).
//
// Hashes are returned in internal byte order: the 32 bytes ECDSA and
// Schnorr sign. Core's test vectors print them reversed (`GetHex`).

import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Nat32 "mo:core/Nat32";
import Nat64 "mo:core/Nat64";
import VarArray "mo:core/VarArray";

import Sha256 "mo:sha2/Sha256";

import Tx "Tx";

module {

  public let ALL : Nat32 = 1;
  public let NONE : Nat32 = 2;
  public let SINGLE : Nat32 = 3;
  public let ANYONECANPAY : Nat32 = 0x80;
  // Taproot only: no hash-type byte, equivalent to ALL.
  public let DEFAULT : Nat8 = 0;

  // SHA256("TapSighash"), twice: the tagged hash's prefix.
  let TAPSIGHASH_TAG : Blob = "\f4\0a\48\df\4b\2a\70\c8\b4\92\4b\f2\65\46\61\ed\3d\95\fd\66\a3\13\eb\87\23\75\97\c6\28\e4\a0\31\f4\0a\48\df\4b\2a\70\c8\b4\92\4b\f2\65\46\61\ed\3d\95\fd\66\a3\13\eb\87\23\75\97\c6\28\e4\a0\31";

  // What legacy `SignatureHash` returns for SIGHASH_SINGLE without a
  // matching output: uint256 one, little-endian.
  public let ONE : Blob = "\01\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00";

  public type Cache = {
    tx : Tx.Tx;
    // The outputs the inputs spend, one per input, in order. Empty when
    // unknown: then taproot hashes can't be computed (`taproot` returns
    // null), as in Core.
    spent : [Tx.Output];
    version : Blob; // 4 bytes LE
    locktime : Blob; // 4 bytes LE
    outpoints : [Blob]; // per input, 36 bytes: txid, vout LE
    sequences : [Blob]; // per input, 4 bytes LE
    outputs : [Blob]; // per output: value LE, CompactSize, script
    inputCount : Blob; // CompactSize of the input count
    // Lazily: the legacy serialization of each input with its script
    // blanked, with its sequence (ALL) or zero (NONE, SINGLE).
    var blanked : ?[Blob];
    var blankedNoSeq : ?[Blob];
    var allOutputs : ?Blob; // CompactSize count, then every output
    // Lazily: single SHA256 of all prevouts, sequences, outputs, spent
    // amounts and spent scripts (BIP341), and their SHA256 (BIP143).
    var shaPrevouts : ?Blob;
    var shaSequences : ?Blob;
    var shaOutputs : ?Blob;
    var shaAmounts : ?Blob;
    var shaScripts : ?Blob;
    var hashPrevouts : ?Blob;
    var hashSequence : ?Blob;
    var hashOutputs : ?Blob;
    // SHA256 of one output (SIGHASH_SINGLE) with its index, for the
    // last input that asked: an input's checks run together, so each
    // input hashes its output once (Core's `m_output_hash`).
    var singleOutput : ?(Nat, Blob);
  };

  public func le32(x : Nat32) : Blob {
    [
      (x & 0xff).toNat8(),
      ((x >> 8) & 0xff).toNat8(),
      ((x >> 16) & 0xff).toNat8(),
      (x >> 24).toNat8(),
    ].toBlob();
  };

  public func le64(x : Nat64) : Blob {
    Array.tabulate<Nat8>(8, func i = ((x >> (8 * i.toNat64())) & 0xff).toNat8()).toBlob();
  };

  // A script with its CompactSize length, as `ss << script` writes it.
  public func withLength(script : Blob) : Blob {
    let prefix = Tx.compactSizeBytes(script.size());
    let p = prefix.size();
    let out = VarArray.repeat<Nat8>(0, p + script.size());
    var i = 0;
    while (i < p) { out[i] := prefix[i]; i += 1 };
    let n = script.size();
    var j = 0;
    while (j < n) { out[p + j] := script[j]; j += 1 };
    out.toBlob();
  };

  func concat(parts : [Blob]) : Blob {
    var total = 0;
    for (p in parts.values()) total += p.size();
    let out = VarArray.repeat<Nat8>(0, total);
    var j = 0;
    for (p in parts.values()) {
      let n = p.size();
      var i = 0;
      while (i < n) { out[j] := p[i]; i += 1; j += 1 };
    };
    out.toBlob();
  };

  func serializeOutput(o : Tx.Output) : Blob = concat([le64(o.value), withLength(o.script)]);

  // The cache for `tx` spending `spent` (one output per input, or `[]`).
  public func cache(tx : Tx.Tx, spent : [Tx.Output]) : Cache {
    {
      tx;
      spent;
      version = le32(tx.version);
      locktime = le32(tx.locktime);
      outpoints = tx.inputs.map<Tx.Input, Blob>(func i = concat([i.prevTxid, le32(i.prevVout)]));
      sequences = tx.inputs.map<Tx.Input, Blob>(func i = le32(i.sequence));
      outputs = tx.outputs.map(serializeOutput);
      inputCount = Tx.compactSizeBytes(tx.inputs.size());
      var blanked = null;
      var blankedNoSeq = null;
      var allOutputs = null;
      var shaPrevouts = null;
      var shaSequences = null;
      var shaOutputs = null;
      var shaAmounts = null;
      var shaScripts = null;
      var hashPrevouts = null;
      var hashSequence = null;
      var hashOutputs = null;
      var singleOutput = null;
    };
  };

  func sha256(parts : [Blob]) : Blob {
    let d = Sha256.new();
    for (p in parts.values()) d.writeBlob(p);
    d.sum();
  };

  // SHA256 of output `nIn`, which must exist.
  func singleOutputSha(c : Cache, nIn : Nat) : Blob {
    switch (c.singleOutput) {
      case (?(i, h)) { if (i == nIn) return h };
      case null {};
    };
    let h = sha256([c.outputs[nIn]]);
    c.singleOutput := ?(nIn, h);
    h;
  };

  func once(get : () -> ?Blob, set : Blob -> (), compute : () -> Blob) : Blob {
    switch (get()) {
      case (?h) h;
      case null { let h = compute(); set(h); h };
    };
  };

  func shaPrevouts(c : Cache) : Blob = once(func() = c.shaPrevouts, func h = c.shaPrevouts := ?h, func() = sha256(c.outpoints));
  func shaSequences(c : Cache) : Blob = once(func() = c.shaSequences, func h = c.shaSequences := ?h, func() = sha256(c.sequences));
  func shaOutputs(c : Cache) : Blob = once(func() = c.shaOutputs, func h = c.shaOutputs := ?h, func() = sha256(c.outputs));
  func shaAmounts(c : Cache) : Blob = once(func() = c.shaAmounts, func h = c.shaAmounts := ?h, func() = sha256(c.spent.map<Tx.Output, Blob>(func o = le64(o.value))));
  func shaScripts(c : Cache) : Blob = once(func() = c.shaScripts, func h = c.shaScripts := ?h, func() = sha256(c.spent.map<Tx.Output, Blob>(func o = withLength(o.script))));
  func hashPrevouts(c : Cache) : Blob = once(func() = c.hashPrevouts, func h = c.hashPrevouts := ?h, func() = sha256([shaPrevouts(c)]));
  func hashSequence(c : Cache) : Blob = once(func() = c.hashSequence, func h = c.hashSequence := ?h, func() = sha256([shaSequences(c)]));
  func hashOutputs(c : Cache) : Blob = once(func() = c.hashOutputs, func h = c.hashOutputs := ?h, func() = sha256([shaOutputs(c)]));

  let EMPTY_SCRIPT : Blob = "\00";
  let ZERO_SEQ : Blob = "\00\00\00\00";
  // CTxOut(): value -1, empty script.
  let NULL_OUTPUT : Blob = "\ff\ff\ff\ff\ff\ff\ff\ff\00";

  func blanked(c : Cache) : [Blob] {
    switch (c.blanked) {
      case (?b) b;
      case null {
        let b = Array.tabulate<Blob>(c.outpoints.size(), func i = concat([c.outpoints[i], EMPTY_SCRIPT, c.sequences[i]]));
        c.blanked := ?b;
        b;
      };
    };
  };

  func blankedNoSeq(c : Cache) : [Blob] {
    switch (c.blankedNoSeq) {
      case (?b) b;
      case null {
        let b = Array.tabulate<Blob>(c.outpoints.size(), func i = concat([c.outpoints[i], EMPTY_SCRIPT, ZERO_SEQ]));
        c.blankedNoSeq := ?b;
        b;
      };
    };
  };

  func allOutputs(c : Cache) : Blob {
    switch (c.allOutputs) {
      case (?b) b;
      case null {
        let b = concat([Tx.compactSizeBytes(c.outputs.size()), concat(c.outputs)]);
        c.allOutputs := ?b;
        b;
      };
    };
  };

  // ---------------------------------------------------------------------
  // Legacy.
  // ---------------------------------------------------------------------

  // `scriptCode` as legacy `SerializeScriptCode` writes it: its length less
  // one byte per OP_CODESEPARATOR, then the script without them. Core's
  // quirk is kept: when the script ends in a truncated push, the bytes from
  // the last separator up to where the failing read stopped are written,
  // not to the end, so the length prefix may be larger than what follows.
  func writeScriptCode(d : Sha256.Digest, script : Blob) {
    let size = script.size();
    // Pass 1: count separators (GetOp until it fails or the end).
    var seps = 0;
    var pc = 0;
    label count loop {
      switch (nextOp(script, pc)) {
        case (#ok(op, next)) { if (op == 0xab) seps += 1; pc := next };
        case (#end) break count;
        case (#fail _) break count;
      };
    };
    d.writeBlob(Tx.compactSizeBytes(size - seps : Nat));
    // Pass 2: write the runs between separators.
    var begin = 0;
    pc := 0;
    var stop = size;
    label write loop {
      switch (nextOp(script, pc)) {
        case (#ok(op, next)) {
          if (op == 0xab) {
            if (next - 1 : Nat > begin) d.writeAccessor(func i = script[i], begin, next - 1 - begin : Nat);
            begin := next;
          };
          pc := next;
        };
        case (#end) { stop := pc; break write };
        case (#fail at) { stop := at; break write };
      };
    };
    if (begin != size and stop > begin) d.writeAccessor(func i = script[i], begin, stop - begin : Nat);
  };

  // One step of Core's `GetScriptOp` at `pc`: the opcode and the position
  // after it and its push data; #end at the end; #fail with the position
  // where a truncated push stopped reading.
  public type Step = { #ok : (Nat8, Nat); #end; #fail : Nat };

  public func nextOp(script : Blob, pc0 : Nat) : Step {
    let end = script.size();
    if (pc0 >= end) return #end;
    let op = script[pc0];
    var pc = pc0 + 1;
    if (op <= 0x4e) {
      var n = 0;
      if (op < 0x4c) {
        n := op.toNat();
      } else if (op == 0x4c) {
        if (end - pc : Nat < 1) return #fail pc;
        n := script[pc].toNat();
        pc += 1;
      } else if (op == 0x4d) {
        if (end - pc : Nat < 2) return #fail pc;
        n := script[pc].toNat() + script[pc + 1].toNat() * 256;
        pc += 2;
      } else {
        if (end - pc : Nat < 4) return #fail pc;
        n := script[pc].toNat() + script[pc + 1].toNat() * 0x100 + script[pc + 2].toNat() * 0x1_0000 + script[pc + 3].toNat() * 0x100_0000;
        pc += 4;
      };
      if (end - pc : Nat < n) return #fail pc;
      pc += n;
    };
    #ok(op, pc);
  };

  // Legacy `SignatureHash` (SigVersion::BASE) of input `nIn` with
  // `scriptCode` (after the caller's FindAndDelete) and the full 32-bit
  // hash type, as the signature's last byte or a test's int32.
  public func legacy(c : Cache, scriptCode : Blob, nIn : Nat, hashType : Nat32) : Blob {
    let tx = c.tx;
    let base = hashType & 0x1f;
    let anyoneCanPay = hashType & ANYONECANPAY != 0;
    let single = base == SINGLE;
    let none = base == NONE;
    if (single and nIn >= tx.outputs.size()) return ONE;
    let d = Sha256.new();
    d.writeBlob(c.version);
    // Inputs.
    let blank = if (single or none) blankedNoSeq(c) else blanked(c);
    if (anyoneCanPay) {
      d.writeBlob("\01");
      d.writeBlob(c.outpoints[nIn]);
      writeScriptCode(d, scriptCode);
      d.writeBlob(c.sequences[nIn]);
    } else {
      d.writeBlob(c.inputCount);
      let n = c.outpoints.size();
      var i = 0;
      while (i < n) {
        if (i == nIn) {
          d.writeBlob(c.outpoints[i]);
          writeScriptCode(d, scriptCode);
          d.writeBlob(c.sequences[i]);
        } else {
          d.writeBlob(blank[i]);
        };
        i += 1;
      };
    };
    // Outputs.
    if (none) {
      d.writeBlob("\00");
    } else if (single) {
      d.writeBlob(Tx.compactSizeBytes(nIn + 1));
      var j = 0;
      while (j < nIn) { d.writeBlob(NULL_OUTPUT); j += 1 };
      d.writeBlob(c.outputs[nIn]);
    } else {
      d.writeBlob(allOutputs(c));
    };
    d.writeBlob(c.locktime);
    d.writeBlob(le32(hashType));
    d.sumDouble();
  };

  // ---------------------------------------------------------------------
  // BIP143 (witness v0).
  // ---------------------------------------------------------------------

  let ZERO32 : Blob = "\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00";

  // BIP143's signature hash of input `nIn` spending `amount`, with
  // `scriptCode` written as is (with its length), and the 32-bit hash type.
  public func segwitV0(c : Cache, scriptCode : Blob, nIn : Nat, hashType : Nat32, amount : Nat64) : Blob {
    let tx = c.tx;
    let base = hashType & 0x1f;
    let anyoneCanPay = hashType & ANYONECANPAY != 0;
    let d = Sha256.new();
    d.writeBlob(c.version);
    d.writeBlob(if (anyoneCanPay) ZERO32 else hashPrevouts(c));
    d.writeBlob(if (anyoneCanPay or base == SINGLE or base == NONE) ZERO32 else hashSequence(c));
    d.writeBlob(c.outpoints[nIn]);
    d.writeBlob(withLength(scriptCode));
    d.writeBlob(le64(amount));
    d.writeBlob(c.sequences[nIn]);
    let outputsHash = if (base != SINGLE and base != NONE) {
      hashOutputs(c);
    } else if (base == SINGLE and nIn < tx.outputs.size()) {
      sha256([singleOutputSha(c, nIn)]);
    } else ZERO32;
    d.writeBlob(outputsHash);
    d.writeBlob(c.locktime);
    d.writeBlob(le32(hashType));
    d.sumDouble();
  };

  // ---------------------------------------------------------------------
  // BIP341 / BIP342.
  // ---------------------------------------------------------------------

  // What a tapscript signature adds: the leaf's hash and the opcode
  // position of the last executed OP_CODESEPARATOR (0xffffffff if none).
  public type Tapscript = { leafHash : Blob; codesepPos : Nat32 };

  // BIP341's signature hash of input `nIn` (Core's `SignatureHashSchnorr`):
  // the hash-type byte (0 when the signature has none), the SHA256 of the
  // annex if present, and for tapscript its extension. null where Core
  // fails: an undefined hash type, SIGHASH_SINGLE without a matching
  // output, or no spent outputs in the cache.
  public func taproot(c : Cache, nIn : Nat, hashType : Nat8, annexHash : ?Blob, ext : ?Tapscript) : ?Blob {
    let tx = c.tx;
    if (c.spent.size() != tx.inputs.size()) return null;
    if (not (hashType <= 0x03 or (hashType >= 0x81 and hashType <= 0x83))) return null;
    let outputType : Nat8 = if (hashType == DEFAULT) 1 else hashType & 3;
    let anyoneCanPay = hashType & 0x80 != 0;
    if (outputType == 3 and nIn >= tx.outputs.size()) return null;
    let d = Sha256.new();
    d.writeBlob(TAPSIGHASH_TAG);
    // Epoch, hash type.
    d.writeBlob([0x00 : Nat8, hashType].toBlob());
    d.writeBlob(c.version);
    d.writeBlob(c.locktime);
    if (not anyoneCanPay) {
      d.writeBlob(shaPrevouts(c));
      d.writeBlob(shaAmounts(c));
      d.writeBlob(shaScripts(c));
      d.writeBlob(shaSequences(c));
    };
    if (outputType == 1) d.writeBlob(shaOutputs(c));
    // Spend type: ext_flag * 2 + annex present.
    let extFlag : Nat8 = switch ext { case null 0; case _ 1 };
    let spendType : Nat8 = extFlag * 2 + (switch annexHash { case null 0; case _ 1 });
    d.writeBlob([spendType].toBlob());
    if (anyoneCanPay) {
      d.writeBlob(c.outpoints[nIn]);
      d.writeBlob(serializeOutput(c.spent[nIn]));
      d.writeBlob(c.sequences[nIn]);
    } else {
      d.writeBlob(le32(nIn.toNat32()));
    };
    switch annexHash { case (?h) d.writeBlob(h); case null {} };
    if (outputType == 3) {
      d.writeBlob(singleOutputSha(c, nIn));
    };
    switch ext {
      case (?{ leafHash; codesepPos }) {
        d.writeBlob(leafHash);
        d.writeBlob("\00"); // key_version
        d.writeBlob(le32(codesepPos));
      };
      case null {};
    };
    ?d.sum();
  };

};
