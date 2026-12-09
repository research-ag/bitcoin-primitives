// Bitcoin's script interpreter, a port of Bitcoin Core 31.3's
// script/interpreter.cpp (`EvalScript`, `VerifyScript`,
// `VerifyWitnessProgram`), with one change: it doesn't verify signatures.
// It collects them as `Check`s and goes on as if each passed.
//
// The rule that makes this sound: in a standard transaction, any non-empty
// signature that fails makes the input invalid (NULLFAIL; in tapscript and
// for taproot key paths, consensus). So:
//   - an empty signature is a failed check, as in Core, and nothing is
//     collected for it;
//   - every other signature is assumed to pass, and its check is
//     collected: the public key, the signature hash, the signature.
// The input is valid iff the interpreter returns #ok and every check it
// collected passes. Without NULLFAIL, a script can be valid only because
// a non-empty signature fails (`<sig> <key> CHECKSIG NOT`); the
// interpreter then says invalid where Core says valid. Outside tapscript
// that is consensus-valid but not standard. The same holds, without
// NULLFAIL, for a CHECKMULTISIG whose signatures are non-empty and then
// empty (2-of-2, the first matching, the second empty, then NOT): its unit
// is collected and can't pass, where Core's CHECKMULTISIG returns false.
//
// Two checks have a shape of their own (see `Check`):
//   - legacy OP_CHECKMULTISIG goes as one unit: which key a signature
//     matches depends on earlier results, so the verifier matches them;
//   - a taproot script path's commitment (a point multiplication) is
//     collected as #taptweak instead of computed.
//
// Flags are Core's script verification flags, with Core's bit positions.
// The error texts are Core's names (`ScriptErrorString` in the test
// vectors' spelling, plus Core's names for the taproot errors).

import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Int "mo:core/Int";
import List "mo:core/List";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Nat32 "mo:core/Nat32";
import Result "mo:core/Result";
import VarArray "mo:core/VarArray";

import Sha256 "mo:sha2/Sha256";

import Ripemd160 "mo:bitcoin/Ripemd160";

import Check "Check";
import Secp256k1 "Secp256k1";
import Sha1 "internal/Sha1";
import Sighash "Sighash";
import Tx "Tx";

module {

  // ---------------------------------------------------------------------
  // Flags (Core's `script_verify_flag_name`, same bits).
  // ---------------------------------------------------------------------

  public type Flags = Nat32;

  public let P2SH : Flags = 0x1; // 1 << 0
  public let STRICTENC : Flags = 0x2; // 1 << 1
  public let DERSIG : Flags = 0x4; // 1 << 2
  public let LOW_S : Flags = 0x8; // 1 << 3
  public let NULLDUMMY : Flags = 0x10; // 1 << 4
  public let SIGPUSHONLY : Flags = 0x20; // 1 << 5
  public let MINIMALDATA : Flags = 0x40; // 1 << 6
  public let DISCOURAGE_UPGRADABLE_NOPS : Flags = 0x80; // 1 << 7
  public let CLEANSTACK : Flags = 0x100; // 1 << 8
  public let CHECKLOCKTIMEVERIFY : Flags = 0x200; // 1 << 9
  public let CHECKSEQUENCEVERIFY : Flags = 0x400; // 1 << 10
  public let WITNESS : Flags = 0x800; // 1 << 11
  public let DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM : Flags = 0x1000; // 1 << 12
  public let MINIMALIF : Flags = 0x2000; // 1 << 13
  public let NULLFAIL : Flags = 0x4000; // 1 << 14
  public let WITNESS_PUBKEYTYPE : Flags = 0x8000; // 1 << 15
  public let CONST_SCRIPTCODE : Flags = 0x10000; // 1 << 16
  public let TAPROOT : Flags = 0x20000; // 1 << 17
  public let DISCOURAGE_UPGRADABLE_TAPROOT_VERSION : Flags = 0x40000; // 1 << 18
  public let DISCOURAGE_OP_SUCCESS : Flags = 0x80000; // 1 << 19
  public let DISCOURAGE_UPGRADABLE_PUBKEYTYPE : Flags = 0x100000; // 1 << 20

  // Core's MANDATORY_SCRIPT_VERIFY_FLAGS: consensus since taproot.
  public let MANDATORY : Flags = 0x20e15; // P2SH DERSIG NULLDUMMY CHECKLOCKTIMEVERIFY CHECKSEQUENCEVERIFY WITNESS TAPROOT

  // Core's STANDARD_SCRIPT_VERIFY_FLAGS (policy/policy.h).
  public let STANDARD : Flags = 0x1fffdf; // every flag above but SIGPUSHONLY

  // Flag names as Core's `ScriptFlagNamesToEnum` spells them.
  public let FLAG_NAMES : [(Text, Flags)] = [
    ("P2SH", P2SH),
    ("STRICTENC", STRICTENC),
    ("DERSIG", DERSIG),
    ("LOW_S", LOW_S),
    ("NULLDUMMY", NULLDUMMY),
    ("SIGPUSHONLY", SIGPUSHONLY),
    ("MINIMALDATA", MINIMALDATA),
    ("DISCOURAGE_UPGRADABLE_NOPS", DISCOURAGE_UPGRADABLE_NOPS),
    ("CLEANSTACK", CLEANSTACK),
    ("CHECKLOCKTIMEVERIFY", CHECKLOCKTIMEVERIFY),
    ("CHECKSEQUENCEVERIFY", CHECKSEQUENCEVERIFY),
    ("WITNESS", WITNESS),
    ("DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM),
    ("MINIMALIF", MINIMALIF),
    ("NULLFAIL", NULLFAIL),
    ("WITNESS_PUBKEYTYPE", WITNESS_PUBKEYTYPE),
    ("CONST_SCRIPTCODE", CONST_SCRIPTCODE),
    ("TAPROOT", TAPROOT),
    ("DISCOURAGE_UPGRADABLE_TAPROOT_VERSION", DISCOURAGE_UPGRADABLE_TAPROOT_VERSION),
    ("DISCOURAGE_OP_SUCCESS", DISCOURAGE_OP_SUCCESS),
    ("DISCOURAGE_UPGRADABLE_PUBKEYTYPE", DISCOURAGE_UPGRADABLE_PUBKEYTYPE),
  ];

  // ---------------------------------------------------------------------
  // Limits (script/script.h).
  // ---------------------------------------------------------------------

  public let MAX_SCRIPT_ELEMENT_SIZE : Nat = 520;
  public let MAX_OPS_PER_SCRIPT : Nat = 201;
  public let MAX_PUBKEYS_PER_MULTISIG : Nat = 20;
  public let MAX_STACK_SIZE : Nat = 1000;
  public let MAX_SCRIPT_SIZE : Nat = 10_000;
  let LOCKTIME_THRESHOLD : Nat = 500_000_000;
  let VALIDATION_WEIGHT_PER_SIGOP_PASSED : Int = 50;
  let VALIDATION_WEIGHT_OFFSET : Int = 50;
  let ANNEX_TAG : Nat8 = 0x50;
  let TAPROOT_LEAF_MASK : Nat8 = 0xfe;
  let TAPROOT_LEAF_TAPSCRIPT : Nat8 = 0xc0;
  let TAPROOT_CONTROL_BASE_SIZE : Nat = 33;
  let TAPROOT_CONTROL_NODE_SIZE : Nat = 32;
  let TAPROOT_CONTROL_MAX_SIZE : Nat = 4129; // 33 + 32 * 128

  // Tag hashes, twice: the tagged hashes' prefixes.
  let TAPLEAF_TAG : Blob = "\ae\ea\8f\dc\42\08\98\31\05\73\4b\58\08\1d\1e\26\38\d3\5f\1c\b5\40\08\d4\d3\57\ca\03\be\78\e9\ee\ae\ea\8f\dc\42\08\98\31\05\73\4b\58\08\1d\1e\26\38\d3\5f\1c\b5\40\08\d4\d3\57\ca\03\be\78\e9\ee";
  let TAPBRANCH_TAG : Blob = "\19\41\a1\f2\e5\6e\b9\5f\a2\a9\f1\94\be\5c\01\f7\21\6f\33\ed\82\b0\91\46\34\90\d0\5b\f5\16\a0\15\19\41\a1\f2\e5\6e\b9\5f\a2\a9\f1\94\be\5c\01\f7\21\6f\33\ed\82\b0\91\46\34\90\d0\5b\f5\16\a0\15";
  let TAPTWEAK_TAG : Blob = "\e8\0f\e1\63\9c\9c\a0\50\e3\af\1b\39\c1\43\c6\3e\42\9c\bc\eb\15\d9\40\fb\b5\c5\a1\f4\af\57\c5\e9\e8\0f\e1\63\9c\9c\a0\50\e3\af\1b\39\c1\43\c6\3e\42\9c\bc\eb\15\d9\40\fb\b5\c5\a1\f4\af\57\c5\e9";

  // ---------------------------------------------------------------------
  // Opcodes.
  // ---------------------------------------------------------------------

  let OP_0 : Nat8 = 0x00;
  let OP_PUSHDATA1 : Nat8 = 0x4c;
  let OP_PUSHDATA2 : Nat8 = 0x4d;
  let OP_PUSHDATA4 : Nat8 = 0x4e;
  let OP_1NEGATE : Nat8 = 0x4f;
  let OP_1 : Nat8 = 0x51;
  let OP_16 : Nat8 = 0x60;
  let OP_NOP : Nat8 = 0x61;
  let OP_IF : Nat8 = 0x63;
  let OP_NOTIF : Nat8 = 0x64;
  let OP_ELSE : Nat8 = 0x67;
  let OP_ENDIF : Nat8 = 0x68;
  let OP_VERIFY : Nat8 = 0x69;
  let OP_RETURN : Nat8 = 0x6a;
  let OP_TOALTSTACK : Nat8 = 0x6b;
  let OP_FROMALTSTACK : Nat8 = 0x6c;
  let OP_2DROP : Nat8 = 0x6d;
  let OP_2DUP : Nat8 = 0x6e;
  let OP_3DUP : Nat8 = 0x6f;
  let OP_2OVER : Nat8 = 0x70;
  let OP_2ROT : Nat8 = 0x71;
  let OP_2SWAP : Nat8 = 0x72;
  let OP_IFDUP : Nat8 = 0x73;
  let OP_DEPTH : Nat8 = 0x74;
  let OP_DROP : Nat8 = 0x75;
  let OP_DUP : Nat8 = 0x76;
  let OP_NIP : Nat8 = 0x77;
  let OP_OVER : Nat8 = 0x78;
  let OP_PICK : Nat8 = 0x79;
  let OP_ROLL : Nat8 = 0x7a;
  let OP_ROT : Nat8 = 0x7b;
  let OP_SWAP : Nat8 = 0x7c;
  let OP_TUCK : Nat8 = 0x7d;
  let OP_SIZE : Nat8 = 0x82;
  let OP_EQUAL : Nat8 = 0x87;
  let OP_EQUALVERIFY : Nat8 = 0x88;
  let OP_1ADD : Nat8 = 0x8b;
  let OP_1SUB : Nat8 = 0x8c;
  let OP_NEGATE : Nat8 = 0x8f;
  let OP_ABS : Nat8 = 0x90;
  let OP_NOT : Nat8 = 0x91;
  let OP_0NOTEQUAL : Nat8 = 0x92;
  let OP_ADD : Nat8 = 0x93;
  let OP_SUB : Nat8 = 0x94;
  let OP_BOOLAND : Nat8 = 0x9a;
  let OP_BOOLOR : Nat8 = 0x9b;
  let OP_NUMEQUAL : Nat8 = 0x9c;
  let OP_NUMEQUALVERIFY : Nat8 = 0x9d;
  let OP_NUMNOTEQUAL : Nat8 = 0x9e;
  let OP_LESSTHAN : Nat8 = 0x9f;
  let OP_GREATERTHAN : Nat8 = 0xa0;
  let OP_LESSTHANOREQUAL : Nat8 = 0xa1;
  let OP_GREATERTHANOREQUAL : Nat8 = 0xa2;
  let OP_MIN : Nat8 = 0xa3;
  let OP_MAX : Nat8 = 0xa4;
  let OP_WITHIN : Nat8 = 0xa5;
  let OP_RIPEMD160 : Nat8 = 0xa6;
  let OP_SHA1 : Nat8 = 0xa7;
  let OP_SHA256 : Nat8 = 0xa8;
  let OP_HASH160 : Nat8 = 0xa9;
  let OP_HASH256 : Nat8 = 0xaa;
  let OP_CODESEPARATOR : Nat8 = 0xab;
  let OP_CHECKSIG : Nat8 = 0xac;
  let OP_CHECKSIGVERIFY : Nat8 = 0xad;
  let OP_CHECKMULTISIG : Nat8 = 0xae;
  let OP_CHECKMULTISIGVERIFY : Nat8 = 0xaf;
  let OP_NOP1 : Nat8 = 0xb0;
  let OP_CHECKLOCKTIMEVERIFY : Nat8 = 0xb1;
  let OP_CHECKSEQUENCEVERIFY : Nat8 = 0xb2;
  let OP_NOP10 : Nat8 = 0xb9;
  let OP_CHECKSIGADD : Nat8 = 0xba;

  // Disabled since 2010 (CVE-2010-5137): an error even unexecuted.
  func isDisabled(op : Nat8) : Bool {
    switch op {
      case (0x7e or 0x7f or 0x80 or 0x81 or 0x83 or 0x84 or 0x85 or 0x86 or 0x8d or 0x8e or 0x95 or 0x96 or 0x97 or 0x98 or 0x99) true;
      case _ false;
    };
  };

  // BIP342's OP_SUCCESSx (Core's `IsOpSuccess`).
  public func isOpSuccess(op : Nat8) : Bool {
    op == 80 or op == 98 or (op >= 126 and op <= 129) or (op >= 131 and op <= 134) or (op >= 137 and op <= 138) or (op >= 141 and op <= 142) or (op >= 149 and op <= 153) or (op >= 187 and op <= 254);
  };

  // ---------------------------------------------------------------------
  // Script numbers (Core's CScriptNum) and booleans.
  // ---------------------------------------------------------------------

  // A number from a stack element: at most `maxSize` bytes, minimally
  // encoded if `minimal`. null where Core throws scriptnum_error.
  public func decodeNum(b : Blob, minimal : Bool, maxSize : Nat) : ?Int {
    let size = b.size();
    if (size > maxSize) return null;
    if (size == 0) return ?0;
    let last = b[size - 1 : Nat];
    if (minimal and last & 0x7f == 0) {
      if (size <= 1 or b[size - 2 : Nat] & 0x80 == 0) return null;
    };
    var v : Int = 0;
    var i = size;
    while (i > 0) {
      i -= 1;
      let byte = if (i + 1 == size) last & 0x7f else b[i];
      v := v * 256 + byte.toNat();
    };
    ?(if (last & 0x80 != 0) -v else v);
  };

  // Core's `CScriptNum::serialize`: minimal little-endian sign-magnitude.
  public func encodeNum(n : Int) : Blob {
    if (n == 0) return "";
    let neg = n < 0;
    var abs : Nat = Int.abs(n);
    let bytes = List.empty<Nat8>();
    while (abs > 0) {
      bytes.add((abs % 256).toNat8());
      abs /= 256;
    };
    let lastIndex = bytes.size() - 1 : Nat;
    let last = bytes.at(lastIndex);
    if (last & 0x80 != 0) {
      bytes.add(if neg (0x80 : Nat8) else (0x00 : Nat8));
    } else if (neg) {
      bytes.put(lastIndex, last | 0x80);
    };
    bytes.toArray().toBlob();
  };

  public func castToBool(b : Blob) : Bool {
    let size = b.size();
    var i = 0;
    while (i < size) {
      if (b[i] != 0) {
        // Negative zero.
        return not (i + 1 == size and b[i] == 0x80);
      };
      i += 1;
    };
    false;
  };

  let TRUE : Blob = "\01";
  let FALSE : Blob = "";

  // ---------------------------------------------------------------------
  // Script parsing helpers.
  // ---------------------------------------------------------------------

  // The push encoding of `data` (Core's `CScript() << data`).
  public func pushEncoding(data : Blob) : Blob {
    let n = data.size();
    let prefix : [Nat8] = if (n < 0x4c) [n.toNat8()] else if (n <= 0xff) [0x4c, n.toNat8()] else if (n <= 0xffff) [0x4d, (n % 256).toNat8(), (n / 256).toNat8()] else [0x4e, (n % 256).toNat8(), (n / 0x100 % 256).toNat8(), (n / 0x1_0000 % 256).toNat8(), (n / 0x100_0000).toNat8()];
    let p = prefix.size();
    let out = VarArray.repeat<Nat8>(0, p + n);
    var i = 0;
    while (i < p) { out[i] := prefix[i]; i += 1 };
    var j = 0;
    while (j < n) { out[p + j] := data[j]; j += 1 };
    out.toBlob();
  };

  func slice(b : Blob, start : Nat, len : Nat) : Blob {
    let out = VarArray.repeat<Nat8>(0, len);
    var i = 0;
    while (i < len) { out[i] := b[start + i]; i += 1 };
    out.toBlob();
  };

  // Core's `CScript::IsPushOnly`.
  public func isPushOnly(script : Blob) : Bool {
    var pc = 0;
    loop {
      switch (Sighash.nextOp(script, pc)) {
        case (#end) return true;
        case (#fail _) return false;
        case (#ok(op, next)) {
          if (op > OP_16) return false;
          pc := next;
        };
      };
    };
  };

  // Core's `CScript::IsWitnessProgram`: (version, program).
  public func witnessProgram(script : Blob) : ?(Nat8, Blob) {
    let size = script.size();
    if (size < 4 or size > 42) return null;
    let v = script[0];
    if (v != OP_0 and (v < OP_1 or v > OP_16)) return null;
    if (script[1].toNat() + 2 != size) return null;
    let version : Nat8 = if (v == OP_0) 0 else v - 0x50;
    ?(version, slice(script, 2, size - 2 : Nat));
  };

  func isP2sh(s : Blob) : Bool = s.size() == 23 and s[0] == 0xa9 and s[1] == 0x14 and s[22] == 0x87;

  // Core's `CheckMinimalPush`.
  func isMinimalPush(data : Blob, op : Nat8) : Bool {
    let n = data.size();
    if (n == 0) return op == OP_0;
    if (n == 1 and data[0] >= 1 and data[0] <= 16) return false;
    if (n == 1 and data[0] == 0x81) return false;
    if (n <= 75) return op.toNat() == n;
    if (n <= 255) return op == OP_PUSHDATA1;
    if (n <= 65535) return op == OP_PUSHDATA2;
    true;
  };

  // Core's `FindAndDelete(script, CScript() << sig)`: the script without
  // every occurrence of the pattern at an opcode boundary, and how many.
  public func findAndDelete(script : Blob, pattern : Blob) : (Blob, Nat) {
    let size = script.size();
    let m = pattern.size();
    if (m == 0) return (script, 0);
    var found = 0;
    let out = List.empty<Nat8>();
    var pc = 0;
    var pc2 = 0;
    func matchesAt(p : Nat) : Bool {
      if (size - p : Nat < m) return false;
      var k = 0;
      while (k < m) {
        if (script[p + k] != pattern[k]) return false;
        k += 1;
      };
      true;
    };
    label scan loop {
      var i = pc2;
      while (i < pc) { out.add(script[i]); i += 1 };
      while (matchesAt(pc)) {
        pc += m;
        found += 1;
      };
      pc2 := pc;
      switch (Sighash.nextOp(script, pc)) {
        case (#ok(_, next)) pc := next;
        case _ break scan;
      };
    };
    if (found == 0) return (script, 0);
    var i = pc2;
    while (i < size) { out.add(script[i]); i += 1 };
    (out.toArray().toBlob(), found);
  };

  // ---------------------------------------------------------------------
  // Signature encodings (Core's CheckSignatureEncoding,
  // CheckPubKeyEncoding).
  // ---------------------------------------------------------------------

  // BIP66 strict DER with the hash-type byte (`IsValidSignatureEncoding`).
  public func isValidSignatureEncoding(sig : Blob) : Bool {
    let size = sig.size();
    if (size < 9 or size > 73) return false;
    if (sig[0] != 0x30) return false;
    if (sig[1].toNat() + 3 != size) return false;
    let lenR = sig[3].toNat();
    if (5 + lenR >= size) return false;
    let lenS = sig[5 + lenR].toNat();
    if (lenR + lenS + 7 != size) return false;
    if (sig[2] != 0x02) return false;
    if (lenR == 0) return false;
    if (sig[4] & 0x80 != 0) return false;
    if (lenR > 1 and sig[4] == 0x00 and sig[5] & 0x80 == 0) return false;
    if (sig[lenR + 4] != 0x02) return false;
    if (lenS == 0) return false;
    if (sig[lenR + 6] & 0x80 != 0) return false;
    if (lenS > 1 and sig[lenR + 6] == 0x00 and sig[lenR + 7] & 0x80 == 0) return false;
    true;
  };

  func withoutLast(b : Blob) : Blob = slice(b, 0, b.size() - 1 : Nat);

  func checkSignatureEncoding(sig : Blob, flags : Flags) : ?Text {
    if (sig.size() == 0) return null;
    if (flags & (DERSIG | LOW_S | STRICTENC) != 0 and not isValidSignatureEncoding(sig)) return ?"SIG_DER";
    if (flags & LOW_S != 0) {
      if (not isValidSignatureEncoding(sig)) return ?"SIG_DER";
      if (not Secp256k1.isLowS(withoutLast(sig))) return ?"SIG_HIGH_S";
    };
    if (flags & STRICTENC != 0) {
      let t = sig[sig.size() - 1 : Nat] & 0x7f;
      if (t < 1 or t > 3) return ?"SIG_HASHTYPE";
    };
    null;
  };

  func isCompressedOrUncompressed(key : Blob) : Bool {
    let n = key.size();
    if (n < 33) return false;
    if (key[0] == 0x04) return n == 65;
    if (key[0] == 0x02 or key[0] == 0x03) return n == 33;
    false;
  };

  func isCompressed(key : Blob) : Bool {
    key.size() == 33 and (key[0] == 0x02 or key[0] == 0x03);
  };

  func checkPubKeyEncoding(key : Blob, flags : Flags, sv : SigVersion) : ?Text {
    if (flags & STRICTENC != 0 and not isCompressedOrUncompressed(key)) return ?"PUBKEYTYPE";
    if (flags & WITNESS_PUBKEYTYPE != 0 and sv == #v0 and not isCompressed(key)) return ?"WITNESS_PUBKEYTYPE";
    null;
  };

  // ---------------------------------------------------------------------
  // Execution state.
  // ---------------------------------------------------------------------

  public type SigVersion = { #base; #v0; #taproot; #tapscript };

  // A transaction prepared for verification: its signature-hash cache.
  public type Context = {
    tx : Tx.Tx;
    spent : [Tx.Output];
    cache : Sighash.Cache;
  };

  // `spent` holds the output each input spends, in input order.
  public func context(tx : Tx.Tx, spent : [Tx.Output]) : Context {
    { tx; spent; cache = Sighash.cache(tx, spent) };
  };

  // What one input's run needs besides the stack.
  type Input = {
    ctx : Context;
    nIn : Nat;
    amount : Nat64;
    out : List.List<Check.Check>;
    // Core's SigHashCache, by result: (hash type, scriptCode, hash).
    hashes : List.List<(Nat32, Blob, Blob)>;
    // ScriptExecutionData.
    var codesepPos : Nat32;
    var tapleafHash : Blob;
    var annexHash : ?Blob;
    var weightLeft : Int;
  };

  type Stack = { var items : [var Blob]; var size : Nat };

  func newStack(init : [Blob]) : Stack {
    let cap = if (init.size() < 16) 16 else init.size() * 2;
    let items = VarArray.repeat<Blob>("", cap);
    var i = 0;
    for (b in init.values()) { items[i] := b; i += 1 };
    { var items; var size = init.size() };
  };

  func push(s : Stack, b : Blob) {
    if (s.size == s.items.size()) {
      let bigger = VarArray.repeat<Blob>("", s.size * 2);
      var i = 0;
      while (i < s.size) { bigger[i] := s.items[i]; i += 1 };
      s.items := bigger;
    };
    s.items[s.size] := b;
    s.size += 1;
  };

  // The i-th element from the top, i ≥ 1. The caller checks the size.
  func top(s : Stack, i : Nat) : Blob = s.items[s.size - i : Nat];

  func setTop(s : Stack, i : Nat, b : Blob) { s.items[s.size - i : Nat] := b };

  func pop(s : Stack) : Blob {
    s.size -= 1;
    let b = s.items[s.size];
    s.items[s.size] := "";
    b;
  };

  // Remove the i-th element from the top.
  func erase(s : Stack, i : Nat) {
    var j = s.size - i : Nat;
    while (j + 1 < s.size) { s.items[j] := s.items[j + 1]; j += 1 };
    ignore pop(s);
  };

  func toArray(s : Stack) : [Blob] = VarArray.tabulate<Blob>(s.size, func i = s.items[i]).toArray();

  // ---------------------------------------------------------------------
  // Hashes.
  // ---------------------------------------------------------------------

  func sha256(b : Blob) : Blob = Sha256.fromBlob(b);
  func ripemd160(b : Blob) : Blob = Ripemd160.hash(b.toArray()).toBlob();
  public func hash160(b : Blob) : Blob = ripemd160(sha256(b));
  func hash256(b : Blob) : Blob = sha256(sha256(b));

  func tagged(prefix : Blob, parts : [Blob]) : Blob {
    let d = Sha256.new();
    d.writeBlob(prefix);
    for (p in parts.values()) d.writeBlob(p);
    d.sum();
  };

  // BIP341's leaf hash: TapLeaf(version, CompactSize length, script).
  public func tapleafHash(version : Nat8, script : Blob) : Blob {
    tagged(TAPLEAF_TAG, [[version].toBlob(), Sighash.withLength(script)]);
  };

  // BIP341's tweak: TapTweak(internal key ‖ merkle root), the root
  // omitted for a key-only output.
  public func tapTweak(internal : Blob, merkleRoot : ?Blob) : Blob {
    switch merkleRoot {
      case (?root) tagged(TAPTWEAK_TAG, [internal, root]);
      case null tagged(TAPTWEAK_TAG, [internal]);
    };
  };

  // A script path's commitment as a check: the merkle root from the leaf
  // hash and the control block's path, the tweak, and the output key
  // (`program`) with the control block's parity. The control block's
  // size is the caller's to check (33 + 32k bytes).
  public func taprootCommitment(control : Blob, program : Blob, leafHash : Blob) : Check.Check {
    var k = leafHash;
    var node = TAPROOT_CONTROL_BASE_SIZE;
    while (node < control.size()) {
      let e = slice(control, node, 32);
      k := if (lessThan(k, e)) tagged(TAPBRANCH_TAG, [k, e]) else tagged(TAPBRANCH_TAG, [e, k]);
      node += TAPROOT_CONTROL_NODE_SIZE;
    };
    let internal = slice(control, 1, 32);
    #taptweak { internal; tweak = tapTweak(internal, ?k); output = program; odd = control[0] & 1 == 1 };
  };

  func lessThan(a : Blob, b : Blob) : Bool {
    var i = 0;
    while (i < 32) {
      if (a[i] < b[i]) return true;
      if (a[i] > b[i]) return false;
      i += 1;
    };
    false;
  };

  // ---------------------------------------------------------------------
  // Signature checks.
  // ---------------------------------------------------------------------

  // A legacy or BIP143 signature hash, through the input's cache.
  func ecdsaSighash(inp : Input, scriptCode : Blob, hashType : Nat32, sv : SigVersion) : Blob {
    for ((t, s, h) in inp.hashes.values()) {
      if (t == hashType and s == scriptCode) return h;
    };
    let h = if (sv == #base) Sighash.legacy(inp.ctx.cache, scriptCode, inp.nIn, hashType) else Sighash.segwitV0(inp.ctx.cache, scriptCode, inp.nIn, hashType, inp.amount);
    inp.hashes.add((hashType, scriptCode, h));
    h;
  };

  // A non-empty ECDSA signature's check.
  func ecdsaCheck(inp : Input, sig : Blob, key : Blob, scriptCode : Blob, sv : SigVersion) : Check.Check {
    let hashType = sig[sig.size() - 1 : Nat].toNat32();
    #ecdsa {
      key;
      sighash = ecdsaSighash(inp, scriptCode, hashType, sv);
      sig = withoutLast(sig);
    };
  };

  // Core's `CheckSchnorrSignature`, collecting: null on success (the check
  // collected), or the error.
  func schnorrCheck(inp : Input, sig : Blob, key : Blob, sv : SigVersion) : ?Text {
    let size = sig.size();
    if (size != 64 and size != 65) return ?"SCHNORR_SIG_SIZE";
    var hashType : Nat8 = Sighash.DEFAULT;
    if (size == 65) {
      hashType := sig[64];
      if (hashType == Sighash.DEFAULT) return ?"SCHNORR_SIG_HASHTYPE";
    };
    let ext : ?Sighash.Tapscript = if (sv == #tapscript) ?{
      leafHash = inp.tapleafHash;
      codesepPos = inp.codesepPos;
    } else null;
    let ?sighash = Sighash.taproot(inp.ctx.cache, inp.nIn, hashType, inp.annexHash, ext) else return ?"SCHNORR_SIG_HASHTYPE";
    inp.out.add(#schnorr { key; sighash; sig = if (size == 65) slice(sig, 0, 64) else sig });
    null;
  };

  // EvalChecksig: (error) or the result the script sees.
  func evalChecksig(inp : Input, sig : Blob, key : Blob, script : Blob, codeStart : Nat, flags : Flags, sv : SigVersion) : Result.Result<Bool, Text> {
    switch sv {
      case (#base or #v0) {
        var scriptCode = slice(script, codeStart, script.size() - codeStart : Nat);
        if (sv == #base) {
          let (code, found) = findAndDelete(scriptCode, pushEncoding(sig));
          if (found > 0 and flags & CONST_SCRIPTCODE != 0) return #err "SIG_FINDANDDELETE";
          scriptCode := code;
        };
        switch (checkSignatureEncoding(sig, flags)) { case (?e) return #err e; case null {} };
        switch (checkPubKeyEncoding(key, flags, sv)) { case (?e) return #err e; case null {} };
        if (sig.size() == 0) {
          return #ok false;
        };
        inp.out.add(ecdsaCheck(inp, sig, key, scriptCode, sv));
        #ok true;
      };
      case (#tapscript) {
        let success = sig.size() > 0;
        if (success) {
          inp.weightLeft -= VALIDATION_WEIGHT_PER_SIGOP_PASSED;
          if (inp.weightLeft < 0) return #err "TAPSCRIPT_VALIDATION_WEIGHT";
        };
        if (key.size() == 0) return #err "TAPSCRIPT_EMPTY_PUBKEY";
        if (key.size() == 32) {
          if (success) {
            switch (schnorrCheck(inp, sig, key, sv)) { case (?e) return #err e; case null {} };
          };
        } else {
          if (flags & DISCOURAGE_UPGRADABLE_PUBKEYTYPE != 0) return #err "DISCOURAGE_UPGRADABLE_PUBKEYTYPE";
        };
        #ok success;
      };
      case (#taproot) #err "UNKNOWN_ERROR";
    };
  };

  // ---------------------------------------------------------------------
  // EvalScript.
  // ---------------------------------------------------------------------

  // Core's ConditionStack.
  type Cond = { var size : Nat; var firstFalse : ?Nat };

  func num(b : Blob, minimal : Bool) : ?Int = decodeNum(b, minimal, 4);

  // Core's `EvalScript`. null on success, or the error.
  func evalScript(stack : Stack, script : Blob, flags : Flags, sv : SigVersion, inp : Input) : ?Text {
    let size = script.size();
    if ((sv == #base or sv == #v0) and size > MAX_SCRIPT_SIZE) return ?"SCRIPT_SIZE";
    let legacyLimits = sv == #base or sv == #v0;
    let minimal = flags & MINIMALDATA != 0;
    let alt = newStack([]);
    let cond : Cond = { var size = 0; var firstFalse = null };
    var pc = 0;
    var codeStart = 0;
    var opCount = 0;
    var opcodePos : Nat32 = 0;
    inp.codesepPos := 0xffff_ffff;

    func need(n : Nat) : Bool = stack.size >= n;

    while (pc < size) {
      let exec = cond.firstFalse == null;
      // Read the instruction (GetOp).
      let op = script[pc];
      var next = pc + 1;
      var pushStart = next;
      var pushLen = 0;
      if (op <= OP_PUSHDATA4) {
        if (op < OP_PUSHDATA1) {
          pushLen := op.toNat();
        } else if (op == OP_PUSHDATA1) {
          if (size - next : Nat < 1) return ?"BAD_OPCODE";
          pushLen := script[next].toNat();
          next += 1;
        } else if (op == OP_PUSHDATA2) {
          if (size - next : Nat < 2) return ?"BAD_OPCODE";
          pushLen := script[next].toNat() + script[next + 1].toNat() * 256;
          next += 2;
        } else {
          if (size - next : Nat < 4) return ?"BAD_OPCODE";
          pushLen := script[next].toNat() + script[next + 1].toNat() * 0x100 + script[next + 2].toNat() * 0x1_0000 + script[next + 3].toNat() * 0x100_0000;
          next += 4;
        };
        if (size - next : Nat < pushLen) return ?"BAD_OPCODE";
        pushStart := next;
        next += pushLen;
      };
      pc := next;
      if (pushLen > MAX_SCRIPT_ELEMENT_SIZE) return ?"PUSH_SIZE";
      if (legacyLimits and op > OP_16) {
        opCount += 1;
        if (opCount > MAX_OPS_PER_SCRIPT) return ?"OP_COUNT";
      };
      if (isDisabled(op)) return ?"DISABLED_OPCODE";
      if (op == OP_CODESEPARATOR and sv == #base and flags & CONST_SCRIPTCODE != 0) return ?"OP_CODESEPARATOR";

      if (exec and op <= OP_PUSHDATA4) {
        let data = if (pushLen == 0) "" : Blob else slice(script, pushStart, pushLen);
        if (minimal and not isMinimalPush(data, op)) return ?"MINIMALDATA";
        push(stack, data);
      } else if (exec or (op >= OP_IF and op <= OP_ENDIF)) {
        if (op == OP_1NEGATE or (op >= OP_1 and op <= OP_16)) {
          push(stack, encodeNum(op.toNat() - 0x50 : Int));
        } else if (op == OP_NOP) {
          // nothing
        } else if (op == OP_CHECKLOCKTIMEVERIFY) {
          if (flags & CHECKLOCKTIMEVERIFY != 0) {
            if (not need(1)) return ?"INVALID_STACK_OPERATION";
            let ?n = decodeNum(top(stack, 1), minimal, 5) else return ?"SCRIPTNUM";
            if (n < 0) return ?"NEGATIVE_LOCKTIME";
            if (not checkLockTime(inp, Int.abs(n))) return ?"UNSATISFIED_LOCKTIME";
          };
        } else if (op == OP_CHECKSEQUENCEVERIFY) {
          if (flags & CHECKSEQUENCEVERIFY != 0) {
            if (not need(1)) return ?"INVALID_STACK_OPERATION";
            let ?n = decodeNum(top(stack, 1), minimal, 5) else return ?"SCRIPTNUM";
            if (n < 0) return ?"NEGATIVE_LOCKTIME";
            let seq = Int.abs(n);
            if ((seq / 0x8000_0000) % 2 == 0) {
              if (not checkSequence(inp, seq)) return ?"UNSATISFIED_LOCKTIME";
            };
          };
        } else if (op == OP_NOP1 or (op >= 0xb3 and op <= OP_NOP10)) {
          if (flags & DISCOURAGE_UPGRADABLE_NOPS != 0) return ?"DISCOURAGE_UPGRADABLE_NOPS";
        } else if (op == OP_IF or op == OP_NOTIF) {
          var value = false;
          if (exec) {
            if (not need(1)) return ?"INVALID_STACK_OPERATION";
            let v = top(stack, 1);
            if (sv == #tapscript) {
              if (v.size() > 1 or (v.size() == 1 and v[0] != 1)) return ?"TAPSCRIPT_MINIMALIF";
            };
            if (sv == #v0 and flags & MINIMALIF != 0) {
              if (v.size() > 1) return ?"MINIMALIF";
              if (v.size() == 1 and v[0] != 1) return ?"MINIMALIF";
            };
            value := castToBool(v);
            if (op == OP_NOTIF) value := not value;
            ignore pop(stack);
          };
          // push_back
          if (cond.firstFalse == null and not value) cond.firstFalse := ?cond.size;
          cond.size += 1;
        } else if (op == OP_ELSE) {
          if (cond.size == 0) return ?"UNBALANCED_CONDITIONAL";
          // toggle_top
          switch (cond.firstFalse) {
            case null cond.firstFalse := ?(cond.size - 1 : Nat);
            case (?f) if (f + 1 == cond.size) cond.firstFalse := null;
          };
        } else if (op == OP_ENDIF) {
          if (cond.size == 0) return ?"UNBALANCED_CONDITIONAL";
          cond.size -= 1;
          if (cond.firstFalse == ?cond.size) cond.firstFalse := null;
        } else if (op == OP_VERIFY) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          if (castToBool(top(stack, 1))) ignore pop(stack) else return ?"VERIFY";
        } else if (op == OP_RETURN) {
          return ?"OP_RETURN";
        } else if (op == OP_TOALTSTACK) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          push(alt, pop(stack));
        } else if (op == OP_FROMALTSTACK) {
          if (alt.size < 1) return ?"INVALID_ALTSTACK_OPERATION";
          push(stack, pop(alt));
        } else if (op == OP_2DROP) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          ignore pop(stack);
          ignore pop(stack);
        } else if (op == OP_2DUP) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 2);
          let b = top(stack, 1);
          push(stack, a);
          push(stack, b);
        } else if (op == OP_3DUP) {
          if (not need(3)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 3);
          let b = top(stack, 2);
          let c = top(stack, 1);
          push(stack, a);
          push(stack, b);
          push(stack, c);
        } else if (op == OP_2OVER) {
          if (not need(4)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 4);
          let b = top(stack, 3);
          push(stack, a);
          push(stack, b);
        } else if (op == OP_2ROT) {
          if (not need(6)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 6);
          let b = top(stack, 5);
          erase(stack, 6);
          erase(stack, 5);
          push(stack, a);
          push(stack, b);
        } else if (op == OP_2SWAP) {
          if (not need(4)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 4);
          let b = top(stack, 3);
          setTop(stack, 4, top(stack, 2));
          setTop(stack, 3, top(stack, 1));
          setTop(stack, 2, a);
          setTop(stack, 1, b);
        } else if (op == OP_IFDUP) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          let v = top(stack, 1);
          if (castToBool(v)) push(stack, v);
        } else if (op == OP_DEPTH) {
          push(stack, encodeNum(stack.size));
        } else if (op == OP_DROP) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          ignore pop(stack);
        } else if (op == OP_DUP) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          push(stack, top(stack, 1));
        } else if (op == OP_NIP) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          erase(stack, 2);
        } else if (op == OP_OVER) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          push(stack, top(stack, 2));
        } else if (op == OP_PICK or op == OP_ROLL) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let ?n = num(top(stack, 1), minimal) else return ?"SCRIPTNUM";
          ignore pop(stack);
          if (n < 0 or n >= stack.size) return ?"INVALID_STACK_OPERATION";
          let k = Int.abs(n);
          let v = top(stack, k + 1);
          if (op == OP_ROLL) erase(stack, k + 1);
          push(stack, v);
        } else if (op == OP_ROT) {
          if (not need(3)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 3);
          setTop(stack, 3, top(stack, 2));
          setTop(stack, 2, top(stack, 1));
          setTop(stack, 1, a);
        } else if (op == OP_SWAP) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let a = top(stack, 2);
          setTop(stack, 2, top(stack, 1));
          setTop(stack, 1, a);
        } else if (op == OP_TUCK) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let b = top(stack, 1);
          let a = top(stack, 2);
          setTop(stack, 2, b);
          setTop(stack, 1, a);
          push(stack, b);
        } else if (op == OP_SIZE) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          push(stack, encodeNum(top(stack, 1).size()));
        } else if (op == OP_EQUAL or op == OP_EQUALVERIFY) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let equal = top(stack, 2) == top(stack, 1);
          ignore pop(stack);
          ignore pop(stack);
          push(stack, if equal TRUE else FALSE);
          if (op == OP_EQUALVERIFY) {
            if (equal) ignore pop(stack) else return ?"EQUALVERIFY";
          };
        } else if (op >= OP_1ADD and op <= OP_0NOTEQUAL) {
          // 1ADD 1SUB (2MUL 2DIV disabled) NEGATE ABS NOT 0NOTEQUAL
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          let ?n = num(top(stack, 1), minimal) else return ?"SCRIPTNUM";
          let r : Int = if (op == OP_1ADD) n + 1 else if (op == OP_1SUB) n - 1 else if (op == OP_NEGATE) -n else if (op == OP_ABS) Int.abs(n) else if (op == OP_NOT) (if (n == 0) 1 else 0) else (if (n != 0) 1 else 0);
          ignore pop(stack);
          push(stack, encodeNum(r));
        } else if (op >= OP_ADD and op <= OP_MAX) {
          // ADD SUB (MUL DIV MOD LSHIFT RSHIFT disabled) BOOLAND ... MAX
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let ?a = num(top(stack, 2), minimal) else return ?"SCRIPTNUM";
          let ?b = num(top(stack, 1), minimal) else return ?"SCRIPTNUM";
          let r : Int = if (op == OP_ADD) a + b else if (op == OP_SUB) a - b else if (op == OP_BOOLAND) (if (a != 0 and b != 0) 1 else 0) else if (op == OP_BOOLOR) (if (a != 0 or b != 0) 1 else 0) else if (op == OP_NUMEQUAL or op == OP_NUMEQUALVERIFY) (if (a == b) 1 else 0) else if (op == OP_NUMNOTEQUAL) (if (a != b) 1 else 0) else if (op == OP_LESSTHAN) (if (a < b) 1 else 0) else if (op == OP_GREATERTHAN) (if (a > b) 1 else 0) else if (op == OP_LESSTHANOREQUAL) (if (a <= b) 1 else 0) else if (op == OP_GREATERTHANOREQUAL) (if (a >= b) 1 else 0) else if (op == OP_MIN) (if (a < b) a else b) else (if (a > b) a else b);
          ignore pop(stack);
          ignore pop(stack);
          push(stack, encodeNum(r));
          if (op == OP_NUMEQUALVERIFY) {
            if (castToBool(top(stack, 1))) ignore pop(stack) else return ?"NUMEQUALVERIFY";
          };
        } else if (op == OP_WITHIN) {
          if (not need(3)) return ?"INVALID_STACK_OPERATION";
          let ?x = num(top(stack, 3), minimal) else return ?"SCRIPTNUM";
          let ?lo = num(top(stack, 2), minimal) else return ?"SCRIPTNUM";
          let ?hi = num(top(stack, 1), minimal) else return ?"SCRIPTNUM";
          ignore pop(stack);
          ignore pop(stack);
          ignore pop(stack);
          push(stack, if (lo <= x and x < hi) TRUE else FALSE);
        } else if (op >= OP_RIPEMD160 and op <= OP_HASH256) {
          if (not need(1)) return ?"INVALID_STACK_OPERATION";
          let v = top(stack, 1);
          let h = if (op == OP_RIPEMD160) ripemd160(v) else if (op == OP_SHA1) Sha1.hash(v) else if (op == OP_SHA256) sha256(v) else if (op == OP_HASH160) hash160(v) else hash256(v);
          ignore pop(stack);
          push(stack, h);
        } else if (op == OP_CODESEPARATOR) {
          codeStart := pc;
          inp.codesepPos := opcodePos;
        } else if (op == OP_CHECKSIG or op == OP_CHECKSIGVERIFY) {
          if (not need(2)) return ?"INVALID_STACK_OPERATION";
          let sig = top(stack, 2);
          let key = top(stack, 1);
          let success = switch (evalChecksig(inp, sig, key, script, codeStart, flags, sv)) {
            case (#ok s) s;
            case (#err e) return ?e;
          };
          ignore pop(stack);
          ignore pop(stack);
          push(stack, if success TRUE else FALSE);
          if (op == OP_CHECKSIGVERIFY) {
            if (success) ignore pop(stack) else return ?"CHECKSIGVERIFY";
          };
        } else if (op == OP_CHECKSIGADD) {
          if (sv == #base or sv == #v0) return ?"BAD_OPCODE";
          if (not need(3)) return ?"INVALID_STACK_OPERATION";
          let sig = top(stack, 3);
          let ?n = num(top(stack, 2), minimal) else return ?"SCRIPTNUM";
          let key = top(stack, 1);
          let success = switch (evalChecksig(inp, sig, key, script, codeStart, flags, sv)) {
            case (#ok s) s;
            case (#err e) return ?e;
          };
          ignore pop(stack);
          ignore pop(stack);
          ignore pop(stack);
          push(stack, encodeNum(if success n + 1 else n));
        } else if (op == OP_CHECKMULTISIG or op == OP_CHECKMULTISIGVERIFY) {
          if (sv == #tapscript) return ?"TAPSCRIPT_CHECKMULTISIG";
          switch (checkMultisig(stack, script, codeStart, flags, sv, inp, opCount)) {
            case (#err e) return ?e;
            case (#ok(success, ops)) {
              opCount := ops;
              push(stack, if success TRUE else FALSE);
              if (op == OP_CHECKMULTISIGVERIFY) {
                if (success) ignore pop(stack) else return ?"CHECKMULTISIGVERIFY";
              };
            };
          };
        } else {
          return ?"BAD_OPCODE";
        };
      };
      if (stack.size + alt.size > MAX_STACK_SIZE) return ?"STACK_SIZE";
      opcodePos +%= 1;
    };
    if (cond.size != 0) return ?"UNBALANCED_CONDITIONAL";
    null;
  };

  // OP_CHECKMULTISIG(VERIFY) up to its result: pops the arguments and the
  // dummy, returns (success, op count).
  //
  // Core tries signatures against keys in order (top of the stack first):
  // signature 0 against key 0, and on a match both advance, otherwise only
  // the key. Which pairs it reaches depends on earlier results, except
  // the first: signature 0's and key 0's encodings are always checked.
  // Collecting:
  //   - no signatures: success, nothing tried;
  //   - signature 0 empty: it matches no key, so Core never gets past it
  //     and its loop is known (signature 0 against every key until more
  //     signatures are left than keys): run as is. The result is false,
  //     and with NULLFAIL an error if any signature isn't empty;
  //   - otherwise, with NULLFAIL and an empty signature: the unit can't
  //     succeed, so it's an error (after the first pair's encoding
  //     checks);
  //   - otherwise the unit is collected and assumed to succeed. On
  //     success Core has reached every signature, so all their encodings
  //     are checked. It has reached the keys up to the last match, so the
  //     unit's keys stop before the first key with a bad encoding: Core
  //     errors on reaching that key, and a unit that needs it fails in
  //     the verifier. A unit with an empty signature (only without
  //     NULLFAIL) can't pass: the input is invalid, as it is in Core
  //     unless the script is valid because the CHECKMULTISIG fails.
  func checkMultisig(stack : Stack, script : Blob, codeStart : Nat, flags : Flags, sv : SigVersion, inp : Input, opCount0 : Nat) : Result.Result<(Bool, Nat), Text> {
    let minimal = flags & MINIMALDATA != 0;
    var i = 1;
    if (stack.size < i) return #err "INVALID_STACK_OPERATION";
    let ?nKeysI = num(top(stack, i), minimal) else return #err "SCRIPTNUM";
    if (nKeysI < 0 or nKeysI > MAX_PUBKEYS_PER_MULTISIG) return #err "PUBKEY_COUNT";
    let nKeys = Int.abs(nKeysI);
    let opCount = opCount0 + nKeys;
    if (opCount > MAX_OPS_PER_SCRIPT) return #err "OP_COUNT";
    i += 1;
    let ikey = i;
    i += nKeys;
    if (stack.size < i) return #err "INVALID_STACK_OPERATION";
    let ?nSigsI = num(top(stack, i), minimal) else return #err "SCRIPTNUM";
    if (nSigsI < 0 or nSigsI > nKeys) return #err "SIG_COUNT";
    let nSigs = Int.abs(nSigsI);
    i += 1;
    let isig = i;
    i += nSigs;
    if (stack.size < i) return #err "INVALID_STACK_OPERATION";

    // In Core's order: key k is top(ikey + k), signature k top(isig + k).
    func keyAt(k : Nat) : Blob = top(stack, ikey + k);
    func sigAt(k : Nat) : Blob = top(stack, isig + k);

    var scriptCode = slice(script, codeStart, script.size() - codeStart : Nat);
    if (sv == #base) {
      var k = 0;
      while (k < nSigs) {
        let (code, found) = findAndDelete(scriptCode, pushEncoding(sigAt(k)));
        if (found > 0 and flags & CONST_SCRIPTCODE != 0) return #err "SIG_FINDANDDELETE";
        scriptCode := code;
        k += 1;
      };
    };

    var empty = 0;
    var k = 0;
    while (k < nSigs) { if (sigAt(k).size() == 0) empty += 1; k += 1 };

    var success = true;
    if (nSigs > 0 and sigAt(0).size() == 0) {
      // Core's loop: signature 0 against keys 0, 1, ... until more
      // signatures are left than keys.
      var key = 0;
      label tries loop {
        switch (checkSignatureEncoding(sigAt(0), flags)) { case (?e) return #err e; case null {} };
        switch (checkPubKeyEncoding(keyAt(key), flags, sv)) { case (?e) return #err e; case null {} };
        key += 1;
        if (nSigs > (nKeys - key : Nat)) break tries;
      };
      success := false;
      if (empty < nSigs and flags & NULLFAIL != 0) return #err "NULLFAIL";
    } else if (nSigs > 0) {
      // The first pair, always reached.
      switch (checkSignatureEncoding(sigAt(0), flags)) { case (?e) return #err e; case null {} };
      switch (checkPubKeyEncoding(keyAt(0), flags, sv)) { case (?e) return #err e; case null {} };
      if (empty > 0 and flags & NULLFAIL != 0) return #err "NULLFAIL";
      var usable = 1;
      label keys while (usable < nKeys) {
        switch (checkPubKeyEncoding(keyAt(usable), flags, sv)) { case (?_) break keys; case null {} };
        usable += 1;
      };
      let keys = VarArray.tabulate<Blob>(usable, keyAt).toArray();
      let sigs = VarArray.tabulate<Check.Signed>(
        nSigs,
        func j {
          let sig = sigAt(j);
          if (sig.size() == 0) {
            { sighash = ""; sig };
          } else {
            let hashType = sig[sig.size() - 1 : Nat].toNat32();
            { sighash = ecdsaSighash(inp, scriptCode, hashType, sv); sig = withoutLast(sig) };
          };
        },
      ).toArray();
      inp.out.add(#multisig { keys; sigs });
      // Collected first: if the unit fails, these signatures need not be
      // reached in Core.
      k := 1;
      while (k < nSigs) {
        switch (checkSignatureEncoding(sigAt(k), flags)) { case (?e) return #err e; case null {} };
        k += 1;
      };
    };

    // Clean up: the arguments, then the dummy.
    var n = i - 1 : Nat;
    while (n > 0) { ignore pop(stack); n -= 1 };
    if (stack.size < 1) return #err "INVALID_STACK_OPERATION";
    if (flags & NULLDUMMY != 0 and top(stack, 1).size() != 0) return #err "SIG_NULLDUMMY";
    ignore pop(stack);
    #ok(success, opCount);
  };

  // ---------------------------------------------------------------------
  // Lock times (Core's CheckLockTime, CheckSequence).
  // ---------------------------------------------------------------------

  func checkLockTime(inp : Input, n : Nat) : Bool {
    let tx = inp.ctx.tx;
    let lock = tx.locktime.toNat();
    if (not ((lock < LOCKTIME_THRESHOLD and n < LOCKTIME_THRESHOLD) or (lock >= LOCKTIME_THRESHOLD and n >= LOCKTIME_THRESHOLD))) return false;
    if (n > lock) return false;
    if (tx.inputs[inp.nIn].sequence == 0xffff_ffff) return false;
    true;
  };

  func checkSequence(inp : Input, n : Nat) : Bool {
    let tx = inp.ctx.tx;
    let txSeq = tx.inputs[inp.nIn].sequence;
    if (tx.version < 2) return false;
    if (txSeq & 0x8000_0000 != 0) return false;
    let mask : Nat32 = (1 << 22) | 0xffff;
    let txMasked = (txSeq & mask).toNat();
    let nMasked = ((n % 0x1_0000_0000).toNat32() & mask).toNat();
    let typeFlag : Nat = 1 * 0x40_0000;
    if (not ((txMasked < typeFlag and nMasked < typeFlag) or (txMasked >= typeFlag and nMasked >= typeFlag))) return false;
    if (nMasked > txMasked) return false;
    true;
  };

  // ---------------------------------------------------------------------
  // Witness programs (Core's VerifyWitnessProgram, ExecuteWitnessScript).
  // ---------------------------------------------------------------------

  func executeWitnessScript(init : [Blob], script : Blob, flags : Flags, sv : SigVersion, inp : Input) : ?Text {
    if (sv == #tapscript) {
      // OP_SUCCESSx overrides everything.
      var pc = 0;
      label scan loop {
        switch (Sighash.nextOp(script, pc)) {
          case (#end) break scan;
          case (#fail _) return ?"BAD_OPCODE";
          case (#ok(op, next)) {
            if (isOpSuccess(op)) {
              if (flags & DISCOURAGE_OP_SUCCESS != 0) return ?"DISCOURAGE_OP_SUCCESS";
              return null;
            };
            pc := next;
          };
        };
      };
      if (init.size() > MAX_STACK_SIZE) return ?"STACK_SIZE";
    };
    for (e in init.values()) {
      if (e.size() > MAX_SCRIPT_ELEMENT_SIZE) return ?"PUSH_SIZE";
    };
    let stack = newStack(init);
    switch (evalScript(stack, script, flags, sv, inp)) {
      case (?e) return ?e;
      case null {};
    };
    if (stack.size != 1) return ?"CLEANSTACK";
    if (not castToBool(top(stack, 1))) return ?"EVAL_FALSE";
    null;
  };

  func serializedSize(stack : [Blob]) : Nat {
    var n = Tx.compactSizeBytes(stack.size()).size();
    for (e in stack.values()) n += Tx.compactSizeBytes(e.size()).size() + e.size();
    n;
  };

  func verifyWitnessProgram(witness : [Blob], version : Nat8, program : Blob, flags : Flags, inp : Input, isP2sh : Bool) : ?Text {
    let w = witness.size();
    if (version == 0) {
      if (program.size() == 32) {
        if (w == 0) return ?"WITNESS_PROGRAM_WITNESS_EMPTY";
        let script = witness[w - 1 : Nat];
        if (sha256(script) != program) return ?"WITNESS_PROGRAM_MISMATCH";
        return executeWitnessScript(VarArray.tabulate<Blob>(w - 1 : Nat, func i = witness[i]).toArray(), script, flags, #v0, inp);
      };
      if (program.size() == 20) {
        if (w != 2) return ?"WITNESS_PROGRAM_MISMATCH";
        return executeWitnessScript(witness, p2pkhScript(program), flags, #v0, inp);
      };
      return ?"WITNESS_PROGRAM_WRONG_LENGTH";
    };
    if (version == 1 and program.size() == 32 and not isP2sh) {
      if (flags & TAPROOT == 0) return null;
      if (w == 0) return ?"WITNESS_PROGRAM_WITNESS_EMPTY";
      var n = w;
      let last = witness[w - 1 : Nat];
      if (w >= 2 and last.size() > 0 and last[0] == ANNEX_TAG) {
        inp.annexHash := ?sha256(Sighash.withLength(last));
        n -= 1;
      } else {
        inp.annexHash := null;
      };
      if (n == 1) {
        // Key path.
        return schnorrCheck(inp, witness[0], program, #taproot);
      };
      // Script path.
      let control = witness[n - 1 : Nat];
      let script = witness[n - 2 : Nat];
      let cs = control.size();
      if (cs < TAPROOT_CONTROL_BASE_SIZE or cs > TAPROOT_CONTROL_MAX_SIZE or (cs - TAPROOT_CONTROL_BASE_SIZE : Nat) % TAPROOT_CONTROL_NODE_SIZE != 0) return ?"TAPROOT_WRONG_CONTROL_SIZE";
      let leafVersion = control[0] & TAPROOT_LEAF_MASK;
      inp.tapleafHash := tapleafHash(leafVersion, script);
      // The commitment (Core's VerifyTaprootCommitment): collected.
      inp.out.add(taprootCommitment(control, program, inp.tapleafHash));
      if (leafVersion == TAPROOT_LEAF_TAPSCRIPT) {
        inp.weightLeft := serializedSize(witness) + VALIDATION_WEIGHT_OFFSET;
        return executeWitnessScript(VarArray.tabulate<Blob>(n - 2 : Nat, func i = witness[i]).toArray(), script, flags, #tapscript, inp);
      };
      if (flags & DISCOURAGE_UPGRADABLE_TAPROOT_VERSION != 0) return ?"DISCOURAGE_UPGRADABLE_TAPROOT_VERSION";
      return null;
    };
    // Pay-to-anchor.
    if (not isP2sh and version == 1 and program.size() == 2 and program[0] == 0x4e and program[1] == 0x73) return null;
    if (flags & DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM != 0) return ?"DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM";
    null;
  };

  func p2pkhScript(hash : Blob) : Blob {
    let out = VarArray.repeat<Nat8>(0, 25);
    out[0] := OP_DUP;
    out[1] := OP_HASH160;
    out[2] := 0x14;
    var i = 0;
    while (i < 20) { out[3 + i] := hash[i]; i += 1 };
    out[23] := OP_EQUALVERIFY;
    out[24] := OP_CHECKSIG;
    out.toBlob();
  };

  // ---------------------------------------------------------------------
  // VerifyScript.
  // ---------------------------------------------------------------------

  // Core's `VerifyScript` for input `nIn`, collecting its checks into
  // `out`. #ok: valid iff every check collected passes. `ctx.spent` must
  // hold one output per input ("SPENT_OUTPUTS_MISMATCH"), and `nIn` must
  // be an input ("TX_INDEX").
  public func verifyInput(ctx : Context, nIn : Nat, flags : Flags, out : List.List<Check.Check>) : Result.Result<(), Text> {
    let tx = ctx.tx;
    // As libbitcoinconsensus named them.
    if (nIn >= tx.inputs.size()) return #err "TX_INDEX";
    if (ctx.spent.size() != tx.inputs.size()) return #err "SPENT_OUTPUTS_MISMATCH";
    let input = tx.inputs[nIn];
    let scriptSig = input.scriptSig;
    let prevout = ctx.spent[nIn];
    let scriptPubKey = prevout.script;
    let witness = if (nIn < tx.witnesses.size()) tx.witnesses[nIn] else [];
    let inp : Input = {
      ctx;
      nIn;
      amount = prevout.value;
      out;
      hashes = List.empty();
      var codesepPos = 0xffff_ffff;
      var tapleafHash = "";
      var annexHash = null;
      var weightLeft = 0;
    };
    func fail(e : Text) : Result.Result<(), Text> = #err e;

    if (flags & SIGPUSHONLY != 0 and not isPushOnly(scriptSig)) return fail "SIG_PUSHONLY";

    let stack = newStack([]);
    switch (evalScript(stack, scriptSig, flags, #base, inp)) { case (?e) return fail e; case null {} };
    let copy = if (flags & P2SH != 0) toArray(stack) else [];
    switch (evalScript(stack, scriptPubKey, flags, #base, inp)) { case (?e) return fail e; case null {} };
    if (stack.size == 0) return fail "EVAL_FALSE";
    if (not castToBool(top(stack, 1))) return fail "EVAL_FALSE";

    var hadWitness = false;
    var cleanTo : ?Nat = null; // the stack, resized to 1 by a witness program
    if (flags & WITNESS != 0) {
      switch (witnessProgram(scriptPubKey)) {
        case (?(version, program)) {
          hadWitness := true;
          if (scriptSig.size() != 0) return fail "WITNESS_MALLEATED";
          switch (verifyWitnessProgram(witness, version, program, flags, inp, false)) { case (?e) return fail e; case null {} };
          cleanTo := ?1;
        };
        case null {};
      };
    };

    var finalSize = switch cleanTo { case (?n) n; case null stack.size };

    if (flags & P2SH != 0 and isP2sh(scriptPubKey)) {
      if (not isPushOnly(scriptSig)) return fail "SIG_PUSHONLY";
      let s2 = newStack(copy);
      // Not empty: the P2SH template would have failed on an empty stack.
      let redeem = pop(s2);
      switch (evalScript(s2, redeem, flags, #base, inp)) { case (?e) return fail e; case null {} };
      if (s2.size == 0) return fail "EVAL_FALSE";
      if (not castToBool(top(s2, 1))) return fail "EVAL_FALSE";
      finalSize := s2.size;
      if (flags & WITNESS != 0) {
        switch (witnessProgram(redeem)) {
          case (?(version, program)) {
            hadWitness := true;
            if (scriptSig != pushEncoding(redeem)) return fail "WITNESS_MALLEATED_P2SH";
            switch (verifyWitnessProgram(witness, version, program, flags, inp, true)) { case (?e) return fail e; case null {} };
            finalSize := 1;
          };
          case null {};
        };
      };
    };

    if (flags & CLEANSTACK != 0) {
      if (finalSize != 1) return fail "CLEANSTACK";
    };
    if (flags & WITNESS != 0) {
      if (not hadWitness and witness.size() > 0) return fail "WITNESS_UNEXPECTED";
    };
    #ok;
  };

  // Every input of `tx`, as `verifyInput`: all checks in input order, or
  // the first input's error with its index.
  public func verifyTx(tx : Tx.Tx, spent : [Tx.Output], flags : Flags) : Result.Result<[Check.Check], (Nat, Text)> {
    let ctx = context(tx, spent);
    let out = List.empty<Check.Check>();
    var i = 0;
    let n = tx.inputs.size();
    while (i < n) {
      switch (verifyInput(ctx, i, flags, out)) {
        case (#err e) return #err(i, e);
        case (#ok) {};
      };
      i += 1;
    };
    #ok(out.toArray());
  };
};
