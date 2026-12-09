#!/usr/bin/env python3
"""Generates test/fixtures/ScriptVectors.mo for test/Interpreter.test.mo.

Inputs (paths as arguments, nothing fetched here):
  CORE  a checkout of Bitcoin Core v31.3; reads src/test/data/
        script_tests.json, tx_valid.json, tx_invalid.json, sighash.json and
        bip341_wallet_vectors.json
  BIP340  BIP340's test-vectors.csv (bitcoin/bips, bip-0340/)

    python3 scripts/script-vectors.py CORE BIP340 > test/fixtures/ScriptVectors.mo

What it does is what Core's harnesses do before calling VerifyScript:
parse the ASM, build the crediting and spending transactions
(script_tests.cpp), map prevouts to inputs (transaction_tests.cpp), and
derive flag runs from each harness's rules: transaction_tests.cpp's in
full, and a fixed selection of script_tests.cpp's DoTest variations,
which are random there. The expected results are Core's; nothing here
verifies a script or a signature.
"""

import csv
import hashlib
import json
import struct
import sys
from decimal import Decimal
from pathlib import Path

# ---------------------------------------------------------------------------
# secp256k1, only to build #TAPROOTOUTPUT# for script_tests.json.

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def point_mul(p, n):
    r = None
    while n:
        if n & 1:
            r = point_add(r, p)
        p = point_add(p, p)
        n >>= 1
    return r


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, b):
    t = sha256(tag.encode())
    return sha256(t + t + b)


# ---------------------------------------------------------------------------
# Scripts (Core's ParseScript, core_read.cpp).

OPS = {
    0x50: "RESERVED", 0x61: "NOP", 0x62: "VER", 0x63: "IF", 0x64: "NOTIF",
    0x65: "VERIF", 0x66: "VERNOTIF", 0x67: "ELSE", 0x68: "ENDIF",
    0x69: "VERIFY", 0x6A: "RETURN", 0x6B: "TOALTSTACK", 0x6C: "FROMALTSTACK",
    0x6D: "2DROP", 0x6E: "2DUP", 0x6F: "3DUP", 0x70: "2OVER", 0x71: "2ROT",
    0x72: "2SWAP", 0x73: "IFDUP", 0x74: "DEPTH", 0x75: "DROP", 0x76: "DUP",
    0x77: "NIP", 0x78: "OVER", 0x79: "PICK", 0x7A: "ROLL", 0x7B: "ROT",
    0x7C: "SWAP", 0x7D: "TUCK", 0x7E: "CAT", 0x7F: "SUBSTR", 0x80: "LEFT",
    0x81: "RIGHT", 0x82: "SIZE", 0x83: "INVERT", 0x84: "AND", 0x85: "OR",
    0x86: "XOR", 0x87: "EQUAL", 0x88: "EQUALVERIFY", 0x89: "RESERVED1",
    0x8A: "RESERVED2", 0x8B: "1ADD", 0x8C: "1SUB", 0x8D: "2MUL", 0x8E: "2DIV",
    0x8F: "NEGATE", 0x90: "ABS", 0x91: "NOT", 0x92: "0NOTEQUAL", 0x93: "ADD",
    0x94: "SUB", 0x95: "MUL", 0x96: "DIV", 0x97: "MOD", 0x98: "LSHIFT",
    0x99: "RSHIFT", 0x9A: "BOOLAND", 0x9B: "BOOLOR", 0x9C: "NUMEQUAL",
    0x9D: "NUMEQUALVERIFY", 0x9E: "NUMNOTEQUAL", 0x9F: "LESSTHAN",
    0xA0: "GREATERTHAN", 0xA1: "LESSTHANOREQUAL", 0xA2: "GREATERTHANOREQUAL",
    0xA3: "MIN", 0xA4: "MAX", 0xA5: "WITHIN", 0xA6: "RIPEMD160", 0xA7: "SHA1",
    0xA8: "SHA256", 0xA9: "HASH160", 0xAA: "HASH256", 0xAB: "CODESEPARATOR",
    0xAC: "CHECKSIG", 0xAD: "CHECKSIGVERIFY", 0xAE: "CHECKMULTISIG",
    0xAF: "CHECKMULTISIGVERIFY", 0xB0: "NOP1", 0xB1: "CHECKLOCKTIMEVERIFY",
    0xB2: "CHECKSEQUENCEVERIFY", 0xB3: "NOP4", 0xB4: "NOP5", 0xB5: "NOP6",
    0xB6: "NOP7", 0xB7: "NOP8", 0xB8: "NOP9", 0xB9: "NOP10",
    0xBA: "CHECKSIGADD",
}
OPNAMES = {}
for code, name in OPS.items():
    OPNAMES[name] = code
    OPNAMES["OP_" + name] = code


def scriptnum(n):
    if n == 0:
        return b""
    neg = n < 0
    a = -n if neg else n
    out = bytearray()
    while a:
        out.append(a & 0xFF)
        a >>= 8
    if out[-1] & 0x80:
        out.append(0x80 if neg else 0)
    elif neg:
        out[-1] |= 0x80
    return bytes(out)


def push(data):
    n = len(data)
    if n < 0x4C:
        return bytes([n]) + data
    if n <= 0xFF:
        return bytes([0x4C, n]) + data
    if n <= 0xFFFF:
        return b"\x4d" + struct.pack("<H", n) + data
    return b"\x4e" + struct.pack("<I", n) + data


def push_int(n):
    if n == -1 or 1 <= n <= 16:
        return bytes([n + 0x50])
    if n == 0:
        return b"\x00"
    return push(scriptnum(n))


def parse_script(s):
    out = b""
    for w in s.replace("\t", " ").replace("\n", " ").split(" "):
        if w == "":
            continue
        if w.isdigit() or (w[0] == "-" and len(w) > 1 and w[1:].isdigit()):
            n = int(w)
            assert -0xFFFFFFFF <= n <= 0xFFFFFFFF, w
            out += push_int(n)
        elif w.startswith("0x") and len(w) > 2:
            out += bytes.fromhex(w[2:])
        elif len(w) >= 2 and w[0] == "'" and w[-1] == "'":
            out += push(w[1:-1].encode())
        else:
            out += bytes([OPNAMES[w]])
    return out


# ---------------------------------------------------------------------------
# Flags (Core's mapFlagNames, bits as script/verify_flags.h).

FLAG_BITS = [
    "P2SH", "STRICTENC", "DERSIG", "LOW_S", "NULLDUMMY", "SIGPUSHONLY",
    "MINIMALDATA", "DISCOURAGE_UPGRADABLE_NOPS", "CLEANSTACK",
    "CHECKLOCKTIMEVERIFY", "CHECKSEQUENCEVERIFY", "WITNESS",
    "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", "MINIMALIF", "NULLFAIL",
    "WITNESS_PUBKEYTYPE", "CONST_SCRIPTCODE", "TAPROOT",
    "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION", "DISCOURAGE_OP_SUCCESS",
    "DISCOURAGE_UPGRADABLE_PUBKEYTYPE",
]
FLAG = {name: 1 << i for i, name in enumerate(FLAG_BITS)}
ALL = (1 << len(FLAG_BITS)) - 1


def parse_flags(s):
    if s == "" or s == "NONE":
        return 0
    f = 0
    for w in s.split(","):
        f |= FLAG[w]
    return f


def trim(f):
    if not f & FLAG["P2SH"]:
        f &= ~FLAG["WITNESS"]
    if not f & FLAG["WITNESS"]:
        f &= ~FLAG["CLEANSTACK"]
    return f


def fill(f):
    if f & FLAG["CLEANSTACK"]:
        f |= FLAG["WITNESS"]
    if f & FLAG["WITNESS"]:
        f |= FLAG["P2SH"]
    return f


def exclude_individual(f):
    out = []
    for bit in FLAG.values():
        g = trim(f & ~bit)
        if g != f and g not in out:
            out.append(g)
    return out


# ---------------------------------------------------------------------------
# Transactions.


def compact(n):
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + struct.pack("<H", n)
    if n <= 0xFFFFFFFF:
        return b"\xfe" + struct.pack("<I", n)
    return b"\xff" + struct.pack("<Q", n)


def ser_tx(version, vin, vout, wit, locktime, with_witness=True):
    segwit = with_witness and any(len(w) for w in wit)
    out = struct.pack("<I", version)
    if segwit:
        out += b"\x00\x01"
    out += compact(len(vin))
    for h, n, ss, seq in vin:
        out += h + struct.pack("<I", n) + compact(len(ss)) + ss + struct.pack("<I", seq)
    out += compact(len(vout))
    for v, s in vout:
        out += struct.pack("<q", v) + compact(len(s)) + s
    if segwit:
        for w in wit:
            out += compact(len(w)) + b"".join(compact(len(e)) + e for e in w)
    out += struct.pack("<I", locktime)
    return out


def txid(version, vin, vout, locktime):
    return sha256(sha256(ser_tx(version, vin, vout, [], locktime, False)))


def parse_tx(b):
    pos = 0

    def read(n):
        nonlocal pos
        r = b[pos : pos + n]
        assert len(r) == n
        pos += n
        return r

    def u32():
        return struct.unpack("<I", read(4))[0]

    def cs():
        n = read(1)[0]
        if n < 0xFD:
            return n
        return struct.unpack({0xFD: "<H", 0xFE: "<I", 0xFF: "<Q"}[n], read({0xFD: 2, 0xFE: 4, 0xFF: 8}[n]))[0]

    def vins():
        out = []
        for _ in range(cs()):
            h = read(32)
            n = u32()
            ss = read(cs())
            out.append((h, n, ss, u32()))
        return out

    def vouts():
        out = []
        for _ in range(cs()):
            v = struct.unpack("<q", read(8))[0]
            out.append((v, read(cs())))
        return out

    version = u32()
    vin = vins()
    flags = 0
    if len(vin) == 0:
        flags = read(1)[0]
        if flags:
            vin = vins()
            vout = vouts()
        else:
            vout = []
    else:
        vout = vouts()
    wit = [[] for _ in vin]
    if flags & 1:
        wit = [[read(cs()) for _ in range(cs())] for _ in vin]
    locktime = u32()
    assert pos == len(b)
    return version, vin, vout, wit, locktime


# ---------------------------------------------------------------------------
# Output.


def hx(b):
    return b.hex()


def mo_text(t):
    return '"' + t.replace("\\", "\\\\").replace('"', '\\"') + '"'


def flag_names(f):
    return ",".join(n for n in FLAG_BITS if f & FLAG[n]) or "NONE"


def script_tests(core):
    tests = json.loads((core / "src/test/data/script_tests.json").read_text(), parse_float=Decimal)
    key0 = G  # privkey 1
    rows = []
    for idx, t in enumerate(tests):
        pos = 0
        witness = []
        value = 0
        leaf = None
        if t and isinstance(t[0], list):
            for e in t[0][:-1]:
                if e.startswith("#SCRIPT#"):
                    witness.append(parse_script(e[len("#SCRIPT#") :]))
                elif e == "#CONTROLBLOCK#":
                    leaf = witness[-1]
                    lh = tagged("TapLeaf", bytes([0xC0]) + compact(len(leaf)) + leaf)
                    internal = key0[0].to_bytes(32, "big")
                    tweak = int.from_bytes(tagged("TapTweak", internal + lh), "big")
                    q = point_add(key0, point_mul(G, tweak))
                    witness.append(bytes([0xC0 | (q[1] & 1)]) + internal)
                    leaf = q
                else:
                    witness.append(bytes.fromhex(e))
            value = int(Decimal(t[0][-1]) * 100_000_000)
            pos = 1
        if len(t) < 4 + pos:
            continue
        script_sig = parse_script(t[pos])
        spk_text = t[pos + 1]
        if spk_text == "0x51 0x20 #TAPROOTOUTPUT#":
            spk = b"\x51\x20" + leaf[0].to_bytes(32, "big")
        else:
            spk = parse_script(spk_text)
        flags = parse_flags(t[pos + 2])
        error = t[pos + 3]
        if flags & FLAG["CLEANSTACK"]:
            flags |= FLAG["P2SH"] | FLAG["WITNESS"]
        credit_vin = [(b"\x00" * 32, 0xFFFFFFFF, b"\x00\x00", 0xFFFFFFFF)]
        credit_vout = [(value, spk)]
        h = txid(1, credit_vin, credit_vout, 0)
        spend = ser_tx(1, [(h, 0, script_sig, 0xFFFFFFFF)], [(value, b"")], [witness], 0)
        # DoTest's variations: removing flags from a passing test, adding
        # flags to a failing one; here each single flag (trimmed or filled
        # to a valid combination), none and all.
        expect = error == "OK"
        variations = []
        for bit in list(FLAG.values()) + [ALL]:
            g = trim(flags & ~bit) if expect else fill(flags | bit)
            if g != flags and g not in variations:
                variations.append(g)
        rows.append((idx, spend, spk, value, flags, error, variations))
    return rows


def tx_tests(core, name, valid):
    tests = json.loads((core / "src/test/data" / name).read_text())
    rows = []
    badtx = []
    for idx, t in enumerate(tests):
        if not isinstance(t[0], list):
            continue
        prevouts = {}
        for inp in t[0]:
            h = bytes.fromhex(inp[0])[::-1]
            n = inp[1] & 0xFFFFFFFF
            prevouts[(h, n)] = (parse_script(inp[2]), inp[3] if len(inp) >= 4 else 0)
        raw = bytes.fromhex(t[1])
        version, vin, vout, wit, locktime = parse_tx(raw)
        spent = [prevouts[(h, n)] for h, n, _, _ in vin]
        if t[2] == "BADTX":
            badtx.append(idx)
            continue
        f = parse_flags(t[2])
        runs = []
        if valid:
            runs.append((ALL & ~f, True))
            for bit in FLAG.values():
                runs.append((trim(ALL & ~(f | bit)), True))
            for g in exclude_individual(f):
                runs.append((ALL & ~g, False))
        else:
            runs.append((f, False))
            for bit in FLAG.values():
                runs.append((fill(f | bit), False))
            for g in exclude_individual(f):
                runs.append((g, True))
        seen = []
        for r in runs:
            if r not in seen:
                seen.append(r)
        rows.append((idx, raw, spent, seen))
    return rows, badtx


def sighash_tests(core):
    tests = json.loads((core / "src/test/data/sighash.json").read_text())
    rows = []
    for t in tests:
        if len(t) == 1:
            continue
        raw, script, n_in, hash_type, expected = t
        rows.append((bytes.fromhex(raw), bytes.fromhex(script), n_in, hash_type & 0xFFFFFFFF, bytes.fromhex(expected)[::-1]))
    return rows


def bip340(path):
    rows = []
    with open(path, newline="") as f:
        for r in csv.DictReader(f):
            rows.append((int(r["index"]), bytes.fromhex(r["public key"]), bytes.fromhex(r["message"]), bytes.fromhex(r["signature"]), r["verification result"] == "TRUE", r["comment"]))
    return rows


def bip341(core):
    d = json.loads((core / "src/test/data/bip341_wallet_vectors.json").read_text())
    keypath = []
    for case in d["keyPathSpending"]:
        version, vin, vout, wit, locktime = parse_tx(bytes.fromhex(case["given"]["rawUnsignedTx"]))
        spent = [(bytes.fromhex(u["scriptPubKey"]), u["amountSats"]) for u in case["given"]["utxosSpent"]]
        for s in case["inputSpending"]:
            i = s["given"]["txinIndex"]
            w = [[] for _ in vin]
            w[i] = [bytes.fromhex(e) for e in s["expected"]["witness"]]
            signed = ser_tx(version, vin, vout, w, locktime)
            keypath.append((signed, spent, i, s["given"]["hashType"], bytes.fromhex(s["intermediary"]["sigHash"])))
    leaves_rows = []
    tweak_rows = []
    for case in d["scriptPubKey"]:
        internal = bytes.fromhex(case["given"]["internalPubkey"])
        inter = case["intermediary"]
        output = bytes.fromhex(inter["tweakedPubkey"])
        tweak = bytes.fromhex(inter["tweak"])
        tree = case["given"]["scriptTree"]
        if tree is None:
            tweak_rows.append((internal, tweak, output))
            continue
        leaves = {}

        def walk(n):
            if isinstance(n, list):
                for c in n:
                    walk(c)
            else:
                leaves[n["id"]] = (n["leafVersion"], bytes.fromhex(n["script"]))

        walk(tree)
        for i, (lv, script) in sorted(leaves.items()):
            leaves_rows.append((internal, lv, script, bytes.fromhex(inter["leafHashes"][i]), bytes.fromhex(case["expected"]["scriptPathControlBlocks"][i]), tweak, output))
    return keypath, leaves_rows, tweak_rows


def main():
    core = Path(sys.argv[1])
    st = script_tests(core)
    tv, tv_bad = tx_tests(core, "tx_valid.json", True)
    ti, ti_bad = tx_tests(core, "tx_invalid.json", False)
    sh = sighash_tests(core)
    b340 = bip340(sys.argv[2])
    kp, leaves, tweaks = bip341(core)
    out = []
    w = out.append
    w("// Script interpreter fixtures for Interpreter.test.mo. Generated by")
    w("// scripts/script-vectors.py; do not edit by hand.")
    w("//")
    w("// - SCRIPT_TESTS: Bitcoin Core v31.3's src/test/data/script_tests.json,")
    w("//   with script_tests.cpp's DoTest setup: the spending transaction")
    w("//   (crediting transaction's txid as its prevout), the spent output,")
    w("//   the flags (CLEANSTACK adds P2SH and WITNESS), Core's expected error,")
    w("//   and a fixed selection of the flag variations DoTest draws at random,")
    w("//   each keeping the result: a passing test without each single flag and")
    w("//   without all, a failing one with each added.")
    w("// - TX_VALID / TX_INVALID: tx_valid.json and tx_invalid.json with the")
    w("//   spent outputs in input order and transaction_tests.cpp's runs:")
    w("//   (flags, expected valid). The first run is the main one. Entries")
    w("//   whose flags are BADTX (CheckTransaction fails, no script is run)")
    w("//   are not here: tx_invalid.json entries %s." % ", ".join(map(str, ti_bad)))
    assert not tv_bad
    w("// - SIGHASH: sighash.json, legacy signature hashes; the hash in")
    w("//   internal byte order (the file has it reversed).")
    w("// - BIP340: bip-0340/test-vectors.csv (sha256 %s)." % hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
    w("// - BIP341_KEYPATH / BIP341_LEAVES / BIP341_TWEAKS: bip341_wallet_vectors.json;")
    w("//   key-path spends signed with the expected witness, script leaves with")
    w("//   their control blocks, and the key-only outputs.")
    w("")
    w("module {")
    w("")
    w("  public type ScriptTest = { index : Nat; tx : Text; script : Text; value : Nat64; flags : Nat32; error : Text; variations : [Nat32] };")
    w("  public type TxTest = { index : Nat; tx : Text; spent : [(Text, Nat64)]; runs : [(Nat32, Bool)] };")
    w("  public type SighashTest = { tx : Text; script : Text; nIn : Nat; hashType : Nat32; hash : Text };")
    w("  public type Bip340 = { index : Nat; key : Text; msg : Text; sig : Text; valid : Bool; comment : Text };")
    w("  public type KeyPath = { tx : Text; spent : [(Text, Nat64)]; nIn : Nat; hashType : Nat8; sighash : Text };")
    w("  public type Leaf = { internal : Text; leafVersion : Nat8; script : Text; leafHash : Text; control : Text; tweak : Text; output : Text };")
    w("  public type Tweak = { internal : Text; tweak : Text; output : Text };")
    w("")
    w("  public let SCRIPT_TESTS : [ScriptTest] = [")
    for idx, tx, spk, value, flags, error, var in st:
        w("    { index = %d; tx = \"%s\"; script = \"%s\"; value = %d; flags = 0x%x; error = \"%s\"; variations = [%s] }," % (idx, hx(tx), hx(spk), value, flags, error, ", ".join("0x%x" % v for v in var)))
    w("  ];")
    w("")
    for name, rows in (("TX_VALID", tv), ("TX_INVALID", ti)):
        w("  public let %s : [TxTest] = [" % name)
        for idx, raw, spent, runs in rows:
            sp = ", ".join('("%s", %d)' % (hx(s), v) for s, v in spent)
            rs = ", ".join("(0x%x, %s)" % (f, "true" if e else "false") for f, e in runs)
            w("    { index = %d; tx = \"%s\"; spent = [%s]; runs = [%s] }," % (idx, hx(raw), sp, rs))
        w("  ];")
        w("")
    w("  public let SIGHASH : [SighashTest] = [")
    for raw, script, n_in, ht, h in sh:
        w("    { tx = \"%s\"; script = \"%s\"; nIn = %d; hashType = 0x%x; hash = \"%s\" }," % (hx(raw), hx(script), n_in, ht, hx(h)))
    w("  ];")
    w("")
    w("  public let BIP340 : [Bip340] = [")
    for i, key, msg, sig, ok, comment in b340:
        w("    { index = %d; key = \"%s\"; msg = \"%s\"; sig = \"%s\"; valid = %s; comment = %s }," % (i, hx(key), hx(msg), hx(sig), "true" if ok else "false", mo_text(comment)))
    w("  ];")
    w("")
    w("  public let BIP341_KEYPATH : [KeyPath] = [")
    for signed, spent, i, ht, h in kp:
        sp = ", ".join('("%s", %d)' % (hx(s), v) for s, v in spent)
        w("    { tx = \"%s\"; spent = [%s]; nIn = %d; hashType = %d; sighash = \"%s\" }," % (hx(signed), sp, i, ht, hx(h)))
    w("  ];")
    w("")
    w("  public let BIP341_LEAVES : [Leaf] = [")
    for internal, lv, script, lh, control, tweak, output in leaves:
        w("    { internal = \"%s\"; leafVersion = %d; script = \"%s\"; leafHash = \"%s\"; control = \"%s\"; tweak = \"%s\"; output = \"%s\" }," % (hx(internal), lv, hx(script), hx(lh), hx(control), hx(tweak), hx(output)))
    w("  ];")
    w("")
    w("  public let BIP341_TWEAKS : [Tweak] = [")
    for internal, tweak, output in tweaks:
        w("    { internal = \"%s\"; tweak = \"%s\"; output = \"%s\" }," % (hx(internal), hx(tweak), hx(output)))
    w("  ];")
    w("")
    w("};")
    print("\n".join(out))
    print("script_tests %d, tx_valid %d, tx_invalid %d (+%d BADTX), sighash %d, bip340 %d, bip341 keypath %d leaves %d tweaks %d" % (len(st), len(tv), len(ti), len(ti_bad), len(sh), len(b340), len(kp), len(leaves), len(tweaks)), file=sys.stderr)


main()
