#!/usr/bin/env python3
"""Picks a sample of mainnet checks from scripts/dump-blocks.mo dumps and
derives variants from them, so that the sample reaches every branch of the
Motoko verifier (Check.verify and Secp256k1) and the cases motoko-bitcoin's
ECDSA handles for Bitcoin (high S, lax DER, hybrid keys). Writes the
fixture for test/Check.test.mo, and with --dump the same cases in Dump.mo's
format for the block explorer's Rust crosscheck, which must agree with
every verdict (they come from libsecp256k1, not from this script).

    python3 scripts/sample-checks.py --dump sample.txt checks-450000.txt checks-900000.txt checks-979340.txt > MainnetChecks.mo.new
    (block-explorer/verifier) cargo run --release --example crosscheck -- sample.txt
    mv MainnetChecks.mo.new test/fixtures/MainnetChecks.mo

The picks are the first matching checks in file order, so the same dumps
give the same fixture.
"""

import sys

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % P == 0:
            return None
        l = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        l = (b[1] - a[1]) * pow(b[0] - a[0], -1, P) % P
    x = (l * l - a[0] - b[0]) % P
    return (x, (l * (a[0] - x) - a[1]) % P)


def mul(k, pt):
    r = None
    while k:
        if k & 1:
            r = add(r, pt)
        pt = add(pt, pt)
        k >>= 1
    return r


def lift(x):
    """The point with x and an even y, or None."""
    c = (pow(x, 3, P) + 7) % P
    y = pow(c, (P + 1) // 4, P)
    if y * y % P != c:
        return None
    return (x, y if y % 2 == 0 else P - y)


def point(key):
    if len(key) == 33 and key[0] in (2, 3):
        pt = lift(int.from_bytes(key[1:], "big"))
        if pt is None:
            return None
        return pt if pt[1] % 2 == key[0] % 2 else (pt[0], P - pt[1])
    if len(key) == 65 and key[0] == 4:
        return (int.from_bytes(key[1:33], "big"), int.from_bytes(key[33:], "big"))
    return None


def der_parse(sig):
    """R, S and their lengths from a strict DER signature (mainnet's since BIP66)."""
    if len(sig) < 8 or sig[0] != 0x30 or sig[2] != 2:
        return None
    rl = sig[3]
    if sig[4 + rl] != 2:
        return None
    sl = sig[5 + rl]
    return int.from_bytes(sig[4:4 + rl], "big"), int.from_bytes(sig[6 + rl:6 + rl + sl], "big"), rl, sl


def ecdsa_ok(key, h, sig):
    d = der_parse(sig) if sig else None
    q = point(key)
    if d is None or q is None:
        return False
    r, s = d[0], min(d[1], N - d[1])
    w = pow(s, -1, N)
    R = add(mul(int.from_bytes(h, "big") * w % N, G), mul(r * w % N, q))
    return R is not None and R[0] % N == r


def der_int(x, pad=0):
    b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")
    if b[0] & 0x80:
        b = b"\0" + b
    return b"\0" * pad + b


def der(r, s, pad=0, long=False):
    """DER, or with `pad` redundant zeros before R and long-form lengths
    (0x82 and two bytes) for the sequence and R, as only a lax parser takes."""
    ln = (lambda n: b"\x82" + n.to_bytes(2, "big")) if long else (lambda n: bytes([n]))
    rb, sb = der_int(r, pad), der_int(s)
    body = b"\x02" + ln(len(rb)) + rb + b"\x02" + bytes([len(sb)]) + sb
    return b"\x30" + ln(len(body)) + body


def padded_to(r, s, size):
    # 10 bytes of tags and lengths with long-form lengths for the sequence and R.
    pad = size - 10 - len(der_int(r)) - len(der_int(s))
    sig = der(r, s, pad, True)
    assert len(sig) == size
    return sig


def flip(b):
    return b[:-1] + bytes([b[-1] ^ 1])


def read_dumps(paths):
    """(block height, kind, fields) of every check, in file order."""
    out = []
    for path in paths:
        height = "?"
        lines = open(path).read().split("\n")
        i = 0
        while i < len(lines):
            line = lines[i]
            while line.endswith("\\"):
                i += 1
                line = line[:-1] + lines[i]
            i += 1
            if line.startswith("# mainnet block "):
                height = line.split()[3]
            if not line or line.startswith("#"):
                continue
            f = line.split(" ")
            out.append((height, f[0], f[1:-1]))
    return out


def unhex(t):
    return b"" if t == "-" else bytes.fromhex(t)


class Cases:
    def __init__(self):
        self.cases = []

    def add(self, name, kind, fields, verdict):
        self.cases.append((name, kind, fields, verdict))

    def ecdsa(self, name, key, h, sig, verdict):
        self.add(name, "ecdsa", {"key": key, "sighash": h, "sig": sig}, verdict)

    def schnorr(self, name, key, h, sig, verdict):
        self.add(name, "schnorr", {"key": key, "sighash": h, "sig": sig}, verdict)

    def taptweak(self, name, internal, tweak, output, odd, verdict):
        self.add(name, "taptweak", {"internal": internal, "tweak": tweak, "output": output, "odd": odd}, verdict)

    def multisig(self, name, keys, sigs, verdict):
        self.add(name, "multisig", {"keys": keys, "sigs": sigs}, verdict)

    def dump(self):
        out = ["# scripts/sample-checks.py: mainnet checks and variants, expected verdicts last"]
        for name, kind, f, v in self.cases:
            if kind in ("ecdsa", "schnorr"):
                body = "%s %s %s" % (f["key"].hex(), f["sighash"].hex(), f["sig"].hex())
            elif kind == "taptweak":
                body = "%s %s %s %d" % (f["internal"].hex(), f["tweak"].hex(), f["output"].hex(), f["odd"])
            else:
                keys = ",".join(k.hex() for k in f["keys"]) or "-"
                sigs = ",".join("%s:%s" % (h.hex(), s.hex()) for h, s in f["sigs"]) or "-"
                body = "%s %s" % (keys, sigs)
            out.append("# %s\n%s %s %d" % (name, kind, body, v))
        return "\n".join(out) + "\n"

    def motoko(self, sources):
        q = lambda b: '"%s"' % b.hex()
        out = [
            "// Mainnet checks and variants for Check.test.mo. Generated by",
            "// scripts/sample-checks.py from scripts/dump-blocks.mo's dumps of blocks",
            "// %s; do not edit by hand. Every verdict agrees with libsecp256k1" % ", ".join(sources),
            "// (the block explorer's verifier crosscheck).",
            "",
            "module {",
            "",
            "  public type Signed = { sighash : Text; sig : Text };",
            "  public type Check = {",
            "    #ecdsa : { key : Text; sighash : Text; sig : Text };",
            "    #schnorr : { key : Text; sighash : Text; sig : Text };",
            "    #multisig : { keys : [Text]; sigs : [Signed] };",
            "    #taptweak : { internal : Text; tweak : Text; output : Text; odd : Bool };",
            "  };",
            "  public type Case = { name : Text; check : Check; verdict : Bool };",
            "",
            "  public let CASES : [Case] = [",
        ]
        for name, kind, f, v in self.cases:
            if kind in ("ecdsa", "schnorr"):
                c = "#%s { key = %s; sighash = %s; sig = %s }" % (kind, q(f["key"]), q(f["sighash"]), q(f["sig"]))
            elif kind == "taptweak":
                c = "#taptweak { internal = %s; tweak = %s; output = %s; odd = %s }" % (
                    q(f["internal"]), q(f["tweak"]), q(f["output"]), "true" if f["odd"] else "false")
            else:
                c = "#multisig { keys = [%s]; sigs = [%s] }" % (
                    ", ".join(q(k) for k in f["keys"]),
                    ", ".join("{ sighash = %s; sig = %s }" % (q(h), q(s)) for h, s in f["sigs"]))
            out.append("    {")
            out.append('      name = "%s";' % name)
            out.append("      check = %s;" % c)
            out.append("      verdict = %s;" % ("true" if v else "false"))
            out.append("    },")
        out += ["  ];", "", "};"]
        return "\n".join(out) + "\n"


def main():
    args = sys.argv[1:]
    dump_path = None
    if args[:1] == ["--dump"]:
        dump_path, args = args[1], args[2:]
    checks = read_dumps(args)
    sources = sorted({h for h, _, _ in checks}, key=int)
    cs = Cases()
    taken = set()

    def first(kind, pred):
        """The first check of `kind` not picked yet that `pred` holds for."""
        for i, (h, k, f) in enumerate(checks):
            if k == kind and i not in taken and pred(f):
                taken.add(i)
                return h, f
        sys.exit("no %s check matches" % kind)

    # ECDSA: each key prefix and DER shape on mainnet.
    def shape(f, cond):
        d = der_parse(unhex(f[2]))
        return d is not None and cond(len(unhex(f[0])), unhex(f[0])[0], d[2], d[3], d[1])

    picks = [
        ("key 02, R 33 bytes, S 32 bytes", lambda n, p, rl, sl, s: p == 2 and rl == 33 and sl == 32),
        ("key 03, R 32 bytes, S 32 bytes", lambda n, p, rl, sl, s: p == 3 and rl == 32 and sl == 32),
        ("key 02, S under 32 bytes", lambda n, p, rl, sl, s: p == 2 and sl < 32),
        ("key 03, R under 32 bytes", lambda n, p, rl, sl, s: p == 3 and rl < 32),
        ("uncompressed key", lambda n, p, rl, sl, s: n == 65 and p == 4),
    ]
    base = None
    for label, cond in picks:
        h, f = first("ecdsa", lambda f: shape(f, cond))
        key, sh, sig = unhex(f[0]), unhex(f[1]), unhex(f[2])
        assert ecdsa_ok(key, sh, sig), label
        cs.ecdsa("mainnet %s: ecdsa, %s" % (h, label), key, sh, sig, True)
        if base is None:
            base = (key, sh, sig)

    # ECDSA variants of the first pick (key 02). Consensus allows a high S
    # on mainnet, so the variants start from the low one, n - S if need be.
    key, sh, sig = base
    r, s, _, _ = der_parse(sig)
    s = min(s, N - s)
    q = point(key)
    unc = b"\x04" + q[0].to_bytes(32, "big") + q[1].to_bytes(32, "big")
    hyb = bytes([6 + q[1] % 2]) + unc[1:]
    cs.ecdsa("ecdsa, high S (n - s): accepted, as Core normalizes", key, sh, der(r, N - s), True)
    cs.ecdsa("ecdsa, lax DER: R with a redundant zero, long-form lengths", key, sh, der(r, s, 1, True), True)
    cs.ecdsa("ecdsa, lax DER padded to 519 bytes, the most a script pushes", key, sh, padded_to(r, s, 519), True)
    cs.ecdsa("ecdsa, lax DER padded to 520 bytes: over the bound", key, sh, padded_to(r, s, 520), False)
    cs.ecdsa("ecdsa, the same key uncompressed", unc, sh, sig, True)
    cs.ecdsa("ecdsa, the same key hybrid (06/07 by y's parity)", hyb, sh, sig, True)
    cs.ecdsa("ecdsa, hybrid key with the wrong parity", bytes([hyb[0] ^ 1]) + hyb[1:], sh, sig, False)
    cs.ecdsa("ecdsa, another hash", key, flip(sh), sig, False)
    cs.ecdsa("ecdsa, key prefix 05", b"\x05" + key[1:], sh, sig, False)
    cs.ecdsa("ecdsa, R and S raw, not DER", key, sh, r.to_bytes(32, "big") + s.to_bytes(32, "big"), False)
    cs.ecdsa("ecdsa, empty signature", key, sh, b"", False)

    # Schnorr: two from mainnet, one with another message.
    for _ in range(2):
        h, f = first("schnorr", lambda f: True)
        cs.schnorr("mainnet %s: schnorr" % h, unhex(f[0]), unhex(f[1]), unhex(f[2]), True)
    k, m, sg = cs.cases[-1][2]["key"], cs.cases[-1][2]["sighash"], cs.cases[-1][2]["sig"]
    cs.schnorr("schnorr, another message", k, flip(m), sg, False)

    # Taproot commitments: both parities, then each way to fail.
    for odd in ("1", "0"):
        h, f = first("taptweak", lambda f: f[3] == odd)
        cs.taptweak("mainnet %s: taptweak, %s y" % (h, "odd" if odd == "1" else "even"),
                    unhex(f[0]), unhex(f[1]), unhex(f[2]), odd == "1", True)
    i, t, o, odd = (cs.cases[-2][2][x] for x in ("internal", "tweak", "output", "odd"))
    nonx = next(x for x in range(1, 100) if lift(x) is None)
    cs.taptweak("taptweak, the wrong parity", i, t, o, not odd, False)
    cs.taptweak("taptweak, another output key", i, t, flip(o), odd, False)
    cs.taptweak("taptweak, a 33-byte internal key", b"\x02" + i, t, o, odd, False)
    cs.taptweak("taptweak, internal x = p", P.to_bytes(32, "big"), t, o, odd, False)
    cs.taptweak("taptweak, internal x not on the curve", nonx.to_bytes(32, "big"), t, o, odd, False)
    cs.taptweak("taptweak, tweak = n", i, N.to_bytes(32, "big"), o, odd, False)
    # G lifts to itself (its y is even); G + (n - 1)G is the point at infinity.
    assert G[1] % 2 == 0
    cs.taptweak("taptweak, P + tG at infinity", G[0].to_bytes(32, "big"), (N - 1).to_bytes(32, "big"), o, odd, False)

    # Multisig: which keys each mainnet unit's signatures match.
    def matched(f):
        keys = [unhex(k) for k in f[0].split(",")] if f[0] != "-" else []
        sigs = [tuple(unhex(x) for x in p.split(":")) for p in f[1].split(",")] if f[1] != "-" else []
        out, ik = [], 0
        for h, s in sigs:
            while ik < len(keys) and not ecdsa_ok(keys[ik], h, s):
                ik += 1
            out.append(ik)
            ik += 1
        return keys, sigs, out

    def match_in_order(keys, sigs):
        """Core's CHECKMULTISIG matching, as Check.verify runs it."""
        isig = ikey = 0
        while isig < len(sigs):
            if len(sigs) - isig > len(keys) - ikey:
                return False
            if ecdsa_ok(keys[ikey], *sigs[isig]):
                isig += 1
            ikey += 1
        return True

    def unit(f, cond):
        """Whether `cond` holds for the unit's (signatures, keys) counts."""
        count = lambda t: 0 if t == "-" else len(t.split(","))
        return cond(count(f[1]), count(f[0]))

    # in_order: the first unit whose signatures match the first keys; two: the
    # first such with two signatures or more, for the swapped case (swapping
    # one signature changes nothing).
    in_order = two = skip = None
    for idx, (h, k, f) in enumerate(checks):
        if k != "multisig" or not unit(f, lambda m, n: 0 < m < n):
            continue
        keys, sigs, at = matched(f)
        if at == list(range(len(sigs))):
            if in_order is None:
                in_order = (h, keys, sigs)
            if two is None and len(sigs) >= 2:
                two = (h, keys, sigs)
        if at != list(range(len(sigs))) and skip is None:
            skip = (h, keys, sigs, at)
        if in_order and two and skip:
            break
    h, f = first("multisig", lambda f: unit(f, lambda m, n: m == n and m > 0))
    full = (h,) + matched(f)[:2]
    assert in_order and two and skip, "no multisig unit with the keys matched in order, with two signatures, or with one skipped"
    h, keys, sigs = in_order
    cs.multisig("mainnet %s: multisig %d-of-%d, the first keys signing" % (h, len(sigs), len(keys)), keys, sigs, True)
    sh_, skeys, ssigs, at = skip
    cs.multisig("mainnet %s: multisig %d-of-%d, keys %s signing (one skipped)" % (
        sh_, len(ssigs), len(skeys), "+".join(str(a + 1) for a in at)), skeys, ssigs, True)
    h, fkeys, fsigs = full
    cs.multisig("mainnet %s: multisig %d-of-%d" % (h, len(fsigs), len(fkeys)), fkeys, fsigs, True)
    cs.multisig("multisig, the signatures swapped: too many fail", two[1], two[2][::-1], False)
    cs.multisig("multisig, no signatures (0-of-n)", keys, [], True)
    cs.multisig("multisig, an empty signature", keys, sigs[:-1] + [(b"", b"")], False)

    # Every multisig verdict as Core's matching gives it.
    for name, kind, f, v in cs.cases:
        if kind == "multisig":
            assert match_in_order(f["keys"], f["sigs"]) == v, name

    if dump_path:
        open(dump_path, "w").write(cs.dump())
    sys.stdout.write(cs.motoko(sources))
    print("%d cases" % len(cs.cases), file=sys.stderr)


main()
