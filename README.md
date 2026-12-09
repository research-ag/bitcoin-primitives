# bitcoin-primitives

Parsing and checking what is on the Bitcoin chain, in Motoko: block headers
and their consensus rules, transactions, output scripts and addresses, and
the script interpreter with its signature hashes and signature checks. Every
module is pure (no state, no storage), so it fits any canister layout.

## What it holds

- **Block headers** (`Header`): parsing of the 80-byte header and its
  fields, double-SHA256 hashing, and the consensus rules: proof of work,
  compact difficulty (nBits ↔ target), chain work, the 2016-block retarget,
  median-time-past (MTP), the future-drift limit and the version floors of
  BIP34, BIP66 and BIP65. The constants are mainnet's.
- **Transactions** (`Tx`): BIP144 (segwit) and legacy parsing by Bitcoin
  Core's rules, txid and wtxid, sizes and weight, CompactSize, and a cheap
  scan that counts inputs and outputs without allocating.
- **Output scripts** (`Script`): the standard templates (P2PK, P2PKH, P2SH,
  P2WPKH, P2WSH, P2TR, witness programs), `isUnspendable` (Core's
  `IsUnspendable`, the rule for what enters the UTXO set), disassembly, and
  a script's last push (a P2SH spend's redeem script).
- **Addresses** (`Address`, `Base58`, `Bech32`): Base58Check and Bech32(m)
  encoding and decoding (BIP173, BIP350), and output script ↔ address for
  mainnet, testnet, signet and regtest.
- **Merkle proofs** (`MerkleBlock`): `encode`, bitcoind's merkleblock
  (CMerkleBlock, BIP37) for one transaction, as `gettxoutproof` returns it.
- **Scripts and signatures** (`Interpreter`, `Sighash`, `Check`,
  `Secp256k1`): Bitcoin Core v31.3's script interpreter with all its
  script flags, and the legacy, BIP143 and BIP341/342 signature hashes,
  each transaction's shared hashes computed once. The interpreter
  *collects* signature checks instead of verifying them: it takes an empty
  signature as a failed check, as Core does, and records every other one
  (`Check`: a key, a signature hash and a signature; a legacy
  `CHECKMULTISIG` as one unit; a taproot script path's commitment), so a
  caller can verify them elsewhere, in a batch. Under NULLFAIL (standard;
  consensus in tapscript) a script then passes if and only if every
  collected check does. `Check.verify` verifies one in Motoko: ECDSA as
  Core's `CPubKey::Verify` (lax DER, S normalized) and BIP340 Schnorr,
  both motoko-bitcoin's, about 50M instructions each.
- `Bytes`: little-endian byte helpers the other modules use, public because
  consumers that store raw headers reuse them.

Disassembly (`Script.asm`) and addresses (`Address.fromScript`) follow
rust-bitcoin 0.32.8 byte for byte, as Esplora returns them, and are tested
against rust-bitcoin's own vectors.

Merkle trees are not built here: see research-ag's `merkle` package
([research-ag/mmr](https://github.com/research-ag/mmr)), module `Bitcoin`
(roots, trees, the CVE-2012-2459 check). `MerkleBlock.encode` takes the
tree as its `Bitcoin.merkleTree` builds it. Esplora's `scriptpubkey_type`
names (formerly `Script.esploraType`) are in the `esplora` package
([research-ag/esplora](https://github.com/research-ag/esplora)).

## How it differs from `bitcoin`

The mops package `bitcoin`
([caffeinelabs/motoko-bitcoin](https://github.com/caffeinelabs/motoko-bitcoin))
is for *making* transactions: keys, ECDSA, BIP32 derivation, and building
outputs and transactions to sign. `bitcoin-primitives` is for *reading and
checking* the chain: it validates headers against the consensus rules,
parses transactions as Core does, classifies and disassembles scripts, and
runs them. It verifies signatures with `bitcoin`'s ECDSA (Core's
`CPubKey::Verify`) and BIP340 Schnorr, and the taproot commitment on its
curve arithmetic (`mo:bitcoin/ec`). It has no keys and does no signing.

## Usage

The package is not on the mops registry. Depend on it by URL, pinned to a
commit, and list its dependencies too: mops does not install the
dependencies of a GitHub dependency. Replace `<commit>` with the full hash
of a commit on `main`; `git ls-remote
https://github.com/research-ag/bitcoin-primitives main` prints the latest.

```toml
[dependencies]
core = "2.7.2"
bitcoin-primitives = "https://github.com/research-ag/bitcoin-primitives#main@<commit>"
sha2 = "0.4.0"
bitcoin = "https://github.com/research-ag/motoko-bitcoin#upstream-preview@3a9e1f9ab2236f778a7f5de497720b26b5660d12"
```

`bitcoin` is pinned to research-ag/motoko-bitcoin's `upstream-preview`
branch: 0.3.1 with its open PRs merged, among them
[#38](https://github.com/research-ag/motoko-bitcoin/pull/38) (BIP340
Schnorr) and [#44](https://github.com/research-ag/motoko-bitcoin/pull/44)
(Bitcoin Core's ECDSA check). None is published yet.

```motoko
import Sha256 "mo:sha2/Sha256";
import Header "mo:bitcoin-primitives/Header";
import Tx "mo:bitcoin-primitives/Tx";

let sha = Sha256.new(#sha256); // one engine, reuse it
let parsed = Header.parseHeader(raw80);
let hash = Header.headerHashBlob(sha, raw80);
let ok = Header.validateAgainst(raw80, height, expectedBits, prevHash, mtp, now);

switch (Tx.parse(rawTx)) {
  case (#ok tx) { let id = Tx.txid(sha, rawTx, tx) };
  case (#err msg) {};
};
```

`src/internal/` is not part of the API; don't import it.

## Conventions

32-byte hashes are in Bitcoin's internal byte order (the sha256d output,
little endian). Convert to the big-endian display hex only at the edges,
with `Header.reverse32` and `Header.bytesToHex`.

The code is written for hot canister paths: it indexes Blobs byte by byte,
keeps the proof-of-work check in fixed-width arithmetic, and avoids
allocation where it can. The tests measure allocation with
`Prim.rts_total_allocation`.

## Development

```sh
mops install
mops test
mops bench
```

The interpreter's tests (`test/Interpreter.test.mo`) run Bitcoin Core's
`script_tests.json`, `tx_valid.json`, `tx_invalid.json` and
`sighash.json`, and the BIP340 and BIP341 vectors, from
`test/fixtures/ScriptVectors.mo`. To regenerate it from a Core checkout and
BIP340's `test-vectors.csv`:

```sh
python3 scripts/script-vectors.py CORE_DIR BIP340_CSV > test/fixtures/ScriptVectors.mo
```

A vector that is valid only because a non-empty signature fails doesn't
fit the collecting rule; the test lists those, by index.

`scripts/` also checks mainnet blocks: `stage-block.py` turns a block from
`bitcoin-cli getblock <hash> 3` (with its prevouts) into
`scripts/.blocks/Block.mo` (not checked in), and `dump-blocks.mo` runs
every input and dumps its checks, unverified, for another verifier (the
block explorer's Rust verifier), which must pass them all.
`dump-checks.mo` dumps the vectors' checks with `Check.verify`'s verdicts,
failing ones included, for a cross-check with that verifier.
`sample-checks.py` picks a sample of such dumps' checks and derives
variants from them, for `test/Check.test.mo`: it verifies them in Motoko
and reaches every branch of the verifier, with every verdict confirmed by
the Rust verifier.

```sh
mkdir -p scripts/.blocks
python3 scripts/stage-block.py block.json.gz > scripts/.blocks/Block.mo
$(mops toolchain bin moc) $(mops sources) -wasi-system-api -o blocks.wasm scripts/dump-blocks.mo
$(mops toolchain bin wasmtime) blocks.wasm > checks.txt
python3 scripts/sample-checks.py --dump sample.txt checks-*.txt > test/fixtures/MainnetChecks.mo
```

## License

MIT, see [LICENSE](LICENSE).
