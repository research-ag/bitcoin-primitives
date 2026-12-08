# bitcoin-primitives

Parsing and checking what is on the Bitcoin chain, in Motoko: block headers
and their consensus rules, transactions, output scripts and addresses. Every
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
parses transactions as Core does, and classifies and disassembles scripts.
It has no keys and does no signing.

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
sha2 = "0.3.3"
```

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

## License

MIT, see [LICENSE](LICENSE).
