// End-to-end validation tests on the pure validateAgainst.

import { test; suite } "mo:test";
import Array "mo:core/Array";
import Blob "mo:core/Blob";
import Nat8 "mo:core/Nat8";
import Result "mo:core/Result";

import Sha256 "mo:sha2/Sha256";
import Header "../src/Header";
import F "fixtures/Fixtures";

let SHA = Sha256.new(#sha256);

ignore Nat8.toNat;

let FUTURE_NOW : Int = 9_999_999_999; // year ~2286, well past any fixture

func parsedAt(hex : Text) : Header.Parsed {
  switch (Header.parseHeader(Header.hexToBlob(hex))) {
    case (?p) p;
    case null { assert false; loop {} };
  };
};

func isOk(r : Result.Result<(), Text>) : Bool {
  switch r { case (#ok()) true; case (#err _) false };
};

let chainHex : [Text] = [
  F.H_0,
  F.H_1,
  F.H_2,
  F.H_3,
  F.H_4,
  F.H_5,
  F.H_6,
  F.H_7,
  F.H_8,
  F.H_9,
  F.H_10,
];

suite(
  "validateAgainst",
  func() {
    test(
      "first 10 mainnet headers all validate",
      func() {
        var height = 1;
        while (height < chainHex.size()) {
          let prevP = parsedAt(chainHex[height - 1]);
          let prevHash = Header.headerHashBlob(SHA, Header.hexToBlob(chainHex[height - 1]));
          // collect last up-to-11 timestamps before `height`
          let n : Nat = if (height < 11) height else 11;
          let buf = Array.tabulate<Nat32>(
            n,
            func(i) {
              parsedAt(chainHex[height - 1 - i]).time;
            },
          );
          let mtp = Header.medianTimePast(buf);
          let r = Header.validateAgainst(
            Header.hexToBlob(chainHex[height]),
            height,
            prevP.bits, // no retargets in first 10 blocks
            prevHash,
            mtp,
            FUTURE_NOW,
          );
          assert isOk(r);
          height += 1;
        };
      },
    );

    test(
      "mutated nonce fails proof-of-work",
      func() {
        let bs = Header.hexToBlob(F.H_5).toArray();
        let mutated = Array.tabulate<Nat8>(
          80,
          func(i) {
            if (i == 79) bs[i] ^ 0xff else bs[i];
          },
        );
        let prevP = parsedAt(F.H_4);
        let prevHash = Header.headerHashBlob(SHA, Header.hexToBlob(F.H_4));
        let r = Header.validateAgainst(
          mutated.toBlob(),
          5,
          prevP.bits,
          prevHash,
          0,
          FUTURE_NOW,
        );
        assert not isOk(r);
      },
    );

    test(
      "wrong prev_hash fails continuity",
      func() {
        let prevP = parsedAt(F.H_4);
        let bogusHash = Array.tabulate<Nat8>(32, func(_) = 0xaa).toBlob();
        let r = Header.validateAgainst(
          Header.hexToBlob(F.H_5),
          5,
          prevP.bits,
          bogusHash,
          0,
          FUTURE_NOW,
        );
        assert not isOk(r);
      },
    );

    test(
      "future-drift rejection",
      func() {
        let prevP = parsedAt(F.H_0);
        let prevHash = Header.headerHashBlob(SHA, Header.hexToBlob(F.H_0));
        // Block 1's timestamp is in 2009.  If "now" is in 2008 (well before
        // block 1's time + 2h drift window), future-drift must reject.
        let r = Header.validateAgainst(
          Header.hexToBlob(F.H_1),
          1,
          prevP.bits,
          prevHash,
          0, // mtp
          1_200_000_000, // nowSecs ~ 2008
        );
        assert not isOk(r);
      },
    );

    test(
      "MTP rejection (header time <= mtp)",
      func() {
        let prevP = parsedAt(F.H_4);
        let prevHash = Header.headerHashBlob(SHA, Header.hexToBlob(F.H_4));
        let h5 = parsedAt(F.H_5);
        let r = Header.validateAgainst(
          Header.hexToBlob(F.H_5),
          5,
          prevP.bits,
          prevHash,
          h5.time, // mtp == header.time -> rejected (must be strictly >)
          FUTURE_NOW,
        );
        assert not isOk(r);
      },
    );

    test(
      "version floors: BIP34, BIP66, BIP65 heights",
      func() {
        func ok(v : Nat32, h : Nat) : Bool = isOk(Header.checkVersion(v, h));
        // No floor before BIP34: version 1 (and even 0) is fine.
        assert ok(1, 1) and ok(0, Header.BIP34_HEIGHT - 1);
        assert not ok(1, Header.BIP34_HEIGHT) and ok(2, Header.BIP34_HEIGHT);
        assert not ok(2, Header.BIP66_HEIGHT) and ok(3, Header.BIP66_HEIGHT);
        assert not ok(3, Header.BIP65_HEIGHT) and ok(4, Header.BIP65_HEIGHT);
        assert Header.minVersion(Header.BIP66_HEIGHT - 1) == 2;
        assert Header.minVersion(Header.BIP65_HEIGHT - 1) == 3;
        // Version bits (BIP9: top bits 001) are positive and pass.
        assert ok(0x2000_0000, 900_000) and ok(0x3fff_e000, 900_000);
        // nVersion is a signed int32: the top bit set is negative.
        assert not ok(0x8000_0004, Header.BIP65_HEIGHT);
        assert not ok(0xffff_ffff, Header.BIP34_HEIGHT);
        assert ok(0x8000_0000, Header.BIP34_HEIGHT - 1);
        assert Header.checkVersion(1, Header.BIP65_HEIGHT) == #err("bad-version(0x00000001)");
      },
    );

    test(
      "validateParsed applies the version floor at the given height",
      func() {
        // A header that passes every other rule: a zero hash meets any
        // target, the bits are expected, the parent matches, and the time
        // is above mtp and not in the future.
        let prev = Array.tabulate<Nat8>(32, func(_) = 0x11).toBlob();
        let zero = Array.tabulate<Nat8>(32, func(_) = 0).toBlob();
        let p : Header.Parsed = {
          version = 1;
          prev_hash = prev;
          merkle = zero;
          time = 1_500_000_000;
          bits = 0x1d00ffff;
          nonce = 0;
        };
        func at(h : Nat) : Result.Result<(), Text> = Header.validateParsed(p, zero, h, 0x1d00ffff, prev, 0, FUTURE_NOW);
        assert isOk(at(Header.BIP34_HEIGHT - 1));
        assert at(Header.BIP34_HEIGHT) == #err("bad-version(0x00000001)");
        assert at(Header.BIP65_HEIGHT) == #err("bad-version(0x00000001)");
        assert isOk(Header.validateParsed({ p with version = 0x2000_0000 }, zero, Header.BIP65_HEIGHT, 0x1d00ffff, prev, 0, FUTURE_NOW));
      },
    );
  },
);
