// Benchmarks for Base58 (src/Base58).
//
// Rows are operations; columns are the payload: a P2PKH address's 25 bytes
// (prefix, key hash, checksum) and an extended key's 82. encodeCheck adds
// the checksum's double SHA-256 to encode.

import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Bench "mo:bench-helper";

import Base58 "../src/Base58";

module {
  public func init() : Bench.V1 {
    let schema : Bench.Schema = {
      name = "Base58";
      description = "encode, encodeCheck and decode of a 25-byte and an 82-byte payload";
      rows = ["encode", "encodeCheck", "decode"];
      cols = ["25 bytes", "82 bytes"];
    };

    let payloads : [Blob] = Array.tabulate<Blob>(2, func(c) = Array.tabulate<Nat8>(if (c == 0) 25 else 82, func(i) = ((i * 91 + 7) % 256).toNat8()).toBlob());
    let texts : [Text] = Array.tabulate<Text>(2, func(c) = Base58.encode(payloads[c]));

    Bench.V1(
      schema,
      func(ri : Nat, ci : Nat) {
        switch ri {
          case 0 ignore Base58.encode(payloads[ci]);
          case 1 ignore Base58.encodeCheck(payloads[ci]);
          case _ ignore Base58.decode(texts[ci]);
        };
      },
    );
  };
};
