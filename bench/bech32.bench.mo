// Benchmarks for Bech32 (src/Bech32) and the address codecs (src/Address).
// Columns: P2WPKH (20-byte v0), P2WSH (32-byte v0), P2TR (32-byte v1,
// Bech32m), and P2PKH (Base58Check) for comparison.
import Array "mo:core/Array";
import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Bench "mo:bench-helper";
import Address "../src/Address";
import Bech32 "../src/Bech32";
module {
  public func init() : Bench.V1 {
    let schema : Bench.Schema = {
      name = "Bech32";
      description = "address encode and decode by output type";
      rows = ["Address.fromScript", "Address.toScript", "Bech32.encodeSegwit", "Bech32.decodeSegwit"];
      cols = ["P2WPKH", "P2WSH", "P2TR", "P2PKH"];
    };
    func bytes(n : Nat, seed : Nat) : [Nat8] = Array.tabulate<Nat8>(n, func(i) = ((i * 91 + seed) % 256).toNat8());
    let h20 = bytes(20, 7);
    let h32 = bytes(32, 11);
    let scripts : [Blob] = [
      Array.concat<Nat8>([0x00, 0x14], h20).toBlob(),
      Array.concat<Nat8>([0x00, 0x20], h32).toBlob(),
      Array.concat<Nat8>([0x51, 0x20], h32).toBlob(),
      Array.concat<Nat8>(Array.concat<Nat8>([0x76, 0xa9, 0x14], h20), [0x88, 0xac]).toBlob(),
    ];
    let versions : [Nat8] = [0, 0, 1, 0];
    let programs : [Blob] = [h20.toBlob(), h32.toBlob(), h32.toBlob(), h20.toBlob()];
    let texts : [Text] = Array.tabulate<Text>(4, func(c) = switch (Address.fromScript(Address.MAINNET, scripts[c])) { case (?t) t; case null "" });
    Bench.V1(schema, func(ri : Nat, ci : Nat) {
      switch ri {
        case 0 ignore Address.fromScript(Address.MAINNET, scripts[ci]);
        case 1 ignore Address.toScript(Address.MAINNET, texts[ci]);
        case 2 if (ci < 3) ignore Bech32.encodeSegwit("bc", versions[ci], programs[ci]);
        case _ if (ci < 3) ignore Bech32.decodeSegwit("bc", texts[ci]);
      };
    });
  };
};
