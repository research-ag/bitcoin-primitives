// SHA-1 (FIPS 180-4), for the script opcode OP_SHA1 only. Not for new
// uses: SHA-1 isn't collision resistant.

import Nat "mo:core/Nat";
import Nat8 "mo:core/Nat8";
import Nat32 "mo:core/Nat32";
import Nat64 "mo:core/Nat64";
import VarArray "mo:core/VarArray";

module {

  public func hash(data : Blob) : Blob {
    var h0 : Nat32 = 0x67452301;
    var h1 : Nat32 = 0xefcdab89;
    var h2 : Nat32 = 0x98badcfe;
    var h3 : Nat32 = 0x10325476;
    var h4 : Nat32 = 0xc3d2e1f0;

    let len = data.size();
    // Padded length: a 0x80 byte, zeros, the 64-bit bit length.
    let total = ((len + 9 + 63) / 64) * 64;
    let bitLen : Nat64 = len.toNat64() * 8;
    func byteAt(i : Nat) : Nat32 {
      if (i < len) data[i].toNat32() else if (i == len) 0x80 else if (i + 8 >= total) {
        ((bitLen >> (8 * (total - 1 - i : Nat)).toNat64()) & 0xff).toNat32();
      } else 0;
    };

    let w = VarArray.repeat<Nat32>(0, 80);
    var block = 0;
    while (block < total) {
      var t = 0;
      while (t < 16) {
        let i = block + 4 * t;
        w[t] := byteAt(i) << 24 | byteAt(i + 1) << 16 | byteAt(i + 2) << 8 | byteAt(i + 3);
        t += 1;
      };
      while (t < 80) {
        w[t] := (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]) <<> 1;
        t += 1;
      };
      var a = h0;
      var b = h1;
      var c = h2;
      var d = h3;
      var e = h4;
      t := 0;
      while (t < 80) {
        let (f, k) : (Nat32, Nat32) = if (t < 20) {
          ((b & c) | (^b & d), 0x5a827999);
        } else if (t < 40) {
          (b ^ c ^ d, 0x6ed9eba1);
        } else if (t < 60) {
          ((b & c) | (b & d) | (c & d), 0x8f1bbcdc);
        } else {
          (b ^ c ^ d, 0xca62c1d6);
        };
        let temp = (a <<> 5) +% f +% e +% k +% w[t];
        e := d;
        d := c;
        c := b <<> 30;
        b := a;
        a := temp;
        t += 1;
      };
      h0 +%= a;
      h1 +%= b;
      h2 +%= c;
      h3 +%= d;
      h4 +%= e;
      block += 64;
    };

    let out = VarArray.repeat<Nat8>(0, 20);
    let hs = [h0, h1, h2, h3, h4];
    var j = 0;
    while (j < 5) {
      let x = hs[j];
      out[4 * j] := (x >> 24).toNat8();
      out[4 * j + 1] := ((x >> 16) & 0xff).toNat8();
      out[4 * j + 2] := ((x >> 8) & 0xff).toNat8();
      out[4 * j + 3] := (x & 0xff).toNat8();
      j += 1;
    };
    out.toBlob();
  };

};
