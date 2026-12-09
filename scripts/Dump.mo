// The check dump format shared by dump-checks.mo and dump-blocks.mo: one
// check per line, hex fields, the verdict last: Check.verify's, or 1 for a
// mined block's checks, which must all pass (see block-explorer's
// verifier/examples/crosscheck.rs). A line longer than
// 500 characters is split, each piece but the last ending in a backslash.

import Array "mo:core/Array";
import Debug "mo:core/Debug";
import Map "mo:core/Map";
import Nat "mo:core/Nat";
import Runtime "mo:core/Runtime";
import Text "mo:core/Text";

import Check "../src/Check";
import Header "../src/Header";

module {

  func hex(b : Blob) : Text = Header.bytesToHex(b);

  func join(parts : [Text]) : Text = if (parts.size() == 0) "-" else Text.join(parts.values(), ",");

  // The line without the verdict.
  public func line(c : Check.Check) : Text {
    switch c {
      case (#ecdsa e) "ecdsa " # hex(e.key) # " " # hex(e.sighash) # " " # hex(e.sig);
      case (#schnorr s) "schnorr " # hex(s.key) # " " # hex(s.sighash) # " " # hex(s.sig);
      case (#taptweak t) "taptweak " # hex(t.internal) # " " # hex(t.tweak) # " " # hex(t.output) # " " # (if (t.odd) "1" else "0");
      case (#multisig m) "multisig " # join(m.keys.map(hex)) # " " # join(m.sigs.map<Check.Signed, Text>(func s = hex(s.sighash) # ":" # hex(s.sig)));
    };
  };

  // Debug.print truncates at 512 characters under WASI: longer lines go
  // in pieces, each but the last ending in a backslash.
  func printLong(l : Text) {
    let chars = l.toArray();
    let n = chars.size();
    var i = 0;
    while (n - i : Nat > 500) {
      Debug.print(Text.fromArray(chars.sliceToArray(i, i + 500)) # "\\");
      i += 500;
    };
    Debug.print(Text.fromArray(chars.sliceToArray(i, n)));
  };

  // Prints checks with their verdicts, each distinct check once, counting.
  // With `verify` the verdict is Check.verify's. Without, it is 1, the
  // expectation for a mined block's checks (dump-blocks.mo), which the Rust
  // verifier's crosscheck checks; a check that fails there is examined, not
  // assumed to be a verifier bug (see dump-blocks.mo).
  public class Printer(verify : Bool) {
    var count = 0;
    var passing = 0;
    let seen = Map.empty<Text, Bool>();

    // Prints `c` unless an equal check was printed; returns its verdict.
    public func print(c : Check.Check) : Bool {
      let l = line(c);
      switch (seen.get(Text.compare, l)) {
        case (?ok) ok;
        case null {
          let ok = not verify or Check.verify(c);
          seen.add(Text.compare, l, ok);
          count += 1;
          if (ok) passing += 1;
          printLong(l # (if ok " 1" else " 0"));
          ok;
        };
      };
    };

    public func footer() = Debug.print(
      "# " # count.toText() # " checks" # (if verify ", " # passing.toText() # " passing" else ", not verified here")
    );
  };

  public func header(t : Text) = Debug.print("# " # t);

  public func fail(t : Text) : None = Runtime.trap(t);

};
