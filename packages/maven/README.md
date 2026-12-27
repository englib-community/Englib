# Englib for Java

Two artifacts on Maven Central, for Java 17 or later, without other dependencies:

- `io.github.englib-community:englib-cert`: write certificates, check them, and guard functions with
  stored proofs (`englib.Englib`);
- `io.github.englib-community:englib-check`: the checker. Add it once more with the classifier of
  your platform: `linux-x86_64`, `linux-aarch64`, `macos-arm64` or `windows-x86_64`.

```xml
<dependency>
  <groupId>io.github.englib-community</groupId>
  <artifactId>englib-cert</artifactId>
  <version>X.Y.Z</version>
</dependency>
```

`require` checks a certificate and throws unless it is proved:

```java
import static englib.Englib.*;

var day = obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95",
              "periods", arr(obj("level", 90, "hours", 4), obj("level", 94.5, "hours", q(5, 3))));
Result r = require(day);                     // or throws NotProvenException
System.out.println(r.verdict());             // complies
```

A proof about a function on ranges of its inputs, made once with Python and stored in a file, guards
each call. The inputs are the components of a record, found by their names:

```java
record Operating(float flow, float vibration) {}

Proof pump = Proof.load(Path.of("englib_proofs/pump.json"));
Function<Operating, Answer> answer = pump.guard(Operating.class, network::run);
answer.apply(new Operating(0.5f, 0.2f));     // or throws OutsideProofException
```

In a test, `requireProofs(Path.of("englib_proofs"))` proves every stored proof of a folder again, with
JUnit or without. A program in service sets `ENGLIB_MODE=stored`, and then needs no checker.
[Other languages](https://englib-community.github.io/Englib/other-languages.html) tells the whole
story.

`build.py` makes the bundle of a release; `.github/workflows/maven.yml` runs it.

A proved certificate means the stated model and data meet the check of its kind, not that a real
object is safe: see DISCLAIMER.md in the repository.
