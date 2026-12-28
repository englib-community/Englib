# Other languages

You prove a claim once, on your machine. Then your program, in any of the languages below, runs the
function only where the claim is proved. The program does not need Python. In service it does not need
the checker either. The guards on this page need release 0.9.5 or later.

![Prove once, then guard each call](figures/guard.svg)

The example is a small neural network that watches a pump. It reads the flow and the vibration, and
says "normal" or "alarm": the greater output wins. The claim is that inside the usual ranges it never
raises a false alarm. The numbers are invented.

[C++](#c) · [Rust](#rust) · [Java](#java) · [TypeScript and JavaScript](#typescript-and-javascript) ·
[Fortran](#fortran) · [MATLAB and Octave](#matlab-and-octave)

## Prepare the proof once

The search for a proof is in Python (`pip install "englib-cert[numpy,check]"`):

```python
import englib

layers = [([[2, -1], [-1, 3]], [0.5, -0.25]),       # weights and bias; a ReLU between the layers
          ([[-1, 0.5], [1, 2]], [3.5, -2])]
monitor = englib.network(layers, inputs=["flow", "vibration"], outputs=["normal", "alarm"],
                         format="binary32")

@englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm, name="pump")
def answer(flow, vibration):
    return monitor(flow, vibration)

answer.prove()
```

This writes two files in the folder `englib_proofs`: `pump.json`, which is the stored proof, and its
certificate, which the checker can check again anywhere. Commit both with your program.
[Daily usage](daily-usage.md) says more about this step, which also works for a design formula.

## What your program must compute

The proof is about one network and one way to calculate it. Englib cannot see the function that you
guard, so this part is yours:

- **the same weights**, in the number format of the proof. Here this is `binary32`, called `float` in
  C++ and Java and `f32` in Rust;
- **each product rounded once, and each sum rounded once.** The order of the sums does not matter. But some
  compilers join a product and a sum into one operation with one rounding (a "fused multiply-add"). The
  result is then not the one that was proved. GCC does this by default when the processor has the
  operation, for example with `-march=native`. **Compile with `-ffp-contract=off`.** Do not use
  `-ffast-math` or `-Ofast`: they change the calculation in more ways, and turn tiny numbers into 0.

If a library fuses every product, you need another proof: a certificate with `"products": "exact"`
([the option](kinds/net-graph-float-bounds.md)). What a proof assumes is written in the stored
proof, and each language below gives it as `evidence`. Read it once.

For a design formula, `arithmetic` is `real`: the proof is about exact numbers, and the rounding of your
program is not covered.

## What happens at a call

| The call | What you get |
|---|---|
| every input is in its range, ends included | the function runs |
| an input is outside, or is not a number (NaN) | the function does not run, and the call fails with `OutsideProof` |

The comparison is exact. A number is compared **as the function reads it**: a `double` that is given
to a function of `float` is rounded first.

Five things can go wrong, and they are never mixed up. Each language has its own form of these names:

| Failure | Meaning |
|---|---|
| `NotProven` | the checker refused a certificate, and the claim may still be true; or the certificate proves bad news (below) |
| `OutsideProof` | nothing is proved for this call |
| `StaleProof` | the stored proof is missing, damaged, edited, or not the one that you expected |
| `CheckerMissing` | the checker is not installed or gave no clear answer; nothing was decided |
| a mistake in the program | a wrong number of inputs, or wrong names |

The call that checks any certificate (`require`, or `assertProved` in TypeScript) also fails with
`NotProven` when the certificate is right but proves bad news, for example that a structure is a
`mechanism`, unless you state this verdict as the one you expect. All verdicts, and why seven of them are
bad news, are in [`docs/verdicts.json`](verdicts.json).

## On your machine, in tests, in service

When a program loads a stored proof, it first checks that the file agrees with its certificate. Then it
runs the checker on the certificate, once. This is the mode `check`, and the default.

A program in service sets `ENGLIB_MODE=stored`, or gives this mode when it loads the proof. The checker
does not run then, and **the files are trusted**. So let your tests run in the mode `check`: for all languages but
Fortran there is one call for a whole folder.

No reader here compares the network and the claim of a stored proof with those of its certificate. The
Python reader does. [Stored proofs](stored-proofs.md) describes the file and every check.

## C++

One header for C++17, [`englib.hpp`](../examples/cpp/englib.hpp), or the
[CMake package](../packages/cmake/README.md):

```cpp
#include "englib.hpp"

struct Answer { float normal, alarm; };
Answer network(float flow, float vibration);                    // your function

const englib::Proof pump = englib::load_proof("englib_proofs/pump.json");
const auto answer = pump.guard({"flow", "vibration"}, network);

Answer y = answer(0.5f, 0.2f);                                  // as before
answer(0.5f, 0.4f);                                             // throws englib::OutsideProof
```

```text
vibration = 0.4000000059604645 is outside the proved range, 0 to 0.30000001192092896: nothing is proved for this call (pump)
```

(0.4 has no exact `float`; the message shows the number that the function would have read.)

The names are compared with those of the proof, so two swapped parameters are noticed. The function can
also be a lambda or a `std::function`, and an input can be a `std::vector`, a `std::array` or any other
list. `pump.covers(flow, vibration)` answers with a `bool` in place of an exception.

In a test: `englib::require_proofs("englib_proofs")`, or `englib_test_proofs(englib_proofs)` in CMake.
To check any certificate: `englib::require(certificate)`, which throws `englib::NotProven`.

The whole program: [`guarded_pump.cpp`](../examples/cpp/guarded_pump.cpp).

## Rust

The crate `englib-cert`, without dependencies:

```rust
use englib_cert::{Error, Proof};

fn run() -> Result<(), Error> {
    let pump = Proof::load("englib_proofs/pump.json")?.with_inputs(["flow", "vibration"])?;
    let answer = pump.guard(|(flow, vibration): (f32, f32)| network(flow, vibration));

    let (normal, alarm) = answer((0.5, 0.2))?;          // as before
    let refused = answer((0.5, 0.4));                   // Err(Error::OutsideProof { .. })
    Ok(())
}
```

An input is a number, a tuple, an array, a slice or a `Vec`. For your own type, write the trait `Inputs`.
`pump.call(&samples[..], |x| model.run(x))?` is one guarded call, for a function that borrows its inputs.
Rust never joins a product and a sum by itself; `f32::mul_add` does.

In `cargo test`: `require_proofs("englib_proofs").unwrap()`. To check any certificate: `require(&cert)?`.

The whole program: [`guarded_pump.rs`](../examples/rust/src/bin/guarded_pump.rs).

## Java

`io.github.englib-community:englib-cert` on Maven Central, for Java 17 or later
([how to add it](../packages/maven/README.md)). The inputs are a record, and are found by their names:

```java
import static englib.Englib.*;

record Operating(float flow, float vibration) {}

Proof pump = Proof.load(Path.of("englib_proofs/pump.json"));
Function<Operating, Answer> answer = pump.guard(Operating.class, network::run);

Answer y = answer.apply(new Operating(0.5f, 0.2f));     // as before
answer.apply(new Operating(0.5f, 0.4f));                // throws OutsideProofException
```

The result is an ordinary `Function`, for `stream.map(answer)` for example, and `pump::covers` filters a
stream of records. There are also guards for functions of one or two `double`, and of an array. Java never
joins a product and a sum by itself; `Math.fma` does.

In a test, with JUnit or without: `requireProofs(Path.of("englib_proofs"))`. To check any certificate:
`require(certificate)`, which throws `NotProvenException`.

The whole program: [`GuardedPump.java`](../examples/java/GuardedPump.java).

## TypeScript and JavaScript

The package `@englib/cert`, for Node.js 18 or later:

```ts
import { loadProof } from "@englib/cert";

const pump = loadProof("englib_proofs/pump.json", { inputs: ["flow", "vibration"] });
const answer = pump.guard(({ flow, vibration }) => network(flow, vibration), { float32: true });

const y = answer({ flow: 0.5, vibration: 0.2 });        // as before
answer({ flow: 0.5, vibration: 0.4 });                  // throws OutsideProofError
```

The names in `inputs` are compared with those of the proof, and give the function its type: the editor
completes them, and a misspelt one does not compile. A function of an array or of a `Float32Array` works too.

JavaScript computes with doubles. `float32: true` rounds the inputs to `binary32`. **Inside your function,
write `Math.fround` around each product and each sum**, as in the example; a library that computes in
`binary32` does this for you. Or ask for the proof with `format="binary64"`: then none of this is needed.

In `node:test`: `assertProofs("englib_proofs")`. To check any certificate: `assertProved(certificate)`,
which throws `NotProvenError`. (The name `require` already has a meaning in JavaScript.)

The whole program: [`guarded_pump.ts`](../examples/typescript/guarded_pump.ts).

## Fortran

One module, [`englib.f90`](../examples/fortran/englib.f90), without dependencies: copy it, or use fpm ([`packages/fpm`](../packages/fpm/README.md)) or CMake:

```fortran
use englib
type(proof) :: pump

call pump%load("englib_proofs/pump.json")

call pump%require([flow, vibration])    ! stops the program if this call is not covered
y = network(flow, vibration)
```

```text
ERROR STOP englib: vibration = 0.4 is outside the proved range, 0 to 0.30000001192092896: nothing is proved for this call (pump)
```

To go on instead of stopping, ask for the status, as with `allocate`:

```fortran
call pump%require([flow, vibration], stat, message)
if (stat == englib_outside_proof) y = fallback(flow, vibration)
```

`pump%covers(x)` is `.true.` or `.false.`; both take real32 and real64, and a matrix with one call in each
column. Give the numbers in the kind that your function reads. NaN is refused also with `-Ofast`.
`pump%load(file, inputs=["flow     ", "vibration"])` notices when your program has the inputs in another
order.

Any certificate, written with exact numbers, is checked in one line:

```fortran
call require(obj([kv("kind", "noise-dose"), kv("country", "US"), kv("law", "29-cfr-1910-95"), &
                  kv("periods", arr([obj([kv("level", q(90)), kv("hours", q(4))]), &
                                     obj([kv("level", q(95)), kv("hours", q(2))])]))]))
```

`call require("results/beam.cert.json")` does it for a file. `stat` is `englib_ok`, `englib_not_proven`,
`englib_outside_proof`, `englib_stale_proof`, `englib_checker_missing` or `englib_invalid_input`. Tested
with gfortran 13.3; the module runs the checker with POSIX commands, so on Linux and macOS.

## MATLAB and Octave

Add the folder `matlab` of the repository to the path (`addpath`), and install the checker
(`pip install englib-check`):

```matlab
pump = englib.loadProof('englib_proofs/pump.json')      % shows the claim and the ranges
answer = pump.guard(@network);                          % your function of flow and vibration

[normal, alarm] = answer(0.5, 0.2);     % runs network(0.5, 0.2)
answer(0.5, 0.4);                       % error englib:OutsideProof
```

```text
vibration = 0.4 is outside the proved range, 0 to 0.30000001192092896: nothing is proved for this call ("pump")
```

`answer` is an ordinary function handle: it takes arrays, and gives all outputs. This proof is about
single precision, so the guard rounds the inputs to `single` first, and `network` computes in single. NaN
is never inside. `T(pump.covers(T), :)` keeps the rows of a table that are covered (tables only in
MATLAB; elsewhere `pump.covers(flow, vibration)` takes arrays).

Any certificate is checked in one line. Nothing happens if it is proved:

```matlab
day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
             'periods', struct('level', {90 95}, 'hours', {4 2}));
englib.require(day)
```

As a test, `englib.require('englib_proofs')` lets the checker prove all stored proofs of a folder again.
In MATLAB it is a line in a test function of matlab.unittest
([`proofsTest.m`](../examples/matlab/proofsTest.m)); in Octave, a line in a script.

| Error identifier | Meaning |
|---|---|
| `englib:NotProven` | the checker refused; the claim may still be true |
| `englib:Disproved` | the claim is false, with inputs that break it (`englib.within`) |
| `englib:OutsideProof` | this call is not covered |
| `englib:StaleProof` | the stored proof is missing, damaged or edited |
| `englib:CheckerMissing` | no checker, or no clear answer: nothing is decided |
| `englib:InvalidInput` | the call itself is wrong; the message says what to write |

`help englib.require` and `help englib.loadProof` say more. These functions need the checker and no
Python; the checks of ordinary results ([daily usage](daily-usage.md#matlab-and-octave)) need Python too.
They are written for MATLAB R2016b or later, and tested in MATLAB R2021a, R2023b (Linux and Windows) and
R2026b (Windows), and in Octave 8.4.
