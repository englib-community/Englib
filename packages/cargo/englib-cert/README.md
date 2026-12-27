# englib-cert

Write [Englib](https://englib-community.github.io/Englib/) certificates from Rust and check them:
a certificate is JSON whose quantities are exact fractions, and the checker accepts it with a
theorem proved in Lean or says what is wrong. No dependencies.

```rust
use englib_cert::{json, q, require};

let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
                  "periods": [{"level": 90, "hours": 4},
                              {"level": 94.5, "hours": q!(5, 3)}]});
let result = require(&cert)?;            // Err(Error::NotProven { .. }) unless it is proved
println!("{}", result.verdict);          // complies
```

`check(&cert)?` gives the answer instead, also when it is no: `ok`, `verdict` and `error`.

A proof about a function on ranges of its inputs, made once with Python and stored in a file, guards
each call:

```rust
use englib_cert::Proof;

let pump = Proof::load("englib_proofs/pump.json")?.with_inputs(["flow", "vibration"])?;
let answer = pump.guard(|(flow, vibration): (f32, f32)| network(flow, vibration));
let y = answer((0.5, 0.2))?;             // or Err(Error::OutsideProof { .. })
```

In `cargo test`, `require_proofs("englib_proofs").unwrap()` proves every stored proof of a folder
again. A program in service sets `ENGLIB_MODE=stored`, and then needs no checker.
[Other languages](https://englib-community.github.io/Englib/other-languages.html) tells the whole
story.

`check` runs the container image in `ENGLIB_IMAGE`, else the program in `ENGLIB_CHECK`, else
`ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the PATH: `cargo install englib-check`
puts the compiled checker there. Each certificate kind has its page in `docs/kinds/` of the
[repository](https://github.com/englib-community/Englib).

A proved certificate means the stated model and data meet the check of its kind, not that a real
object is safe: see DISCLAIMER.md in the repository.
