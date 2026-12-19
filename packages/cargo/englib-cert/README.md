# englib-cert

Write [Englib](https://englib-community.github.io/Englib/) certificates from Rust and check them:
a certificate is JSON whose quantities are exact fractions, and the checker accepts it with a
theorem proved in Lean or says what is wrong. No dependencies.

```rust
use englib_cert::{check, json, q};

let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
                  "periods": [{"level": q!(90), "hours": q!(4)},
                              {"level": q!(95), "hours": q!(2)}]});
let result = check(&cert)?;              // result.ok, result.verdict, result.error
```

`check` runs the container image in `ENGLIB_IMAGE`, else the program in `ENGLIB_CHECK`, else
`ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the PATH: `cargo install englib-check`
puts the compiled checker there. Each certificate kind has its page in `docs/kinds/` of the
[repository](https://github.com/englib-community/Englib).

A proved certificate means the stated model and data meet the check of its kind, not that a real
object is safe: see DISCLAIMER.md in the repository.
