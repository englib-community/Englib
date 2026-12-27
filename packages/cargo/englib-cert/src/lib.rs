//! Write Englib certificates from Rust and check them; no dependencies.
//!
//! ```no_run
//! use englib_cert::{check, json, q};
//! let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
//!                   "periods": [{"level": 90, "hours": 4},
//!                               {"level": 94.5, "hours": q!(5, 3)}]});
//! let result = check(&cert).unwrap();     // result.ok, result.verdict, result.error
//! ```
//!
//! [`require`] does the same and is an [`Error`] unless the certificate is proved:
//!
//! ```no_run
//! # use englib_cert::{json, require, Error};
//! # fn main() -> Result<(), Error> {
//! # let cert = json!({});
//! require(&cert)?;
//! # Ok(()) }
//! ```
//!
//! A proof about a function, stored in a file, guards each call ([`Proof`]). The proof is made
//! once, with Python; the guarded function then runs only inside the proved ranges:
//!
//! ```no_run
//! use englib_cert::{Error, Proof};
//! # fn network(flow: f32, vibration: f32) -> f32 { flow + vibration }
//! # fn main() -> Result<(), Error> {
//! let pump = Proof::load("englib_proofs/pump.json")?.with_inputs(["flow", "vibration"])?;
//! let answer = pump.guard(|(flow, vibration)| network(flow, vibration));
//! let y = answer((0.5, 0.2))?;            // or Err(Error::OutsideProof { .. })
//! # Ok(()) }
//! ```
//!
//! The checker reads every number exactly: an integer as it is, an `f64` as the decimal written
//! for it (`0.1` is 1/10), and `q!(n, d)` as the fraction n/d, written `"n/d"`.
//! [`check`] runs the container image in `ENGLIB_IMAGE`, else the program in `ENGLIB_CHECK`,
//! else `ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the PATH (`cargo install
//! englib-check`). The module [`englib`] says more.
//!
//! A proved certificate means the stated model and data meet the check of its kind, not that a
//! real object is safe. See DISCLAIMER.md in the repository.

pub mod englib;

pub use englib::{
    array_file, check, check_all, check_files, frac, int_array_file, require, require_file,
    require_file_verdict, require_proofs, require_verdict, sha256_hex, CheckResult, Error, Input, Inputs, Json, Mode, Proof, Range,
};
