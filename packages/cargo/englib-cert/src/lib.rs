//! Write Englib certificates from Rust and check them; no dependencies.
//!
//! ```no_run
//! use englib_cert::{check, json, q};
//! let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
//!                   "periods": [{"level": 90, "hours": 4},
//!                               {"level": 95.5, "hours": q!(5, 3)}]});
//! let result = check(&cert).unwrap();     // result.ok, result.verdict, result.error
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
    array_file, check, check_all, check_files, frac, int_array_file, sha256_hex, CheckResult, Json,
};
