//! Write Englib certificates from Rust and check them; no dependencies.
//!
//! ```no_run
//! use englib_cert::{check, json, q};
//! let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
//!                   "periods": [{"level": q!(90), "hours": q!(4)},
//!                               {"level": q!(95), "hours": q!(2)}]});
//! let result = check(&cert).unwrap();     // result.ok, result.verdict, result.error
//! ```
//!
//! Quantities are exact fractions: `q!(n, d)` is n/d, there is no conversion from `f64`.
//! [`check`] runs the container image in `ENGLIB_IMAGE`, else the program in `ENGLIB_CHECK`,
//! else `ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the PATH (`cargo install
//! englib-check`). The module [`englib`] says more.
//!
//! A proved certificate means the stated model and data meet the check of its kind, not that a
//! real object is safe. See DISCLAIMER.md in the repository.

pub mod englib;

pub use englib::{check, check_all, frac, CheckResult, Json};
