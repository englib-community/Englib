//! What `englib.rs` does without a checker. One test only, because it changes the environment.

#[path = "../src/englib.rs"]
mod englib;

use englib::{check, json, require, Error, Proof};

#[test]
fn checker_missing() {
    let pump = concat!(env!("CARGO_MANIFEST_DIR"), "/../stored-proofs/pump.json");
    std::env::remove_var("ENGLIB_IMAGE");
    std::env::remove_var("ENGLIB_MODE");
    std::env::set_var("ENGLIB_CHECK", "/nowhere/englib-check");
    let cert = json!({"kind": "noise-dose"});
    assert!(matches!(require(&cert), Err(Error::CheckerMissing(_))));
    assert!(check(&cert).unwrap_err().contains("ENGLIB_CHECK"));
    // Without a mode the checker is asked; a program in service says "stored".
    assert!(matches!(Proof::load(pump), Err(Error::CheckerMissing(_))));
    std::env::set_var("ENGLIB_MODE", "stored");
    assert!(Proof::load(pump).is_ok());
    std::env::set_var("ENGLIB_MODE", "trust");
    assert!(matches!(Proof::load(pump), Err(Error::Misuse(_))));
}
