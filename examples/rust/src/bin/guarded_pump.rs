//! A small neural network watches a pump. It was proved once, with Python, that inside the ranges
//! flow 0 to 1 and vibration 0 to 0.3 it never raises the alarm; the proof is stored in
//! `../stored-proofs/pump.json`. This program guards the network with it: a call outside these
//! ranges is refused, because nothing is proved there. See docs/other-languages.md.
//!
//!   cargo run -q --bin guarded_pump
//!
//! The proof is about this network with each product and each sum rounded to `f32`, which is what
//! Rust does; `f32::mul_add` rounds once for both, and would need another proof. That the network
//! is an accurate model of the pump is another question. See DISCLAIMER.md.

#[path = "../englib.rs"]
mod englib;

use englib::{Error, Mode, Proof};

/// The outputs `(normal, alarm)`: the greater one wins.
fn network(flow: f32, vibration: f32) -> (f32, f32) {
    let a = (2.0 * flow - vibration + 0.5).max(0.0);
    let b = (-flow + 3.0 * vibration - 0.25).max(0.0);
    (-a + 0.5 * b + 3.5, a + 2.0 * b - 2.0)
}

fn main() -> Result<(), Error> {
    // Mode::Stored trusts the files; Proof::load runs the checker on them once.
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../stored-proofs/pump.json");
    let pump = Proof::load_with(path, Mode::Stored)?.with_inputs(["flow", "vibration"])?;
    let answer = pump.guard(|(flow, vibration)| network(flow, vibration));

    let (normal, alarm) = answer((0.5, 0.2))?;
    println!("{}: {normal} > {alarm}", pump.claim());
    assert!(normal > alarm);

    match answer((0.5, 0.4)) {
        Err(refused @ Error::OutsideProof { .. }) => println!("{refused}"),
        other => panic!("the call outside was not refused: {other:?}"),
    }
    Ok(())
}
