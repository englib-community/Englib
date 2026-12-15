//! A compliance certificate from Rust with englib.rs: a day of occupational noise under US law
//! 29 CFR 1910.95, Table G-16 (the rule is in Englib, cited by clause; the country is a
//! parameter). The same certificate as python/englib_cert's noise_dose_certificate.
//!
//!   cargo run -q --bin noise_dose [IMAGE]
//!
//! The checker is the container image IMAGE (for example
//! ghcr.io/englib-community/englib-check:0.8.0) or ENGLIB_IMAGE, else ENGLIB_CHECK,
//! ENGLIB_HOME/scripts/englib-check or englib-check on the PATH (see englib.rs).
//!
//! "complies" means the hours and levels given meet the table as transcribed (not yet reviewed
//! by a lawyer); it says nothing about the real exposure of a worker. See DISCLAIMER.md.

#[path = "../englib.rs"]
mod englib;

use englib::{check_all, json, q, Json};

/// A working day: (level in dBA, hours) pairs.
fn noise_day(periods: &[(i64, i64)]) -> Json {
    let periods: Vec<Json> =
        periods.iter().map(|&(level, hours)| json!({"level": q!(level), "hours": q!(hours)})).collect();
    json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95", "periods": periods})
}

fn main() {
    let image = std::env::args().nth(1);
    let day = noise_day(&[(90, 4), (95, 2)]);
    let louder = noise_day(&[(90, 4), (96, 2)]);
    println!("{}", day.dump());
    let results = check_all(&[day, louder], image.as_deref()).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(2)
    });
    for r in &results {
        println!("{} {} {}", if r.ok { "PROVED " } else { "REFUSED" }, r.verdict, r.error);
    }
    // the louder day must be refused
    std::process::exit(if results[0].ok && !results[1].ok { 0 } else { 1 });
}
