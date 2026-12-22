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

use englib::{check_all, json, Json};

/// A working day: (level in dBA, hours) pairs. An `f64` is read exactly as the decimal it
/// writes (`95.5` is 191/2); `q!(n, d)` gives a fraction such as 1/3 that has no decimal form.
fn noise_day(periods: &[(f64, f64)]) -> Json {
    let periods: Vec<Json> =
        periods.iter().map(|&(level, hours)| json!({"level": (level), "hours": (hours)})).collect();
    json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95", "periods": periods})
}

fn main() {
    let image = std::env::args().nth(1);
    let day = noise_day(&[(90.0, 4.0), (95.0, 2.0)]);
    let louder = noise_day(&[(90.0, 4.0), (96.0, 2.0)]);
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
