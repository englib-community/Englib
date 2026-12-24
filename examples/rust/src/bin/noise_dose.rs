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
//!
//! It then tries the arrays in NumPy files: `arrays_in_files` writes `explicit_step_rust.json`
//! and `lyapunov_npy_rust.json` here, with their arrays in `arrays/`, and a copy whose file does
//! not match its SHA-256, which the checker must refuse.

#[path = "../englib.rs"]
mod englib;

use englib::{array_file, check_all, check_files, int_array_file, json, q, sha256_hex, Json};
use std::path::Path;

/// A working day: (level in dBA, hours) pairs. An `f64` is read exactly as the decimal it
/// writes (`95.5` is 191/2); `q!(n, d)` gives a fraction such as 1/3 that has no decimal form.
fn noise_day(periods: &[(f64, f64)]) -> Json {
    let periods: Vec<Json> =
        periods.iter().map(|&(level, hours)| json!({"level": (level), "hours": (hours)})).collect();
    json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95", "periods": periods})
}

/// Arrays in NumPy files (`array_file`, `int_array_file`, `check_files` of englib.rs). Whether
/// `sha256_hex` gives the published SHA-256 of "" and of "abc", and the checker proves both
/// certificates and refuses the one whose array file does not match its hash.
fn arrays_in_files(image: Option<&str>) -> Result<bool, String> {
    if sha256_hex(b"") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        || sha256_hex(b"abc")
            != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    {
        println!("SHA-256 differs from its known values");
        return Ok(false);
    }
    let dir = Path::new(".");
    // explicit-step: a chain of 4 unit masses joined and held at both ends by unit springs; the
    // upper triangle of its stiffness matrix as (row, column, value) triplets. Each row of |K|
    // adds up to at most 4, so the row bound proves any step below 1; the step is 1/2.
    let mass = array_file(dir, "arrays/explicit_step_mass.npy", &[1.0; 4], &[])?;
    let rows = int_array_file(dir, "arrays/explicit_step_rows.npy", &[0, 0, 1, 1, 2, 2, 3], &[])?;
    let cols = int_array_file(dir, "arrays/explicit_step_cols.npy", &[0, 1, 1, 2, 2, 3, 3], &[])?;
    let values = [2.0, -1.0, 2.0, -1.0, 2.0, -1.0, 2.0];
    let values = array_file(dir, "arrays/explicit_step_values.npy", &values, &[])?;
    let stiffness = json!({"rows": (rows), "cols": (cols), "values": (values)});
    let step = json!({"kind": "explicit-step", "step": 0.5, "mass": (mass),
                      "stiffness": (stiffness.clone())});
    // A copy whose masses are in another file, given with the SHA-256 of the first one.
    array_file(dir, "arrays/explicit_step_mass_tampered.npy", &[1.0, 1.0, 1.0, 0.25], &[])?;
    let original = std::fs::read(dir.join("arrays/explicit_step_mass.npy"))
        .map_err(|e| e.to_string())?;
    let tampered = json!({"kind": "explicit-step", "step": 0.5,
                          "mass": {"file": "arrays/explicit_step_mass_tampered.npy",
                                   "sha256": (sha256_hex(&original))},
                          "stiffness": (stiffness)});
    // dlti-lyapunov: the matrix A of the closed loop of main.rs (lyapunov_rust.json) in a 2 x 2
    // file; its entries are dyadic fractions, which an f64 holds exactly.
    let a = array_file(dir, "arrays/lyapunov_A.npy", &[0.875, 0.5625, -0.25, 0.125], &[2, 2])?;
    let lyapunov = json!({"kind": "dlti-lyapunov", "A": (a),
                          "P": [[q!(281, 108), q!(85, 72)], [q!(85, 72), q!(97, 48)]],
                          "epsilon": q!(1, 2), "rho": q!(1781, 1997),
                          "L1": [[1, 0], [q!(255, 454), 1]], "D1": [q!(227, 108), q!(4673, 5448)],
                          "L2": [[1, 0], [q!(-51, 287), 1]],
                          "D2": [q!(1435, 1997), q!(869717, 1146278)]});
    let names = ["explicit_step_rust.json", "lyapunov_npy_rust.json",
                 "explicit_step_rust_tampered.json"];
    for (name, cert) in names.iter().zip([&step, &lyapunov, &tampered]) {
        std::fs::write(dir.join(name), cert.dump() + "\n").map_err(|e| e.to_string())?;
    }
    let results = check_files(dir, &names, image)?;
    for (name, r) in names.iter().zip(&results) {
        println!("{} {name} {}", if r.ok { "PROVED " } else { "REFUSED" }, r.error);
    }
    Ok(results[0].ok && results[1].ok && !results[2].ok)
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
    let arrays = arrays_in_files(image.as_deref()).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(2)
    });
    // the louder day must be refused
    std::process::exit(if results[0].ok && !results[1].ok && arrays { 0 } else { 1 });
}
