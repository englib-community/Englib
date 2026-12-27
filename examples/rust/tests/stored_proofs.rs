//! Tests of `require` and of the stored proofs of `englib.rs`: every case of
//! `../stored-proofs/cases.json`, and the guard with several types.
//!
//!   cargo test        (needs the checker, see englib.rs)

#[path = "../src/englib.rs"]
mod englib;

use englib::{
    json, require, require_file, require_file_verdict, require_proofs, require_verdict, Error, Input,
    Inputs, Json, Mode, Proof,
};
use std::path::{Path, PathBuf};

fn samples() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../stored-proofs") }

fn stored(file: &str) -> Proof { Proof::load_with(samples().join(file), Mode::Stored).unwrap() }

/// The cases, from the lines of the file: it has one field a line, always in the same order.
#[test]
fn cases() {
    let text = std::fs::read_to_string(samples().join("cases.json")).unwrap();
    let (mut passed, mut optional) = (0, 0);
    for case in text.split("\n {").skip(1) {
        let field = |part: &str, key: &str| -> Option<String> {
            let rest = part.split_once(&format!("\"{key}\": "))?.1;
            Some(rest.split(['\n', ',']).next()?.trim_matches('"').to_string())
        };
        if field(case, "optional").is_some() { optional += 1; continue; } // network and clauses
        let file = field(case, "file").unwrap();
        let read = Proof::load_with(samples().join(&file), Mode::Stored).and_then(|p| {
            match field(case, "subject") { Some(s) => p.with_subject(&s), None => Ok(p) }
        });
        if field(case, "read").unwrap() == "false" {
            assert!(matches!(read, Err(Error::StaleProof { .. })), "{file}: {read:?}");
        } else {
            let proof = read.unwrap();
            for call in case.split("\"inputs\": ").skip(1) {
                let x: Vec<f64> = proof.domain().iter()
                    .map(|r| field(call, &r.name).unwrap().parse().unwrap()).collect();
                let inside = field(call, "inside").unwrap() == "true";
                assert_eq!(proof.covers(&x), inside, "{file}: {x:?}");
                assert_eq!(matches!(proof.require(&x), Err(Error::OutsideProof { .. })), !inside);
            }
        }
        passed += 1;
    }
    assert_eq!((passed, optional), (18, 2));
}

#[test]
fn guards() {
    let pump = stored("pump.json");
    let past = 0.300000011920929; // the f64 after the end, which rounds to it as an f32
    assert!(!pump.covers((0.5, past)) && pump.covers((0.5f32, past as f32)));
    assert!(pump.covers([1.0, 0.0]) && pump.covers((1, 0)) && pump.covers(vec![-0.0f32, 0.0]));
    assert!(!pump.covers((f32::NAN, 0.0)) && !pump.covers((-1e-45f32, 0.0)));

    let sum = pump.guard(|x: [f32; 2]| x[0] + x[1]);
    assert_eq!(sum([0.5, 0.25]), Ok(0.75));
    assert_eq!(sum([0.5, 0.5]), Err(Error::OutsideProof {
        input: "vibration".into(), value: 0.5, low: 0.0, high: f64::from(0.3f32) }));

    let mut calls = 0;
    for v in [0.1, 0.2, 0.9] {
        let sample = vec![0.5, v];
        let _ = pump.call(&sample[..], |x| calls += x.len());
    }
    assert_eq!(calls, 4);

    let beam = stored("beam.json");
    assert!(beam.covers((25000u64, 6.0)) && !beam.covers((25001i64, 6)));
}

struct Operating { flow: f32, vibration: f32 }

impl Inputs for Operating {
    fn visit(&self, see: &mut dyn FnMut(Input)) {
        see(self.flow.into());
        see(self.vibration.into());
    }
}

#[test]
fn own_type_and_mistakes() {
    let pump = stored("pump.json");
    let flow = pump.guard(|o: Operating| o.flow);
    assert_eq!(flow(Operating { flow: 1.0, vibration: 0.3 }), Ok(1.0));
    assert!(flow(Operating { flow: 1.0, vibration: 0.4 }).is_err());
    assert!(pump.clone().with_inputs(["flow", "vibration"]).is_ok());
    assert!(matches!(pump.clone().with_inputs(["vibration", "flow"]), Err(Error::Misuse(_))));
    assert!(matches!(pump.require(0.5), Err(Error::Misuse(_))));
}

fn day(level: f64) -> Json {
    json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
           "periods": [{"level": (level), "hours": 4}]})
}

#[test]
fn certificates() -> Result<(), Error> {
    assert_eq!(require(&day(90.0))?.verdict, "complies");
    assert!(matches!(require(&day(100.0)), Err(Error::NotProven { .. })));
    require_file(samples().join("beam.ec0b4cdea0a9.cert.json"))?;
    assert_eq!(Json::from([0.5, 2.0]).to_string(), "[0.5,2.0]");
    Ok(())
}

#[test]
fn bad_news() {
    let bad = samples().join("../certificates/valid_stability_square_two_pins.json");
    let e = require_file(&bad).unwrap_err();
    assert!(matches!(&e, Error::NotProven { verdict, .. } if verdict == "mechanism"));
    assert!(e.to_string().contains("require_verdict(.., \"mechanism\")"), "{e}");
    assert!(require_file_verdict(&bad, "mechanism").is_ok());
    let e = require_verdict(&day(90.0), "mechanism").unwrap_err();
    assert!(e.to_string().ends_with("\"mechanism\" was expected"), "{e}");
    assert!(require_verdict(&day(90.0), "complies").is_ok());
}

#[test]
fn checked_again() -> Result<(), Error> {
    Proof::load_with(samples().join("pump.json"), Mode::Check)?;
    let dir = std::env::temp_dir().join(format!("englib-proofs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    assert!(matches!(require_proofs(&dir), Err(Error::Misuse(_))));
    for f in ["beam.json", "beam.ec0b4cdea0a9.cert.json"] {
        std::fs::copy(samples().join(f), dir.join(f)).unwrap();
    }
    let count = require_proofs(&dir);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(count, Ok(1));
    Ok(())
}
