//! englib.rs: write Englib certificates from Rust and check them. One file, no dependencies.
//!
//! ```ignore
//! use englib::{check, json, q, require};   // json! and q! are macros
//! let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
//!                   "periods": [{"level": q!(90), "hours": q!(4)},
//!                               {"level": q!(95), "hours": q!(2)}]});
//! require(&cert)?;                         // Ok if proved, else Err(Error::NotProven { .. })
//! let result = check(&cert)?;              // or look: result.ok, result.verdict, result.error
//! ```
//!
//! Some certificates prove bad news, such as the verdict `mechanism` (some load cannot be carried).
//! `require` is an error for them too; `require_verdict(&cert, "mechanism")?` says that this is what
//! you expect.
//!
//! A proof about a function, stored in a file, guards each call (docs/other-languages.md):
//!
//! ```ignore
//! let pump = Proof::load("englib_proofs/pump.json")?.with_inputs(["flow", "vibration"])?;
//! let answer = pump.guard(|(flow, vibration): (f32, f32)| network(flow, vibration));
//! let y = answer((0.5, 0.2))?;             // or Err(Error::OutsideProof { .. })
//! ```
//!
//! `Error` tells the failures apart: `NotProven`, `OutsideProof`, `StaleProof` (the file cannot be
//! used), `CheckerMissing` (nothing was decided), `Misuse`.
//!
//! `json!` writes JSON as in a JSON file: objects (keys kept in order), arrays, strings,
//! integers, `true`, `false`, `null`, and calls such as `q!(1, 3)` or `f(x)`. Any other Rust
//! expression goes in parentheses, such as `(-5)` or `(name.clone())`. Numbers are read exactly
//! by the checker: an integer as it is, an `f64` as the shortest decimal that gives it back
//! (`0.1` is written `0.1` and read as exactly 1/10), and `q!(n, d)` as the exact fraction n/d
//! in lowest terms, written `"n/d"` (or `n` when d is 1). Infinities and NaN are refused.
//!
//! `check` writes the certificates to a temporary folder and runs the checker with `--json`:
//! the container image given, else the one in `ENGLIB_IMAGE`, run with docker (or the program
//! in `ENGLIB_CONTAINER_TOOL`, such as podman); else the program in `ENGLIB_CHECK`, else
//! `ENGLIB_HOME/scripts/englib-check`, else `englib-check` on the PATH. It returns `Err` when
//! the checker cannot run; a refused certificate is `Ok` with `ok == false` and the reason.
//!
//! Arrays in files (docs/certificate-format.md, "Arrays in files"): wherever a certificate
//! gives an array of numbers, it may give instead the reference that `array_file` (`f64`) or
//! `int_array_file` (`i64`) returns after writing a NumPy `.npy` file in the certificate's
//! folder, such as `array_file(dir, "arrays/mass.npy", &[1.0, 2.0], &[])?`. Such a certificate
//! is written to that folder and checked there with `check_files(dir, names, image)`;
//! `sha256_hex` gives the SHA-256 of any bytes.
//!
//! A proved certificate means the stated model and data meet the check of its kind, not that a
//! real object is safe. See DISCLAIMER.md.

#![allow(dead_code)]

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Why nothing is proved, for `?`. (`check` and the functions beside it keep their older error, a
/// `String`; an `Error` turns into it.)
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// The checker refused the certificate: the claim may still be true. Or it accepted it, and
    /// the verdict is not the one hoped for (see `require`).
    NotProven {
        /// The certificate kind.
        kind: String,
        /// Why it was refused, often with a fix.
        reason: String,
        /// The verdict of an accepted certificate; empty if it was refused.
        verdict: String,
    },
    /// This call is not covered by the proof: an input outside of the proved ranges, or NaN.
    OutsideProof {
        /// The name of the input.
        input: String,
        /// The number that it was given.
        value: f64,
        /// The least `f64` of the proved range.
        low: f64,
        /// The greatest `f64` of the proved range.
        high: f64,
    },
    /// The stored proof cannot be used: missing, damaged, edited, or not the one expected.
    /// Nothing was decided about the claim.
    StaleProof {
        /// The stored proof.
        file: PathBuf,
        /// What is wrong with it.
        reason: String,
    },
    /// The checker is missing or gave no clear answer. Nothing was decided about the claim.
    CheckerMissing(String),
    /// A mistake in the program: a wrong number or order of inputs, a missing file or mode.
    Misuse(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::NotProven { kind, reason, verdict } if verdict.is_empty() =>
                write!(f, "not proved ({kind}): {reason}"),
            Error::NotProven { kind, reason, .. } =>
                write!(f, "not the verdict hoped for ({kind}): {reason}"),
            Error::OutsideProof { input, value, low, high } => write!(f, "{input} = {value:?} is \
                outside the proved range, {low:?} to {high:?}: nothing is proved for this call"),
            Error::StaleProof { file, reason } =>
                write!(f, "the stored proof {} cannot be used: {reason}", file.display()),
            Error::CheckerMissing(why) | Error::Misuse(why) => f.write_str(why),
        }
    }
}

impl std::error::Error for Error {}

impl From<Error> for String {
    fn from(e: Error) -> String { e.to_string() }
}

/// A JSON value. Numbers are integers, exact fractions or finite `f64` (each read exactly).
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i128),
    Frac(i128, i128),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// The fraction `n/d` in lowest terms, `d > 0` (panics on `d = 0`); `q!` is the short form.
pub fn frac(n: impl Into<i128>, d: impl Into<i128>) -> Json {
    let (mut n, mut d) = (n.into(), d.into());
    assert!(d != 0, "englib::q: zero denominator");
    if d < 0 {
        n = -n;
        d = -d;
    }
    let (mut a, mut b) = (n.abs(), d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    if a > 1 {
        n /= a;
        d /= a;
    }
    Json::Frac(n, d)
}

/// `q!(n)` is the fraction n/1, `q!(n, d)` is n/d.
#[allow(unused_macros)]
macro_rules! q {
    ($n:expr) => { $crate::englib::frac($n, 1) };
    ($n:expr, $d:expr) => { $crate::englib::frac($n, $d) };
}

/// A JSON value written as JSON. A value can also be a call, `q!(1, 3)` or `f(x)`; any other
/// expression goes in parentheses.
#[allow(unused_macros)]
macro_rules! json {
    (null) => { $crate::englib::Json::Null };
    ([ $($t:tt)* ]) => { $crate::englib::Json::Array($crate::englib::json!(@arr [] $($t)*)) };
    ({ $($t:tt)* }) => { $crate::englib::Json::Object($crate::englib::json!(@obj [] $($t)*)) };
    ($e:expr) => { $crate::englib::Json::from($e) };
    // Arrays: one element at a time.
    (@arr [$($out:expr,)*]) => { vec![$($out),*] };
    (@arr [$($out:expr,)*] $m:ident ! ( $($a:tt)* ) $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@arr [$($out,)* $crate::englib::Json::from($m!($($a)*)),] $($($rest)*)?)
    };
    (@arr [$($out:expr,)*] $f:ident ( $($a:tt)* ) $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@arr [$($out,)* $crate::englib::Json::from($f($($a)*)),] $($($rest)*)?)
    };
    (@arr [$($out:expr,)*] $v:tt $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@arr [$($out,)* $crate::englib::json!($v),] $($($rest)*)?)
    };
    // Objects: one "key": value at a time.
    (@obj [$($out:expr,)*]) => { vec![$($out),*] };
    (@obj [$($out:expr,)*] $k:literal : $m:ident ! ( $($a:tt)* ) $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@obj [$($out,)* ($k.to_string(), $crate::englib::Json::from($m!($($a)*))),]
                      $($($rest)*)?)
    };
    (@obj [$($out:expr,)*] $k:literal : $f:ident ( $($a:tt)* ) $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@obj [$($out,)* ($k.to_string(), $crate::englib::Json::from($f($($a)*))),]
                      $($($rest)*)?)
    };
    (@obj [$($out:expr,)*] $k:literal : $v:tt $(, $($rest:tt)*)?) => {
        $crate::englib::json!(@obj [$($out,)* ($k.to_string(), $crate::englib::json!($v)),] $($($rest)*)?)
    };
}

#[allow(unused_imports)]
pub(crate) use {json, q};

impl From<bool> for Json {
    fn from(b: bool) -> Self { Json::Bool(b) }
}
impl From<&str> for Json {
    fn from(s: &str) -> Self { Json::Str(s.to_string()) }
}
impl From<String> for Json {
    fn from(s: String) -> Self { Json::Str(s) }
}
macro_rules! from_int {
    ($($t:ty),*) => { $(impl From<$t> for Json { fn from(n: $t) -> Self { Json::Int(n as i128) } })* };
}
from_int!(i8, i16, i32, i64, i128, u8, u16, u32, u64, usize, isize);
impl From<&String> for Json {
    fn from(s: &String) -> Self { Json::Str(s.clone()) }
}
impl From<f32> for Json {
    /// The number that the `f32` holds: `0.1f32` is a little more than 1/10.
    fn from(x: f32) -> Self { Json::from(f64::from(x)) }
}
impl From<f64> for Json {
    /// A finite number (panics on an infinity or NaN, which have no exact value).
    fn from(x: f64) -> Self {
        assert!(x.is_finite(), "englib: infinite or NaN numbers have no exact value");
        Json::Float(x)
    }
}
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(v: Vec<T>) -> Self { Json::Array(v.into_iter().map(Into::into).collect()) }
}

impl<T: Into<Json>, const N: usize> From<[T; N]> for Json {
    fn from(v: [T; N]) -> Self { Json::Array(v.into_iter().map(Into::into).collect()) }
}
impl<T: Clone + Into<Json>> From<&[T]> for Json {
    fn from(v: &[T]) -> Self { Json::Array(v.iter().cloned().map(Into::into).collect()) }
}
impl std::fmt::Display for Json {
    /// The compact JSON text.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.dump()) }
}

impl Json {
    /// The compact JSON text.
    pub fn dump(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => { let _ = write!(out, "{n}"); }
            Json::Frac(n, 1) => { let _ = write!(out, "{n}"); }
            Json::Frac(n, d) => { let _ = write!(out, "\"{n}/{d}\""); }
            // `{:?}` is the shortest decimal that gives the same f64 back
            Json::Float(x) => { let _ = write!(out, "{x:?}"); }
            Json::Str(s) => quote(out, s),
            Json::Array(items) => {
                out.push('[');
                for (i, v) in items.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    v.write(out);
                }
                out.push(']');
            }
            Json::Object(members) => {
                out.push('{');
                for (i, (k, v)) in members.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    quote(out, k);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }
}

fn quote(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => { let _ = write!(out, "\\u{:04x}", c as u32); }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The SHA-256 digest (FIPS 180-4) of `bytes`, as 64 lowercase hexadecimal digits. Written
/// here so that the module needs no crate; it hashes the whole slice in memory.
pub fn sha256_hex(bytes: &[u8]) -> String {
    // FIPS 180-4, 4.2.2: the first 32 bits of the fractional parts of the cube roots of the
    // first 64 primes.
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    // FIPS 180-4, 5.3.3: the first 32 bits of the fractional parts of the square roots of the
    // first 8 primes.
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    const BLOCK: usize = 64; // 512-bit blocks
    const LENGTH_BYTES: usize = 8; // the message length in bits, a 64-bit number
    let mut m = bytes.to_vec();
    m.push(0x80); // padding (5.1.1): a 1 bit, then 0s, then the length
    while m.len() % BLOCK != BLOCK - LENGTH_BYTES {
        m.push(0);
    }
    m.extend_from_slice(&((bytes.len() as u64).wrapping_mul(8)).to_be_bytes());
    for block in m.chunks(BLOCK) {
        // 6.2.2, block by block
        let mut w = [0u32; 64];
        for t in 0..16 {
            w[t] = u32::from_be_bytes([block[4 * t], block[4 * t + 1], block[4 * t + 2],
                                       block[4 * t + 3]]);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = hh.wrapping_add(s1).wrapping_add((e & f) ^ (!e & g))
                .wrapping_add(K[t]).wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (hh, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

/// Writes `data` (`count` elements, little-endian, C order) as the NumPy file `dir/name`,
/// format version 1.0 with the element type `descr`, as the Python helper `array_file` does,
/// and returns the reference `{"file": name, "sha256": ...}`. The shape is `[count]` when
/// `shape` is empty; its product must be `count`. `name` is relative, without `..`; its folders
/// are made if missing.
fn write_npy(dir: &Path, name: &str, descr: &str, shape: &[usize], count: usize, data: &[u8])
             -> Result<Json, String> {
    let shape = if shape.is_empty() { vec![count] } else { shape.to_vec() };
    if shape.iter().product::<usize>() != count {
        return Err(format!("englib::array_file: shape {shape:?} and {count} values differ"));
    }
    let rel = Path::new(name);
    if name.is_empty() || rel.is_absolute()
        || rel.components().any(|c| c == std::path::Component::ParentDir) {
        return Err(format!("englib::array_file: {name:?} is not a relative path without .."));
    }
    let dims: Vec<String> = shape.iter().map(usize::to_string).collect();
    let comma = if shape.len() == 1 { "," } else { "" };
    let mut header = format!(
        "{{'descr': '{descr}', 'fortran_order': False, 'shape': ({}{comma}), }}",
        dims.join(", "));
    // NumPy format 1.0: magic (6 bytes), version (2), header length (2), header ending in a
    // newline and padded with spaces so that the data start at a multiple of 64 bytes.
    const PREFIX: usize = 10;
    const ALIGN: usize = 64;
    let pad = (ALIGN - (PREFIX + header.len() + 1) % ALIGN) % ALIGN;
    header.push_str(&" ".repeat(pad));
    header.push('\n');
    let mut blob = b"\x93NUMPY\x01\x00".to_vec();
    blob.extend_from_slice(&(header.len() as u16).to_le_bytes());
    blob.extend_from_slice(header.as_bytes());
    blob.extend_from_slice(data);
    let path = dir.join(rel);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("englib::array_file: {e}"))?;
    }
    std::fs::write(&path, &blob)
        .map_err(|e| format!("englib::array_file: {}: {e}", path.display()))?;
    Ok(Json::Object(vec![("file".into(), Json::Str(name.into())),
                         ("sha256".into(), Json::Str(sha256_hex(&blob)))]))
}

/// Writes `values` as the NumPy file `dir/name` of float64 numbers and returns the reference
/// to put in a certificate in place of the array: `{"file": name, "sha256": ...}`. `shape` is
/// `&[]` for a vector, `&[rows, cols]` for a matrix given row by row (any shape whose product
/// is the number of values works). `name` is relative to the certificate's folder `dir`,
/// without `..`. The checker reads each `f64` exactly as the binary fraction it is (0.1 is not
/// 1/10): only dyadic fractions such as 7/8 are kept exactly. `Err` on an infinity or NaN.
pub fn array_file(dir: &Path, name: &str, values: &[f64], shape: &[usize])
                  -> Result<Json, String> {
    if values.iter().any(|x| !x.is_finite()) {
        return Err("englib::array_file: infinite or NaN numbers have no exact value".into());
    }
    let data: Vec<u8> = values.iter().flat_map(|x| x.to_le_bytes()).collect();
    write_npy(dir, name, "<f8", shape, values.len(), &data)
}

/// Writes `values` as the NumPy file `dir/name` of int64 numbers and returns its reference,
/// as `array_file` does for `f64` (for indices, counts and other integers).
pub fn int_array_file(dir: &Path, name: &str, values: &[i64], shape: &[usize])
                      -> Result<Json, String> {
    let data: Vec<u8> = values.iter().flat_map(|x| x.to_le_bytes()).collect();
    write_npy(dir, name, "<i8", shape, values.len(), &data)
}

/// The checker's answer for one certificate.
#[derive(Clone, Debug, Default)]
pub struct CheckResult {
    /// true: proved (or complies); false: refused.
    pub ok: bool,
    /// The certificate kind.
    pub kind: String,
    /// For kinds with a verdict, such as "complies".
    pub verdict: String,
    /// Why it was refused, often with a fix.
    pub error: String,
    /// The checker's whole line of JSON.
    pub json: String,
}

/// The value of a top-level key in one line of the checker's JSON ("" if absent).
fn field(line: &str, key: &str) -> String {
    let Some(p) = line.find(&format!("\"{key}\"")) else { return String::new() };
    let rest = line[p + key.len() + 2..].trim_start().trim_start_matches(':').trim_start();
    let Some(body) = rest.strip_prefix('"') else {
        return rest.split([',', '}']).next().unwrap_or("").trim().to_string();
    };
    let (mut out, mut chars) = (String::new(), body.chars());
    while let Some(c) = chars.next() {
        match c {
            '"' => break,
            '\\' => match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('u') => {
                    let hex: String = chars.by_ref().take(4).collect();
                    let code = u32::from_str_radix(&hex, 16).unwrap_or(0xFFFD);
                    out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                }
                Some(c) => out.push(c),
                None => break,
            },
            c => out.push(c),
        }
    }
    out
}

/// Checks certificate files already written in the folder `dir`, with the array files they
/// refer to (paths relative to `dir`): one result per name, in order. With a container image,
/// `dir` is mounted read-only as the container's `/work`, so the names must not leave it.
/// Returns `Err` when the checker cannot run, as `check_all` does.
pub fn check_files(dir: &Path, names: &[&str], image: Option<&str>)
                   -> Result<Vec<CheckResult>, String> {
    let env = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty());
    let image =
        image.filter(|i| !i.is_empty()).map(str::to_string).or_else(|| env("ENGLIB_IMAGE"));
    let mut cmd = if let Some(image) = &image {
        let dir = std::env::current_dir().map_err(|e| format!("englib::check: {e}"))?.join(dir);
        let mut c = Command::new(env("ENGLIB_CONTAINER_TOOL").unwrap_or("docker".into()));
        c.args(["run", "--rm", "-v", &format!("{}:/work:ro", dir.display()), image]);
        c.arg("--json").args(names);
        c
    } else {
        let checker = env("ENGLIB_CHECK").unwrap_or_else(|| match env("ENGLIB_HOME") {
            Some(home) => format!("{home}/scripts/englib-check"),
            None => "englib-check".into(),
        });
        let mut c = Command::new(checker);
        c.arg("--json").args(names.iter().map(|n| dir.join(n)));
        c
    };
    let output = cmd.output().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => format!(
            "the Englib checker was not found ({}): install it (cargo install englib-check), or \
             set ENGLIB_CHECK to its path", cmd.get_program().to_string_lossy()),
        _ => format!("the Englib checker did not run: {e}"),
    })?;
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(format!("englib::check: the checker failed: {}",
                           String::from_utf8_lossy(&output.stderr).trim()));
    }
    let results: Vec<CheckResult> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .take(names.len())
        .map(|l| CheckResult {
            ok: field(l, "ok") == "true",
            kind: field(l, "kind"),
            verdict: field(l, "verdict"),
            error: field(l, "error"),
            json: l.to_string(),
        })
        .collect();
    if results.len() != names.len() {
        return Err("englib::check: the checker gave no answer for some certificates".into());
    }
    Ok(results)
}

/// Checks certificates with the Lean checker; one result per certificate, in order. They are
/// written to a temporary folder, removed afterwards, so they cannot refer to array files:
/// write those certificates to a folder and use `check_files`.
pub fn check_all(certs: &[Json], image: Option<&str>) -> Result<Vec<CheckResult>, String> {
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let dir: PathBuf = std::env::temp_dir().join(format!("englib-{}-{stamp}", std::process::id()));
    std::fs::create_dir(&dir).map_err(|e| format!("englib::check: {e}"))?;
    let names: Vec<String> = (0..certs.len()).map(|j| format!("cert{j}.json")).collect();
    let run = || -> Result<Vec<CheckResult>, String> {
        for (cert, name) in certs.iter().zip(&names) {
            std::fs::write(dir.join(name), cert.dump() + "\n").map_err(|e| e.to_string())?;
        }
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        check_files(&dir, &names, image)
    };
    let results = run();
    let _ = std::fs::remove_dir_all(&dir);
    results
}

/// Checks one certificate.
pub fn check(cert: &Json) -> Result<CheckResult, String> {
    Ok(check_all(std::slice::from_ref(cert), None)?.remove(0))
}

/// Checks one certificate, and is an error unless it is proved: `Error::NotProven` when the
/// checker refuses it, `Error::CheckerMissing` when there is no answer. Gives the answer, for its
/// verdict. In a test, `require(&cert)?` or `require(&cert).unwrap()` is all that is needed.
///
/// Some certificates prove bad news, such as `ALARM` or `mechanism`: the certificate is right, and
/// something is wrong with what it is about. They are `Error::NotProven` too; `require_verdict` says
/// that this is expected.
pub fn require(cert: &Json) -> Result<CheckResult, Error> {
    check(cert).map_err(Error::CheckerMissing)?.proved("", None)
}

/// The same when the certificate must have this verdict: any other one is `Error::NotProven`.
pub fn require_verdict(cert: &Json, verdict: &str) -> Result<CheckResult, Error> {
    check(cert).map_err(Error::CheckerMissing)?.proved("", Some(verdict))
}

/// `require` for a certificate in a file, with the array files beside it.
pub fn require_file(path: impl AsRef<Path>) -> Result<CheckResult, Error> {
    check_one_file(path.as_ref(), None)
}

/// `require_verdict` for a certificate in a file, with the array files beside it.
pub fn require_file_verdict(path: impl AsRef<Path>, verdict: &str) -> Result<CheckResult, Error> {
    check_one_file(path.as_ref(), Some(verdict))
}

/// Verdicts of accepted certificates that are bad news: the certificate is right, and what it shows
/// is that something is wrong, or not decided. Those of docs/verdicts.json.
const BAD_NEWS: [&str; 14] = ["ALARM", "ambiguous", "k-bounded", "mechanism",
                             "passive-with-shortage", "cannot-balance", "no-shakedown", "supercritical",
                             "unsat-over-reals", "requirement-violated", "infeasible",
                             "limits-in-conflict", "hypothesis-rejected",
            "probability-too-high"];

fn check_one_file(path: &Path, verdict: Option<&str>) -> Result<CheckResult, Error> {
    let (dir, name) = match (path.parent(), path.file_name().and_then(|n| n.to_str())) {
        (Some(dir), Some(name)) if path.is_file() => (dir, name),
        _ => return Err(Error::Misuse(format!("there is no file {}", path.display()))),
    };
    let result = check_files(dir, &[name], None).map_err(Error::CheckerMissing)?.remove(0);
    result.proved(&format!("{}: ", path.display()), verdict)
}

impl CheckResult {
    /// The result itself if the certificate is accepted, with the verdict expected, or without
    /// one with a verdict that is not bad news; else `Error::NotProven`.
    fn proved(self, before: &str, expected: Option<&str>) -> Result<CheckResult, Error> {
        if !self.ok {
            let reason = format!("{before}{}", self.error);
            return Err(Error::NotProven { kind: self.kind, reason, verdict: String::new() });
        }
        let is = &self.verdict;
        let why = match expected {
            Some(v) if v == is => return Ok(self),
            Some(v) => format!("; {v:?} was expected"),
            None if !BAD_NEWS.contains(&is.as_str()) => return Ok(self),
            None => {
                let summary = field(&self.json, "summary");
                format!(": {} (if this is what you expect, write require_verdict(.., {is:?}))",
                        summary.split("; evidence still needed").next().unwrap_or(""))
            }
        };
        let reason = format!("{before}the certificate is right, and its verdict is {is:?}{why}");
        Err(Error::NotProven { kind: self.kind, reason, verdict: self.verdict })
    }
}

// ---------------------------------------------------------------------------------------------
// Stored proofs (docs/stored-proofs.md)
// ---------------------------------------------------------------------------------------------

/// Whether `Proof::load_with` runs the checker again on the certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Yes: nothing in the files is trusted.
    Check,
    /// No: the files are trusted, for a program in service (see docs/stored-proofs.md).
    Stored,
}

/// The proved range of one input, both ends included.
#[derive(Clone, Debug, PartialEq)]
pub struct Range {
    /// The name of the input.
    pub name: String,
    /// The exact lower end, a fraction such as `"5033165/16777216"`.
    pub low: String,
    /// The exact upper end.
    pub high: String,
    /// The least `f64` that is in the range.
    pub low_f64: f64,
    /// The greatest `f64` that is in the range.
    pub high_f64: f64,
}

/// One number that a function reads; made from any float or integer with `into()`.
#[derive(Clone, Copy, Debug)]
pub struct Input {
    value: f64,
    /// Whether `value` is the number itself: an integer above 2^53 may have been rounded.
    exact: bool,
}

/// The inputs of a function, in the order of the proof: a number, or a tuple, an array, a slice or
/// a `Vec` of them. Implement it for your own type to guard a function that takes one:
///
/// ```ignore
/// impl Inputs for Operating {
///     fn visit(&self, see: &mut dyn FnMut(Input)) {
///         see(self.flow.into());
///         see(self.vibration.into());
///     }
/// }
/// ```
pub trait Inputs {
    /// Calls `see` with each input, in the order of the proof.
    fn visit(&self, see: &mut dyn FnMut(Input));
}

macro_rules! inputs_number {
    ($($t:ty: $exact:expr),*) => { $(
        impl From<$t> for Input {
            fn from(x: $t) -> Self {
                let value = x as f64;
                Input { value, exact: $exact(value) }
            }
        }
        impl Inputs for $t {
            fn visit(&self, see: &mut dyn FnMut(Input)) { see((*self).into()) }
        }
    )* };
}
/// 2^53: every integer below it is an `f64`.
const EXACT_INTEGERS: f64 = 9007199254740992.0;
inputs_number!(f32: |_| true, f64: |_| true, i8: |_| true, i16: |_| true, i32: |_| true,
               u8: |_| true, u16: |_| true, u32: |_| true,
               i64: |v: f64| v.abs() < EXACT_INTEGERS, u64: |v: f64| v < EXACT_INTEGERS,
               isize: |v: f64| v.abs() < EXACT_INTEGERS, usize: |v: f64| v < EXACT_INTEGERS);

impl<T: Inputs + ?Sized> Inputs for &T {
    fn visit(&self, see: &mut dyn FnMut(Input)) { (**self).visit(see) }
}
impl<T: Inputs> Inputs for [T] {
    fn visit(&self, see: &mut dyn FnMut(Input)) { self.iter().for_each(|x| x.visit(see)) }
}
impl<T: Inputs, const N: usize> Inputs for [T; N] {
    fn visit(&self, see: &mut dyn FnMut(Input)) { self.as_slice().visit(see) }
}
impl<T: Inputs> Inputs for Vec<T> {
    fn visit(&self, see: &mut dyn FnMut(Input)) { self.as_slice().visit(see) }
}
macro_rules! inputs_tuple {
    ($($t:ident)+) => {
        impl<$($t: Inputs),+> Inputs for ($($t,)+) {
            #[allow(non_snake_case)]
            fn visit(&self, see: &mut dyn FnMut(Input)) {
                let ($($t,)+) = self;
                $($t.visit(see);)+
            }
        }
    };
}
inputs_tuple!(A);
inputs_tuple!(A B);
inputs_tuple!(A B C);
inputs_tuple!(A B C D);
inputs_tuple!(A B C D E);
inputs_tuple!(A B C D E F);
inputs_tuple!(A B C D E F G);
inputs_tuple!(A B C D E F G H);

/// A stored proof: what was proved about a function, and for which inputs. It guards the function,
/// so that it runs only where something is proved. Cheap to clone, and usable from many threads.
///
/// ```ignore
/// let pump = Proof::load("englib_proofs/pump.json")?.with_inputs(["flow", "vibration"])?;
/// let answer = pump.guard(|(flow, vibration): (f32, f32)| network(flow, vibration));
/// let y = answer((0.5, 0.2))?;            // or Err(Error::OutsideProof { .. })
/// ```
///
/// It does not know which function you guard, and does not compare the network and the claim with
/// those of the certificate.
#[derive(Clone, Debug)]
pub struct Proof(std::sync::Arc<Stored>);

#[derive(Debug, Default)]
struct Stored {
    name: String,
    claim: String,
    arithmetic: String,
    subject: String,
    evidence: Vec<String>,
    domain: Vec<Range>,
}

impl Proof {
    /// Reads a stored proof (a file that Python's `englib.proved` wrote, say). The environment
    /// variable `ENGLIB_MODE`, `stored` or `check`, says whether the files are trusted; without
    /// it the checker runs again on the certificates, as with `Mode::Check`.
    pub fn load(path: impl AsRef<Path>) -> Result<Proof, Error> {
        // "auto" is a mode of Python, which can search a proof again
        let mode = match std::env::var("ENGLIB_MODE").unwrap_or_default().as_str() {
            "stored" => Mode::Stored,
            "check" | "auto" | "" => Mode::Check,
            other => {
                return Err(Error::Misuse(format!(
                    "ENGLIB_MODE is {other:?}: use \"stored\" or \"check\"")))
            }
        };
        Proof::load_with(path, mode)
    }

    /// Reads a stored proof in the given mode. `Error::StaleProof` if the file is missing, damaged,
    /// edited, or does not agree with its certificates. With `Mode::Check` it then runs the
    /// checker: `Error::NotProven` if it refuses a certificate, `Error::CheckerMissing` if there
    /// is no answer.
    pub fn load_with(path: impl AsRef<Path>, mode: Mode) -> Result<Proof, Error> {
        let path = path.as_ref();
        let dir = path.parent().unwrap_or(Path::new(""));
        let (stored, files) = read_stored(path, dir)
            .map_err(|reason| Error::StaleProof { file: path.to_path_buf(), reason })?;
        if mode == Mode::Check {
            let names: Vec<&str> = files.iter().map(String::as_str).collect();
            let results = check_files(dir, &names, None).map_err(Error::CheckerMissing)?;
            for (name, result) in names.iter().zip(results) {
                result.proved(&format!("{name}: "), None)?;
            }
        }
        Ok(Proof(std::sync::Arc::new(stored)))
    }

    /// The same proof, if these are the names of its inputs in this order; else `Error::Misuse`.
    /// It notices parameters that were swapped.
    pub fn with_inputs<S: AsRef<str>>(self, names: impl IntoIterator<Item = S>)
                                      -> Result<Proof, Error> {
        let given: Vec<String> = names.into_iter().map(|n| n.as_ref().to_string()).collect();
        if self.domain().iter().map(|r| &r.name).eq(&given) {
            return Ok(self);
        }
        let own: Vec<&str> = self.domain().iter().map(|r| r.name.as_str()).collect();
        Err(Error::Misuse(format!("the inputs of the proof {} are, in order: {} (not {})",
                                  self.name(), own.join(", "), given.join(", "))))
    }

    /// The same proof, if it has the subject (a SHA-256) that this program expects; else
    /// `Error::StaleProof`.
    pub fn with_subject(self, subject: &str) -> Result<Proof, Error> {
        if self.subject() == subject {
            return Ok(self);
        }
        let reason = format!("this program expects another proof: its subject is {}",
                             self.subject());
        Err(Error::StaleProof { file: self.name().into(), reason })
    }

    /// The name of the function, for people.
    pub fn name(&self) -> &str { &self.0.name }
    /// The claim, for people, such as `normal > alarm`.
    pub fn claim(&self) -> &str { &self.0.claim }
    /// `real` (rounding is not covered), a number format such as `binary32`, or `integers`.
    pub fn arithmetic(&self) -> &str { &self.0.arithmetic }
    /// One SHA-256 for everything that was proved.
    pub fn subject(&self) -> &str { &self.0.subject }
    /// What the proof assumes, and must be checked by other means.
    pub fn evidence(&self) -> &[String] { &self.0.evidence }
    /// The proved range of each input, in order.
    pub fn domain(&self) -> &[Range] { &self.0.domain }

    /// Whether the inputs are in the proved ranges. False for NaN, and for a wrong number of
    /// inputs.
    pub fn covers(&self, inputs: impl Inputs) -> bool { self.require(inputs).is_ok() }

    /// `Error::OutsideProof` unless the inputs are in the proved ranges, compared exactly.
    pub fn require(&self, inputs: impl Inputs) -> Result<(), Error> {
        let (domain, mut count, mut outside) = (self.domain(), 0, None);
        inputs.visit(&mut |x: Input| {
            if let (None, Some(r)) = (&outside, domain.get(count)) {
                // A number that was rounded lies on one side of `value`, which then must not be
                // an end itself.
                let inside = if x.exact { r.low_f64 <= x.value && x.value <= r.high_f64 }
                             else { r.low_f64 < x.value && x.value < r.high_f64 };
                if !inside { outside = Some((r, x.value)); }
            }
            count += 1;
        });
        if count != domain.len() {
            return Err(Error::Misuse(format!("the proof {} has {} inputs, not {count}",
                                             self.name(), domain.len())));
        }
        match outside {
            None => Ok(()),
            Some((r, value)) => Err(Error::OutsideProof {
                input: r.name.clone(), value, low: r.low_f64, high: r.high_f64 }),
        }
    }

    /// The function `f`, which now runs only inside the proved ranges: another call gives
    /// `Err(Error::OutsideProof)`. The type of its argument says what is compared: with `f32`, the
    /// numbers after rounding, which are those that the function reads.
    pub fn guard<X: Inputs, R>(&self, f: impl Fn(X) -> R) -> impl Fn(X) -> Result<R, Error> {
        let proof = self.clone();
        move |inputs| proof.call(inputs, &f)
    }

    /// One guarded call, for a function that borrows its inputs or changes something:
    /// `proof.call(&samples[..], |x| model.run(x))?`.
    pub fn call<X: Inputs, R>(&self, inputs: X, f: impl FnOnce(X) -> R) -> Result<R, Error> {
        self.require(&inputs)?;
        Ok(f(inputs))
    }
}

/// For a test: every stored proof of a folder can be used, and the checker proves it again.
///
/// ```ignore
/// #[test]
/// fn stored_proofs() { require_proofs("englib_proofs").unwrap(); }
/// ```
///
/// Gives how many there are; `Error::Misuse` if there is none.
pub fn require_proofs(dir: impl AsRef<Path>) -> Result<usize, Error> {
    let dir = dir.as_ref();
    let misuse = |e: std::io::Error| Error::Misuse(format!("{}: {e}", dir.display()));
    let mut count = 0;
    for entry in std::fs::read_dir(dir).map_err(misuse)? {
        let path = entry.map_err(misuse)?.path();
        let name = path.to_string_lossy();
        if name.ends_with(".json") && !name.ends_with(".cert.json") {
            Proof::load_with(&path, Mode::Check)?;
            count += 1;
        }
    }
    if count == 0 {
        return Err(Error::Misuse(format!("there is no stored proof in {}", dir.display())));
    }
    Ok(count)
}

/// The kinds of certificate about a network that a stored proof may hold.
const NETWORK_KINDS: [&str; 8] = [
    "relu-bounds", "relu-float-bounds", "relu-proof", "relu-deployed", "net-graph-bounds",
    "net-graph-float-bounds", "net-graph-proof", "net-graph-deployed",
];

/// `Err(why())` unless `ok`.
fn need(ok: bool, why: impl FnOnce() -> String) -> Result<(), String> {
    if ok { Ok(()) } else { Err(why()) }
}

/// Reads the stored proof at `path` and the names of its certificates in `dir`, following "How to
/// read a file" in docs/stored-proofs.md; the error says why it cannot be used.
fn read_stored(path: &Path, dir: &Path) -> Result<(Stored, Vec<String>), String> {
    let raw = std::fs::read(path).map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => "there is no such file (prove the claim first)".into(),
        _ => format!("it cannot be read: {e}"),
    })?;
    let d = read_json(raw, &[])?;
    need(d.get("englibProof")? == &Text::Number("1".into()), || {
        "its format is not version 1, the one that this program reads".into()
    })?;
    let mut fields = vec!["englibProof", "name", "function", "subject", "parts", "domain", "claim",
                          "arithmetic", "evidence", "summary", "checker", "certificates"];
    if let Ok(file) = d.get("networkFile") {
        file.fields(&["file", "sha256"])?;
        fields.push("networkFile");
    }
    d.fields(&fields)?;
    d.get("summary")?.str()?;
    d.get("checker")?.fields(&["englib", "commit", "lean"])?;
    let mut stored = Stored {
        name: d.get("name")?.str()?.into(),
        subject: d.get("subject")?.str()?.into(),
        arithmetic: d.get("arithmetic")?.str()?.into(),
        ..Stored::default()
    };
    for e in d.get("evidence")?.list()? {
        stored.evidence.push(e.str()?.into());
    }

    // The SHA-256 of each part, and one for all of them.
    let function = d.get("function")?.str()?;
    need(["network", "formula"].contains(&function), || {
        "it is about neither a network nor a formula".into()
    })?;
    let parts = d.get("parts")?;
    let keys = ["arithmetic", "claim", "domain", function]; // sorted
    parts.fields(&keys)?;
    let mut lines = String::new();
    for key in keys {
        let _ = writeln!(lines, "{key} {}", parts.get(key)?.str()?);
    }
    need(sha256_hex(lines.as_bytes()) == stored.subject, || {
        "its subject does not agree with its parts".into()
    })?;
    need(parts.get("arithmetic")?.str()? == stored.arithmetic, || {
        "its arithmetic was edited".into()
    })?;
    let claim = d.get("claim")?;
    claim.fields(&["text", "clauses"])?;
    stored.claim = claim.get("text")?.str()?.into();
    let mut text = format!("{}\n", stored.claim);
    for clause in claim.get("clauses")?.list()? {
        let _ = writeln!(text, "{}", clause.str()?);
    }
    need(!claim.get("clauses")?.list()?.is_empty(), || "it claims nothing".into())?;
    need(sha256_hex(text.as_bytes()) == parts.get("claim")?.str()?, || {
        "its claim was edited".into()
    })?;

    // The domain: exact ends, and the ends for f64, which must be the nearest ones inside.
    let mut ends: Vec<(Rational, Rational)> = Vec::new();
    let mut names = HashSet::new();
    let mut text = String::new();
    for o in d.get("domain")?.list()? {
        o.fields(&["name", "low", "high", "lowDouble", "highDouble"])?;
        let name = o.get("name")?.str()?;
        need(names.insert(name), || format!("two inputs have the name {name}"))?;
        need(!name.contains('\n'), || "an input has a strange name".into())?;
        let (low, high) = (o.get("low")?.str()?, o.get("high")?.str()?);
        let _ = writeln!(text, "{low} {high} {name}");
        let (a, b) = (Rational::canonical(low)?, Rational::canonical(high)?);
        need(a.cmp(&b).is_le(), || format!("the range of {name} is empty"))?;
        let (low_f64, high_f64) = (o.get("lowDouble")?.f64()?, o.get("highDouble")?.f64()?);
        let nearest = low_f64.is_finite() && high_f64.is_finite()
            && Rational::from(low_f64).cmp(&a).is_ge() && Rational::from(high_f64).cmp(&b).is_le()
            && below(next(low_f64, -1), &a) && below(-next(high_f64, 1), &b.negated());
        need(nearest, || format!("the ends of {name} for doubles were edited"))?;
        stored.domain.push(Range { name: name.into(), low: low.into(), high: high.into(), low_f64,
                                   high_f64 });
        ends.push((a, b));
    }
    need(!ends.is_empty(), || "it has no inputs".into())?;
    need(sha256_hex(text.as_bytes()) == parts.get("domain")?.str()?, || {
        "its domain was edited".into()
    })?;

    // Each certificate: its bytes, and the box and the arithmetic that it is about.
    let mut files = Vec::new();
    for c in d.get("certificates")?.list()? {
        c.fields(&["file", "sha256", "kind"])?;
        let file = c.get("file")?.str()?;
        need(!["", ".", ".."].contains(&file) && !file.contains(['/', '\\', ':', '\0']), || {
            format!("{file:?} is not the name of a file beside it")
        })?;
        let raw = std::fs::read(dir.join(file))
            .map_err(|e| format!("its certificate {file} cannot be read: {e}"))?;
        need(sha256_hex(&raw) == c.get("sha256")?.str()?, || {
            format!("its certificate {file} was changed")
        })?;
        let cert = read_json(raw, &["kind", "inputs", "inputLow", "inputHigh", "format",
                                    "integers", "float"])?;
        let kind = cert.get("kind")?.str()?;
        need(kind == c.get("kind")?.str()?, || {
            format!("its certificate {file} is of another kind")
        })?;
        let numbers = |key| cert.get(key)?.list()?.iter().map(Rational::read).collect();
        let (low, high): (Vec<Rational>, Vec<Rational>) = if kind == "robust" {
            let end = |i: &Text, key| Rational::read(i.get(key)?);
            let inputs = cert.get("inputs")?.list()?;
            (inputs.iter().map(|i| end(i, "lo")).collect::<Result<_, String>>()?,
             inputs.iter().map(|i| end(i, "hi")).collect::<Result<_, String>>()?)
        } else {
            need(NETWORK_KINDS.contains(&kind), || {
                format!("a certificate of the kind {kind} cannot be used")
            })?;
            let read: Result<_, String> = numbers("inputLow");
            (read?, numbers("inputHigh")?)
        };
        need(low.len() == ends.len() && high.len() == ends.len()
             && ends.iter().zip(low.iter().zip(&high))
                    .all(|((a, b), (lo, hi))| lo.cmp(a).is_le() && b.cmp(hi).is_le()), || {
            format!("its domain is wider than that of its certificate {file}")
        })?;
        let arithmetic = if cert.get("integers").is_ok() { "integers" }
            else if kind == "relu-deployed" { cert.get("float")?.get("format")?.str()? }
            else if kind.contains("float") || kind.contains("deployed") {
                cert.get("format")?.str()?
            } else { "real" };
        need(arithmetic == stored.arithmetic, || {
            format!("its certificate {file} is about another arithmetic")
        })?;
        files.push(file.to_string());
    }
    need(!files.is_empty(), || "it has no certificate".into())?;
    Ok((stored, files))
}

/// The `f64` one step above (`by = 1`) or below (`by = -1`) a finite one.
fn next(x: f64, by: i64) -> f64 {
    // The place of x among all f64: negative ones count down from 0.
    let bits = x.to_bits() as i64;
    let place = if bits < 0 { i64::MIN - bits } else { bits } + by;
    f64::from_bits(if place < 0 { i64::MIN - place } else { place } as u64)
}

/// Whether `x` (finite or an infinity) is below `end`.
fn below(x: f64, end: &Rational) -> bool {
    if x.is_finite() { Rational::from(x).cmp(end).is_lt() } else { x < 0.0 }
}

/// A JSON value as it is written: a number is its text, so nothing is rounded.
#[derive(Debug, PartialEq)]
enum Text {
    Word,
    Number(String),
    Str(String),
    List(Vec<Text>),
    Object(Vec<(String, Text)>),
}

impl Text {
    fn get(&self, key: &str) -> Result<&Text, String> {
        match self {
            Text::Object(members) => members.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
        .ok_or_else(|| format!("the field {key} is missing"))
    }
    fn str(&self) -> Result<&str, String> {
        if let Text::Str(s) = self { Ok(s) } else { Err("a text is missing".into()) }
    }
    fn list(&self) -> Result<&[Text], String> {
        if let Text::List(items) = self { Ok(items) } else { Err("a list is missing".into()) }
    }
    fn f64(&self) -> Result<f64, String> {
        match self {
            Text::Number(s) => s.parse().map_err(|_| format!("{s} is not a number")),
            _ => Err("an end for doubles is not a number".into()),
        }
    }
    /// The object has the given fields and no others.
    fn fields(&self, names: &[&str]) -> Result<(), String> {
        for name in names {
            self.get(name)?;
        }
        if let Text::Object(members) = self {
            for (key, _) in members {
                need(names.contains(&key.as_str()), || format!("unknown field {key}"))?;
            }
        }
        Ok(())
    }
}

/// Reads JSON strictly: refuses repeated fields, NaN, infinities, deep nesting and bytes that are
/// not UTF-8. It reads the whole text, and keeps only the top-level fields in `keep` (all of them
/// if it is empty), so that the weights of a large network take no memory.
fn read_json(raw: Vec<u8>, keep: &[&str]) -> Result<Text, String> {
    let text = String::from_utf8(raw).map_err(|_| "it is not UTF-8".to_string())?;
    let mut reader = Reader { text: &text, at: 0, keep };
    let value = reader.value(true, 0)?;
    reader.space();
    need(reader.at == text.len(), || "there is text after its end".into())?;
    Ok(value)
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
    keep: &'a [&'a str],
}

impl Reader<'_> {
    const MAX_DEPTH: usize = 1000;

    fn peek(&self) -> u8 { self.text.as_bytes().get(self.at).copied().unwrap_or(0) }
    fn bad<T>(&self) -> Result<T, String> { Err(format!("it is not JSON (byte {})", self.at + 1)) }
    fn space(&mut self) {
        while matches!(self.peek(), b' ' | b'\n' | b'\r' | b'\t') { self.at += 1; }
    }
    /// Skips `c` if it is next.
    fn skip(&mut self, c: u8) -> bool {
        let found = self.peek() == c;
        self.at += usize::from(found);
        found
    }
    fn expect(&mut self, c: u8) -> Result<(), String> {
        if self.skip(c) { Ok(()) } else { self.bad() }
    }

    fn value(&mut self, keep: bool, depth: usize) -> Result<Text, String> {
        need(depth < Self::MAX_DEPTH, || "it is nested too deeply".into())?;
        self.space();
        match self.peek() {
            b'{' => self.object(keep, depth),
            b'[' => {
                self.at += 1;
                let mut items = Vec::new();
                self.space();
                if self.skip(b']') { return Ok(Text::List(items)); }
                loop {
                    let item = self.value(keep, depth + 1)?;
                    if keep { items.push(item); }
                    self.space();
                    if self.skip(b']') { return Ok(Text::List(items)); }
                    self.expect(b',')?;
                }
            }
            b'"' => Ok(Text::Str(self.string(keep)?)),
            b'-' | b'0'..=b'9' => self.number(keep),
            _ => match ["true", "false", "null"].iter()
                .find(|w| self.text.as_bytes()[self.at..].starts_with(w.as_bytes())) {
                Some(word) => { self.at += word.len(); Ok(Text::Word) }
                None => self.bad(),
            },
        }
    }

    fn object(&mut self, keep: bool, depth: usize) -> Result<Text, String> {
        self.at += 1;
        let (mut members, mut seen) = (Vec::new(), HashSet::new());
        self.space();
        if self.skip(b'}') { return Ok(Text::Object(members)); }
        loop {
            self.space();
            let key = self.string(true)?;
            self.space();
            self.expect(b':')?;
            let kept = keep && (depth > 0 || self.keep.is_empty()
                                || self.keep.contains(&key.as_str()));
            let item = self.value(kept, depth + 1)?;
            need(!seen.contains(&key), || format!("the field {key} is repeated"))?;
            seen.insert(key.clone());
            if kept { members.push((key, item)); }
            self.space();
            if self.skip(b'}') { return Ok(Text::Object(members)); }
            self.expect(b',')?;
        }
    }

    fn digits(&mut self) -> Result<(), String> {
        if !self.peek().is_ascii_digit() { return self.bad(); }
        while self.peek().is_ascii_digit() { self.at += 1; }
        Ok(())
    }

    fn number(&mut self, keep: bool) -> Result<Text, String> {
        let start = self.at;
        self.skip(b'-');
        if !self.skip(b'0') { self.digits()?; }
        if self.skip(b'.') { self.digits()?; }
        if self.skip(b'e') || self.skip(b'E') {
            let _ = self.skip(b'+') || self.skip(b'-');
            self.digits()?;
        }
        Ok(Text::Number(if keep { self.text[start..self.at].into() } else { String::new() }))
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let digits = self.text.as_bytes().get(self.at..self.at + 4);
        match digits.filter(|d| d.iter().all(u8::is_ascii_hexdigit)) {
            Some(_) => {
                let v = u32::from_str_radix(&self.text[self.at..self.at + 4], 16);
                self.at += 4;
                v.map_err(|e| e.to_string())
            }
            None => self.bad(),
        }
    }

    fn string(&mut self, keep: bool) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        loop {
            // Up to the next quote, escape or control character, which are all ASCII.
            let start = self.at;
            while self.at < self.text.len() && !matches!(self.peek(), b'"' | b'\\' | 0..=0x1F) {
                self.at += 1;
            }
            if keep { out.push_str(&self.text[start..self.at]); }
            if self.skip(b'"') { return Ok(out); }
            self.expect(b'\\')?;
            let c = match self.peek() {
                c @ (b'"' | b'\\' | b'/') => c as char,
                b'b' => '\u{8}',
                b'f' => '\u{c}',
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'u' => {
                    self.at += 1;
                    let mut v = self.hex4()?;
                    if (0xD800..0xDC00).contains(&v) {      // two halves of one character
                        self.expect(b'\\')?;
                        self.expect(b'u')?;
                        let w = self.hex4()?;
                        if !(0xDC00..0xE000).contains(&w) { return self.bad(); }
                        v = 0x10000 + ((v - 0xD800) << 10) + (w - 0xDC00);
                    }
                    match char::from_u32(v) {
                        Some(c) => { out.push(c); continue; }
                        None => return self.bad(),
                    }
                }
                _ => return self.bad(),
            };
            self.at += 1;
            out.push(c);
        }
    }
}

/// A natural number of any size, for the exact comparisons: limbs in base 10^9, lowest first,
/// without zeros at the end.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Natural(Vec<u32>);

impl Natural {
    const BASE: u64 = 1_000_000_000;
    const DIGITS: usize = 9;

    /// From decimal digits.
    fn new(digits: &str) -> Natural {
        let limb = |c: &[u8]| c.iter().fold(0, |v, d| v * 10 + u32::from(d - b'0'));
        Natural(digits.as_bytes().rchunks(Self::DIGITS).map(limb).collect()).trimmed()
    }
    fn trimmed(mut self) -> Natural {
        while self.0.last() == Some(&0) { self.0.pop(); }
        self
    }
    fn is_zero(&self) -> bool { self.0.is_empty() }
    fn is_even(&self) -> bool { self.0.first().map_or(true, |v| v % 2 == 0) }

    fn cmp(&self, other: &Natural) -> Ordering {
        self.0.len().cmp(&other.0.len()).then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
    fn times(&self, other: &Natural) -> Natural {
        let mut out = vec![0u32; self.0.len() + other.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0;
            for (j, o) in out[i..].iter_mut().enumerate() {
                let b = other.0.get(j).copied().unwrap_or(0);
                let v = u64::from(a) * u64::from(b) + u64::from(*o) + carry;
                *o = (v % Self::BASE) as u32;
                carry = v / Self::BASE;
            }
        }
        Natural(out).trimmed()
    }
    fn power(base: u32, mut n: u32) -> Natural {
        let (mut out, mut p) = (Natural(vec![1]), Natural(vec![base]));
        while n > 0 {
            if n % 2 == 1 { out = out.times(&p); }
            n /= 2;
            if n > 0 { p = p.times(&p); }
        }
        out
    }
    fn halved(mut self) -> Natural {
        let mut rest = 0;
        for limb in self.0.iter_mut().rev() {
            let v = rest * Self::BASE + u64::from(*limb);
            *limb = (v / 2) as u32;
            rest = v % 2;
        }
        self.trimmed()
    }
    /// `self - other`, for `other` not above `self`.
    fn minus(mut self, other: &Natural) -> Natural {
        let mut borrow = 0;
        for (i, limb) in self.0.iter_mut().enumerate() {
            let v = i64::from(*limb) - borrow - i64::from(other.0.get(i).copied().unwrap_or(0));
            borrow = i64::from(v < 0);
            *limb = (v + borrow * Self::BASE as i64) as u32;
        }
        self.trimmed()
    }
    fn odd_part(mut self) -> Natural {
        while self.is_even() { self = self.halved(); }
        self
    }
    /// Whether two positive numbers have no common divisor above 1 (binary algorithm).
    fn coprime(a: Natural, b: Natural) -> bool {
        if a.is_even() && b.is_even() { return false; }
        let (mut a, mut b) = (a.odd_part(), b.odd_part());
        loop {
            match a.cmp(&b) {
                Ordering::Equal => return a.0 == [1],
                Ordering::Less => b = b.minus(&a).odd_part(),
                Ordering::Greater => a = a.minus(&b).odd_part(),
            }
        }
    }
}

/// An exact fraction of any size; `den` is not 0.
#[derive(Clone, Debug)]
struct Rational {
    negative: bool,
    num: Natural,
    den: Natural,
}

impl From<f64> for Rational {
    /// The number that a finite `f64` holds.
    fn from(x: f64) -> Rational {
        const FRACTION_BITS: u32 = f64::MANTISSA_DIGITS - 1;
        let field = (x.abs().to_bits() >> FRACTION_BITS) as i32;
        let low = x.abs().to_bits() & ((1 << FRACTION_BITS) - 1);
        let whole = if field == 0 { low } else { low | 1 << FRACTION_BITS };
        // x = whole * 2^e, where the least f64 is 2^-1074
        let e = if whole == 0 { 0 } else { field.max(1) - 1075 };
        let mut out = Rational { negative: x.is_sign_negative(),
                                 num: Natural::new(&whole.to_string()), den: Natural(vec![1]) };
        let power = Natural::power(2, e.unsigned_abs());
        if e > 0 { out.num = out.num.times(&power) } else { out.den = power }
        out
    }
}

impl Rational {
    /// Far above the exponents of any number format, and small enough to compute with.
    const MAX_EXPONENT: i32 = 99_999;

    fn sign(&self) -> i32 {
        if self.num.is_zero() { 0 } else if self.negative { -1 } else { 1 }
    }
    fn negated(&self) -> Rational { Rational { negative: !self.negative, ..self.clone() } }
    fn cmp(&self, other: &Rational) -> Ordering {
        let size = || self.num.times(&other.den).cmp(&other.num.times(&self.den));
        self.sign().cmp(&other.sign()).then_with(|| if self.sign() < 0 { size().reverse() }
                                                    else { size() })
    }

    /// A text `"n"` or `"n/d"`.
    fn text(s: &str) -> Result<Rational, String> {
        let (negative, size) = s.strip_prefix('-').map_or((false, s), |rest| (true, rest));
        let (n, d) = size.split_once('/').unwrap_or((size, "1"));
        let digits = |t: &str| !t.is_empty() && t.bytes().all(|c| c.is_ascii_digit());
        need(digits(n) && digits(d), || format!("{s:?} is not a fraction"))?;
        let den = Natural::new(d);
        need(!den.is_zero(), || format!("{s:?} has denominator 0"))?;
        Ok(Rational { negative, num: Natural::new(n), den })
    }

    /// A text in lowest terms with a positive denominator, and only one way to write it.
    fn canonical(s: &str) -> Result<Rational, String> {
        let r = Rational::text(s)?;
        let size = s.trim_start_matches('-');
        let lowest = match size.split_once('/') {
            None => s == "0" || !size.starts_with('0'),
            Some((n, d)) => !n.starts_with('0') && !d.starts_with('0') && d != "1"
                && Natural::coprime(r.num.clone(), r.den.clone()),
        };
        need(lowest, || format!("{s} is not in lowest terms"))?;
        Ok(r)
    }

    /// A number of a certificate: a JSON number, read as the decimal that is written, or a text.
    fn read(v: &Text) -> Result<Rational, String> {
        let s = match v {
            Text::Str(s) => return Rational::text(s),
            Text::Number(s) => s,
            _ => return Err("a number is missing in a certificate".into()),
        };
        let (decimal, e) = s.split_once(['e', 'E']).unwrap_or((s, "0"));
        let size = decimal.trim_start_matches('-');
        let (whole, part) = size.split_once('.').unwrap_or((size, ""));
        let e = e.parse::<i32>().ok().filter(|e| e.abs() <= Self::MAX_EXPONENT)
            .ok_or_else(|| format!("the number {s} is too large or too small"))?;
        let mut out = Rational { negative: decimal.starts_with('-'),
                                 num: Natural::new(&format!("{whole}{part}")),
                                 den: Natural(vec![1]) };
        let ten = i64::from(e) - part.len() as i64;
        let power = Natural::power(10, ten.unsigned_abs() as u32);
        if ten > 0 { out.num = out.num.times(&power) } else { out.den = power }
        Ok(out)
    }
}
