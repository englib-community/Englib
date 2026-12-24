//! englib.rs: write Englib certificates from Rust and check them. One file, no dependencies.
//!
//! ```ignore
//! use englib::{check, json, q};   // json! and q! are macros
//! let cert = json!({"kind": "noise-dose", "country": "US", "law": "29-cfr-1910-95",
//!                   "periods": [{"level": q!(90), "hours": q!(4)},
//!                               {"level": q!(95), "hours": q!(2)}]});
//! let result = check(&cert)?;              // result.ok, result.verdict, result.error
//! ```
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

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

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
    let output = cmd.output().map_err(|e| format!("englib::check: the checker did not run: {e}"))?;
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
