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
//! A proved certificate means the stated model and data meet the check of its kind, not that a
//! real object is safe. See DISCLAIMER.md.

#![allow(dead_code)]

use std::fmt::Write as _;
use std::path::PathBuf;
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

/// Checks certificates with the Lean checker; one result per certificate, in order.
pub fn check_all(certs: &[Json], image: Option<&str>) -> Result<Vec<CheckResult>, String> {
    let env = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty());
    let image = image.map(str::to_string).or_else(|| env("ENGLIB_IMAGE"));
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let dir: PathBuf = std::env::temp_dir().join(format!("englib-{}-{stamp}", std::process::id()));
    std::fs::create_dir(&dir).map_err(|e| format!("englib::check: {e}"))?;
    let names: Vec<String> = (0..certs.len()).map(|j| format!("cert{j}.json")).collect();
    let run = || -> Result<std::process::Output, String> {
        for (cert, name) in certs.iter().zip(&names) {
            std::fs::write(dir.join(name), cert.dump() + "\n").map_err(|e| e.to_string())?;
        }
        let mut cmd = if let Some(image) = &image {
            let mut c = Command::new(env("ENGLIB_CONTAINER_TOOL").unwrap_or("docker".into()));
            c.args(["run", "--rm", "-v", &format!("{}:/work:ro", dir.display()), image]);
            c.arg("--json").args(&names);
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
        cmd.output().map_err(|e| format!("englib::check: the checker did not run: {e}"))
    };
    let output = run();
    let _ = std::fs::remove_dir_all(&dir);
    let output = output?;
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(format!("englib::check: the checker failed: {}",
                           String::from_utf8_lossy(&output.stderr).trim()));
    }
    let results: Vec<CheckResult> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .take(certs.len())
        .map(|l| CheckResult {
            ok: field(l, "ok") == "true",
            kind: field(l, "kind"),
            verdict: field(l, "verdict"),
            error: field(l, "error"),
            json: l.to_string(),
        })
        .collect();
    if results.len() != certs.len() {
        return Err("englib::check: the checker gave no answer for some certificates".into());
    }
    Ok(results)
}

/// Checks one certificate.
pub fn check(cert: &Json) -> Result<CheckResult, String> {
    Ok(check_all(std::slice::from_ref(cert), None)?.remove(0))
}
