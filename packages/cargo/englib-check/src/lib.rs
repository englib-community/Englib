//! The Englib certificate checker, compiled for this platform.
//!
//! [`path`] gives the program. It checks certificates written by any program (exact fractions in
//! JSON) against theorems proved in Lean: exit status 0 when every certificate is verified, 1 when
//! one is rejected, 2 for a usage error. The program is in one crate per platform
//! (`englib-check-linux-x86_64`, `englib-check-linux-aarch64`, `englib-check-macos-arm64`,
//! `englib-check-windows-x86_64`), the one attached to the GitHub release of the same version,
//! checked against its SHA-256; Cargo downloads only the crate of the target. It stays in Cargo's
//! registry folder, where the path points: a program built with this crate and copied to another
//! machine does not carry it.
//!
//! `cargo install englib-check` puts the command `englib-check` on the PATH, where the crate
//! `englib-cert` finds it.

use std::path::PathBuf;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use englib_check_linux_x86_64::PATH as BUILT;

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
use englib_check_linux_aarch64::PATH as BUILT;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
use englib_check_macos_arm64::PATH as BUILT;

#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
use englib_check_windows_x86_64::PATH as BUILT;

/// No compiled checker for this target.
#[cfg(not(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(target_os = "linux", target_arch = "aarch64"),
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "windows", target_arch = "x86_64")
)))]
const BUILT: &str = "";

/// The path of the compiled checker; `Err` when there is none for this target.
pub fn path() -> Result<PathBuf, String> {
    if BUILT.is_empty() {
        return Err("englib-check: no compiled checker for this target (there is one for Linux \
                    x86_64 and aarch64, macOS arm64 and Windows x86_64); use the container \
                    image or build it with Lean"
            .into());
    }
    let p = PathBuf::from(BUILT);
    if !p.is_file() {
        return Err(format!("englib-check: the program {} is gone (Cargo's registry folder \
                            was cleaned?): build again to download it",
                           p.display()));
    }
    make_executable(&p);
    Ok(p)
}

/// Sets the execute bits if a copy lost them (an error is left to the run that follows).
#[cfg(unix)]
fn make_executable(p: &std::path::Path) {
    use std::os::unix::fs::PermissionsExt;
    if let Ok(meta) = std::fs::metadata(p) {
        let mode = meta.permissions().mode();
        if mode & 0o111 != 0o111 {
            let _ = std::fs::set_permissions(p, std::fs::Permissions::from_mode(mode | 0o111));
        }
    }
}

/// Nothing to do outside Unix.
#[cfg(not(unix))]
fn make_executable(_: &std::path::Path) {}
