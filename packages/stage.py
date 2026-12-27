#!/usr/bin/env python3
"""Stage the npm packages, Rust crates and CMake package of one release from its checker archives.

    python3 packages/stage.py --version 0.9.0 --archives DIR --out OUT

DIR holds the archives of the GitHub release, englib-check-VERSION-PLATFORM.tar.xz, with their
.sha256 files (the program is englib-check, or englib-check.exe on Windows); each archive is
checked against its SHA-256 before use. OUT receives `npm/<package>/` (ready for `npm pack` or
`npm publish`, except `npm/cert`, compiled with tsc first), `cargo/` (a Cargo workspace, ready for
`cargo publish`) and `cmake/` (the CMake package, its .tar.gz and the .tar.gz's .sha256). The
package files in packages/ carry the version 0.0.0, replaced here by the release's; the platform
packages are written here, one per archive, and the helpers are copied from the examples
(englib.ts, englib.rs, englib.hpp, englib.f90). Used by .github/workflows/npm.yml, crates.yml
and cmake.yml.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
import shutil
import stat
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGES = ROOT / "packages"
REPOSITORY = "https://github.com/englib-community/Englib"
LEGAL = ["LICENSE", "NOTICE"]

# (release platform, npm platform, npm os, npm cpu): the release's names come from
# .github/workflows/checker.yml, npm's from Node's process.platform and process.arch.
PLATFORMS = [
    ("linux-x86_64", "linux-x64", "linux", "x64"),
    ("linux-aarch64", "linux-arm64", "linux", "arm64"),
    ("macos-arm64", "darwin-arm64", "darwin", "arm64"),
    ("windows-x86_64", "win32-x64", "win32", "x64"),
]

PLACEHOLDER = "0.0.0"


def program(platform: str) -> str:
    """The file name of the checker in the archive of a platform (`.exe` on Windows)."""
    return "englib-check.exe" if platform.startswith("windows") else "englib-check"


def available(archives: Path, version: str) -> list[tuple[str, str, str, str]]:
    """The platforms whose archive is in DIR (a release older than a platform has none)."""
    out = []
    for entry in PLATFORMS:
        if (archives / f"englib-check-{version}-{entry[0]}.tar.xz").is_file():
            out.append(entry)
        else:
            print(f"note: no archive for {entry[0]}, left out")
    return out


def sha256(path: Path) -> str:
    """The SHA-256 of a file, in hexadecimal."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def extract(archives: Path, version: str, platform: str, dest: Path) -> Path:
    """Checks the archive of one platform against its .sha256 and extracts the program."""
    name = f"englib-check-{version}-{platform}"
    archive = archives / f"{name}.tar.xz"
    expected = (archives / f"{name}.tar.xz.sha256").read_text().split()[0]
    if sha256(archive) != expected:
        raise SystemExit(f"{archive.name}: SHA-256 differs from {archive.name}.sha256")
    with tarfile.open(archive) as tar:
        member = tar.getmember(f"{name}/{program(platform)}")
        data = tar.extractfile(member)
        assert data is not None
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data.read())
    dest.chmod(dest.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return dest


def copy_tree(src: Path, dest: Path) -> None:
    """Copies a package folder and the legal files, replacing the placeholder version."""
    shutil.copytree(src, dest)
    for f in LEGAL:
        shutil.copy(ROOT / f, dest / f)


def set_version(path: Path, version: str) -> None:
    """Replaces every placeholder version in one file (it must hold at least one)."""
    text = path.read_text()
    if PLACEHOLDER not in text:
        raise SystemExit(f"{path}: no version {PLACEHOLDER} to replace")
    path.write_text(text.replace(PLACEHOLDER, version))


def stage_npm(version: str, archives: Path, out: Path) -> None:
    """Writes npm/check, npm/cert and one npm/check-<platform> per release archive."""
    check = out / "npm" / "check"
    copy_tree(PACKAGES / "npm" / "check", check)
    set_version(check / "package.json", version)
    cert = out / "npm" / "cert"
    copy_tree(PACKAGES / "npm" / "cert", cert)
    set_version(cert / "package.json", version)
    (cert / "src").mkdir()
    shutil.copy(ROOT / "examples" / "typescript" / "englib.ts", cert / "src" / "englib.ts")
    platforms = available(archives, version)
    deps = json.loads((check / "package.json").read_text())
    keys = {f"@englib/check-{key}" for _, key, _, _ in platforms}
    deps["optionalDependencies"] = {k: v for k, v in deps["optionalDependencies"].items()
                                    if k in keys}
    (check / "package.json").write_text(json.dumps(deps, indent=2) + "\n")
    for platform, key, os_, cpu in platforms:
        pkg = out / "npm" / f"check-{key}"
        extract(archives, version, platform, pkg / "bin" / program(platform))
        for f in LEGAL:
            shutil.copy(ROOT / f, pkg / f)
        manifest = {
            "name": f"@englib/check-{key}",
            "version": version,
            "description": f"The Englib certificate checker compiled for {key}: install "
                           "@englib/check, which picks the package of your platform",
            "license": "Apache-2.0",
            "author": "Alter Ego Engineering and the Englib contributors",
            "homepage": "https://englib-community.github.io/Englib/",
            "repository": {"type": "git", "url": f"git+{REPOSITORY}.git",
                           "directory": "packages/npm/check"},
            "os": [os_],
            "cpu": [cpu],
            "files": ["bin/", *LEGAL],
        }
        (pkg / "package.json").write_text(json.dumps(manifest, indent=2) + "\n")
        (pkg / "README.md").write_text(
            f"# @englib/check-{key}\n\nThe Englib certificate checker compiled for {key}, "
            f"from the GitHub release {version}. Install `@englib/check`, which picks the "
            "package of your platform.\n")


# The helper of examples/rust is a module of the examples' crate; as the module `englib` of the
# crate englib-cert, its two macros are exported (from the crate root, where #[macro_export]
# puts them) instead of shared within the crate.
RUST_EDITS = [
    ("/// `q!(n)` is the fraction n/1, `q!(n, d)` is n/d.\n#[allow(unused_macros)]\nmacro_rules! q {",
     "/// `q!(n)` is the fraction n/1, `q!(n, d)` is n/d.\n#[macro_export]\nmacro_rules! q {"),
    ("/// expression goes in parentheses.\n#[allow(unused_macros)]\nmacro_rules! json {",
     "/// expression goes in parentheses.\n#[macro_export]\nmacro_rules! json {"),
    ("pub(crate) use {json, q};", "pub use crate::{json, q};"),
]


def stage_cargo(version: str, archives: Path, out: Path) -> None:
    """Writes the workspace cargo/: englib-check, englib-cert and one crate per platform."""
    cargo = out / "cargo"
    members = ["englib-check", "englib-cert"]
    for crate in members:
        copy_tree(PACKAGES / "cargo" / crate, cargo / crate)
        set_version(cargo / crate / "Cargo.toml", version)
    text = (ROOT / "examples" / "rust" / "src" / "englib.rs").read_text()
    for old, new in RUST_EDITS:
        if text.count(old) != 1:
            raise SystemExit(f"examples/rust/src/englib.rs: expected once: {old!r}")
        text = text.replace(old, new)
    (cargo / "englib-cert" / "src" / "englib.rs").write_text(text)
    platforms = available(archives, version)
    toml = cargo / "englib-check" / "Cargo.toml"
    have = {f"englib-check-{p}" for p, *_ in platforms}
    sections = re.split(r"(?=^\[)", toml.read_text(), flags=re.M)
    toml.write_text("".join(
        s for s in sections
        if not (m := re.search(r"^(englib-check-[\w-]+) =", s, re.M)) or m.group(1) in have))
    wanted = set(re.findall(r'^(englib-check-[\w-]+) =', toml.read_text(), re.M))
    for platform, *_ in platforms:
        name = f"englib-check-{platform}"
        wanted.discard(name)
        crate = cargo / name
        exe = program(platform)
        extract(archives, version, platform, crate / "bin" / exe)
        for f in LEGAL:
            shutil.copy(ROOT / f, crate / f)
        (crate / "src").mkdir()
        (crate / "src" / "lib.rs").write_text(
            f"//! The Englib certificate checker compiled for {platform}, from the GitHub release\n"
            f"//! {version}; used through the crate `englib-check`.\n\n"
            "/// The path of the program, in this crate's folder of Cargo's registry.\n"
            f'pub const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/bin/{exe}");\n')
        (crate / "README.md").write_text(
            f"# {name}\n\nThe Englib certificate checker compiled for {platform}, from the "
            f"GitHub release {version}. Use the crate `englib-check`, which depends on the crate "
            "of your target.\n")
        (crate / "Cargo.toml").write_text(
            f'[package]\nname = "{name}"\nversion = "{version}"\nedition = "2021"\n'
            'license = "Apache-2.0"\n'
            f'description = "The Englib certificate checker compiled for {platform} '
            '(use the crate englib-check)"\n'
            'homepage = "https://englib-community.github.io/Englib/"\n'
            f'repository = "{REPOSITORY}"\nreadme = "README.md"\n'
            f'include = ["src/**", "bin/{exe}", "README.md", "LICENSE", "NOTICE"]\n')
        members.append(name)
    if wanted:
        raise SystemExit(f"englib-check depends on crates with no archive: {sorted(wanted)}")
    (cargo / "Cargo.toml").write_text(
        "[workspace]\nresolver = \"2\"\nmembers = [\n"
        + "".join(f'    "{m}",\n' for m in members) + "]\n")


def stage_cmake(version: str, archives: Path, out: Path) -> None:
    """Writes cmake/englib-cmake-VERSION/ and its .tar.gz with a .sha256: the CMake package.

    The package downloads the checker of the build machine when it is configured, so it holds
    only the SHA-256 of each archive (checked here against the archive itself) and the helpers
    copied from examples/cpp/englib.hpp and examples/fortran/englib.f90.
    """
    name = f"englib-cmake-{version}"
    pkg = out / "cmake" / name
    copy_tree(PACKAGES / "cmake", pkg)
    shutil.copy(ROOT / "DISCLAIMER.md", pkg / "DISCLAIMER.md")
    set_version(pkg / "CMakeLists.txt", version)
    lines = []
    for platform, *_ in available(archives, version):
        archive = archives / f"englib-check-{version}-{platform}.tar.xz"
        expected = (archives / f"{archive.name}.sha256").read_text().split()[0]
        if sha256(archive) != expected:
            raise SystemExit(f"{archive.name}: SHA-256 differs from {archive.name}.sha256")
        lines.append(f"set(ENGLIB_SHA256_{platform} {expected})\n")
    with (pkg / "checksums.cmake").open("a") as f:
        f.writelines(lines)
    (pkg / "include").mkdir()
    shutil.copy(ROOT / "examples" / "cpp" / "englib.hpp", pkg / "include" / "englib.hpp")
    (pkg / "fortran").mkdir()
    shutil.copy(ROOT / "examples" / "fortran" / "englib.f90", pkg / "fortran" / "englib.f90")
    tgz = out / "cmake" / f"{name}.tar.gz"

    def clean(info: tarfile.TarInfo) -> tarfile.TarInfo:
        """The same archive from the same files: no dates, owners or write bits for others."""
        info.mtime, info.uid, info.gid, info.uname, info.gname = 0, 0, 0, "", ""
        info.mode = 0o755 if info.isdir() else 0o644
        return info

    with tgz.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as gz, \
            tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tar:
        for path in sorted([pkg, *pkg.rglob("*")]):
            tar.add(path, arcname=str(path.relative_to(pkg.parent)), recursive=False,
                    filter=clean)
    (out / "cmake" / f"{tgz.name}.sha256").write_text(f"{sha256(tgz)}  {tgz.name}\n")


def main() -> None:
    """Parses the command line and stages every package."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--version", required=True, help="the release, such as 0.9.0")
    ap.add_argument("--archives", required=True, type=Path, help="folder of the archives")
    ap.add_argument("--out", required=True, type=Path, help="new folder for the packages")
    args = ap.parse_args()
    if not re.fullmatch(r"\d+\.\d+\.\d+", args.version):
        raise SystemExit(f"not a version: {args.version}")
    if args.out.exists():
        raise SystemExit(f"{args.out} exists")
    stage_npm(args.version, args.archives, args.out)
    stage_cargo(args.version, args.archives, args.out)
    stage_cmake(args.version, args.archives, args.out)
    print(f"staged {args.version} in {args.out}")


if __name__ == "__main__":
    main()
