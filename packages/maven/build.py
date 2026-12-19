#!/usr/bin/env python3
"""Build the Maven Central bundle of one release from its native checker archives.

    python3 packages/maven/build.py --version 0.9.1 --archives DIR --out OUT [--sign]

Writes, in OUT/repo, the Maven layout of io.github.englib-community:
  * englib-cert: the helper examples/java/englib/Englib.java (package `englib`);
  * englib-check: packages/maven/check (class `englib.check.EnglibCheck`), and one jar per
    platform as its classifiers linux-x86_64, linux-aarch64, macos-arm64, windows-x86_64, each
    holding the program of the release (checked against the archive's SHA-256 by packages/stage.py)
    with the program's own SHA-256, which EnglibCheck checks again when it copies the program out.
Each artifact has its POM, sources and javadoc jars, and .md5 and .sha1 files; with --sign, a
.asc signature by gpg's default key (passphrase in GPG_PASSPHRASE). OUT/bundle.zip is the
bundle for the Central Portal's upload API. Needs a JDK (17 or later). Used by maven.yml.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent))
from stage import available, extract, sha256  # noqa: E402

GROUP = "io.github.englib-community"
REPOSITORY = "https://github.com/englib-community/Englib"
JAVA_RELEASE = "17"  # records and HexFormat


def pom(artifact: str, version: str, name: str, description: str) -> str:
    """The POM of one artifact, with what Maven Central requires."""
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<project xmlns="http://maven.apache.org/POM/4.0.0"
         xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
         xsi:schemaLocation="http://maven.apache.org/POM/4.0.0
                             https://maven.apache.org/xsd/maven-4.0.0.xsd">
  <modelVersion>4.0.0</modelVersion>
  <groupId>{GROUP}</groupId>
  <artifactId>{artifact}</artifactId>
  <version>{version}</version>
  <packaging>jar</packaging>
  <name>{name}</name>
  <description>{description}</description>
  <url>https://englib-community.github.io/Englib/</url>
  <licenses>
    <license>
      <name>Apache-2.0</name>
      <url>https://www.apache.org/licenses/LICENSE-2.0.txt</url>
    </license>
  </licenses>
  <developers>
    <developer>
      <name>Alter Ego Engineering and the Englib contributors</name>
      <url>{REPOSITORY}</url>
    </developer>
  </developers>
  <scm>
    <url>{REPOSITORY}</url>
    <connection>scm:git:{REPOSITORY}.git</connection>
    <tag>v{version}</tag>
  </scm>
</project>
"""


def run(*cmd: str | Path, **kw) -> None:
    """Runs a command, stopping on failure."""
    subprocess.run([str(c) for c in cmd], check=True, **kw)


def legal(dest: Path) -> None:
    """Puts LICENSE and NOTICE in META-INF of a jar's folder."""
    (dest / "META-INF").mkdir(parents=True, exist_ok=True)
    for f in ("LICENSE", "NOTICE"):
        shutil.copy(ROOT / f, dest / "META-INF" / f)


def jar(dest: Path, folder: Path, main: str | None = None) -> None:
    """Writes a jar of a folder (with a Main-Class if given)."""
    args = ["jar", "--create", "--file", str(dest)]
    if main:
        args += ["--main-class", main]
    run(*args, "-C", folder, ".")


def java_artifact(work: Path, out: Path, artifact: str, sources: list[tuple[Path, str]],
                  main: str | None) -> None:
    """Compiles sources (path, path in the package tree) into the jar, sources and javadoc."""
    src, classes, docs = (work / f"{artifact}-{part}" for part in ("src", "classes", "doc"))
    for f, rel in sources:
        (src / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(f, src / rel)
    files = [str(src / rel) for _, rel in sources]
    run("javac", "--release", JAVA_RELEASE, "-Xlint:all", "-Werror", "-d", classes, *files)
    run("javadoc", "-quiet", "-Xdoclint:none", "-d", docs, *files, stdout=subprocess.DEVNULL)
    for d in (src, classes, docs):
        legal(d)
    stem = out / f"{artifact}"
    jar(Path(f"{stem}.jar"), classes, main)
    jar(Path(f"{stem}-sources.jar"), src)
    jar(Path(f"{stem}-javadoc.jar"), docs)


def finish(folder: Path, sign: bool) -> None:
    """Adds .md5 and .sha1 files to every file, and .asc signatures with --sign."""
    for f in sorted(p for p in folder.iterdir() if p.is_file()):
        data = f.read_bytes()
        Path(f"{f}.md5").write_text(hashlib.md5(data).hexdigest())
        Path(f"{f}.sha1").write_text(hashlib.sha1(data).hexdigest())
        if sign:
            run("gpg", "--batch", "--yes", "--pinentry-mode", "loopback", "--passphrase-fd", "0",
                "--armor", "--detach-sign", "--output", f"{f}.asc", f,
                input=os.environ.get("GPG_PASSPHRASE", "").encode())


def main() -> None:
    """Parses the command line and writes the repository layout and the bundle."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--version", required=True)
    ap.add_argument("--archives", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--sign", action="store_true", help="sign every file with gpg")
    args = ap.parse_args()
    v = args.version
    if args.out.exists():
        raise SystemExit(f"{args.out} exists")
    base = args.out / "repo" / Path(*GROUP.split("."))
    cert_dir = base / "englib-cert" / v
    check_dir = base / "englib-check" / v
    cert_dir.mkdir(parents=True)
    check_dir.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        java_artifact(work, work, "englib-cert",
                      [(ROOT / "examples" / "java" / "englib" / "Englib.java",
                        "englib/Englib.java")], None)
        java_artifact(work, work, "englib-check",
                      [(HERE / "check" / "englib" / "check" / "EnglibCheck.java",
                        "englib/check/EnglibCheck.java")], "englib.check.EnglibCheck")
        for artifact, folder in (("englib-cert", cert_dir), ("englib-check", check_dir)):
            for suffix in ("", "-sources", "-javadoc"):
                shutil.move(work / f"{artifact}{suffix}.jar",
                            folder / f"{artifact}-{v}{suffix}.jar")
        for platform, *_ in available(args.archives, v):
            tree = work / f"platform-{platform}"
            exe = extract(args.archives, v, platform, tree / "englib" / "check" / platform /
                          "englib-check")
            Path(f"{exe}.sha256").write_text(f"{sha256(exe)}  englib-check\n")
            legal(tree)
            jar(check_dir / f"englib-check-{v}-{platform}.jar", tree)
    (cert_dir / f"englib-cert-{v}.pom").write_text(pom(
        "englib-cert", v, "Englib certificates for Java",
        "Write Englib certificates (exact fractions in JSON) and check them against theorems "
        "proved in Lean."))
    (check_dir / f"englib-check-{v}.pom").write_text(pom(
        "englib-check", v, "Englib checker",
        "The Englib certificate checker (Lean 4), compiled: add the classifier of your platform "
        "(linux-x86_64, linux-aarch64, macos-arm64, windows-x86_64)."))
    for folder in (cert_dir, check_dir):
        finish(folder, args.sign)
    bundle = args.out / "bundle.zip"
    with zipfile.ZipFile(bundle, "w", zipfile.ZIP_DEFLATED) as z:
        for f in sorted((args.out / "repo").rglob("*")):
            if f.is_file():
                z.write(f, f.relative_to(args.out / "repo"))
    print(f"{bundle}: {bundle.stat().st_size / 1e6:.1f} MB")


if __name__ == "__main__":
    main()
