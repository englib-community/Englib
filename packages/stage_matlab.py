#!/usr/bin/env python3
"""Stage the MATLAB toolbox and the Octave package of one release from its checker archives.

    python3 packages/stage_matlab.py --version 0.9.4 --archives DIR --out OUT [--date 2026-12-23]

DIR holds the archives of the GitHub release with their .sha256 files, as for packages/stage.py
(scripts/release_archives.sh downloads them). Neither package holds a program: the SHA-256 of each
archive is written in the file release.m of the package, and englib.setup downloads the archive of
the user's platform when the user calls it. OUT, a new folder, receives

* ``matlab/toolbox/``: the files of the MATLAB toolbox. packages/matlab/buildToolbox.m makes the
  .mltbx from it, which needs MATLAB;
* ``octave/englib-octave-VERSION.tar.gz``, its .sha256, and ``octave/englib.yaml``, the entry for
  the list of Octave packages.

Nothing is published. The functions come from matlab/, the examples from examples/matlab/.
"""

from __future__ import annotations

import argparse
import gzip
import re
import shutil
import tarfile
from pathlib import Path

from stage import LEGAL, PACKAGES, PLACEHOLDER, ROOT, available, set_version, sha256

#: The example files that both packages hold, in the folders of the repository.
EXAMPLES = ["matlab/guarded_pump.m", "matlab/proofsTest.m", "matlab/englib_test.m"]


def checksums(version: str, archives: Path) -> list[tuple[str, str, str]]:
    """The platforms of a release with the SHA-256 of their archives (.tar.xz, and .zip when the
    release has it, else an empty text), compared with the files."""
    out = []
    for platform, *_ in available(archives, version):
        row = [platform]
        for ext in (".tar.xz", ".zip"):
            archive = archives / f"englib-check-{version}-{platform}{ext}"
            if not archive.is_file():
                row.append("")
                continue
            expected = (archives / f"{archive.name}.sha256").read_text().split()[0]
            if sha256(archive) != expected:
                raise SystemExit(f"{archive.name}: SHA-256 differs from {archive.name}.sha256")
            row.append(expected)
        out.append(tuple(row))
    if not out:
        raise SystemExit(f"{archives}: no archive of release {version}")
    return out


def functions(dest: Path, version: str, sums: list[tuple[str, str, str]]) -> None:
    """Copies the functions and the examples to dest, with the release written in release.m."""
    shutil.copytree(ROOT / "matlab" / "+englib", dest / "+englib")
    release = dest / "+englib" / "+internal" / "release.m"
    set_version(release, version)
    empty = "checksums = cell(0, 3);"
    text = release.read_text()
    if text.count(empty) != 1:
        raise SystemExit(f"{release}: no line {empty!r}")
    rows = " ...\n".join(f"    '{p}', '{s}', '{z}';" for p, s, z in sums)
    release.write_text(text.replace(empty, f"checksums = {{ ...\n{rows} ...\n  }};"))
    examples = dest / "examples"
    for name in EXAMPLES:
        (examples / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / "examples" / name, examples / name)
    shutil.copytree(ROOT / "examples" / "stored-proofs", examples / "stored-proofs",
                    ignore=shutil.ignore_patterns("*.py", "__pycache__"))


def stage_matlab(version: str, sums: list, out: Path) -> None:
    """Writes matlab/toolbox/."""
    box = out / "matlab" / "toolbox"
    functions(box, version, sums)
    for name in [*LEGAL, "DISCLAIMER.md"]:
        shutil.copy(ROOT / name, box / name)
    shutil.copy(PACKAGES / "matlab" / "GettingStarted.m", box / "GettingStarted.m")


def stage_octave(version: str, date: str, sums: list, out: Path) -> Path:
    """Writes octave/englib-octave-VERSION.tar.gz, its .sha256 and octave/englib.yaml."""
    name = f"englib-octave-{version}"
    pkg = out / "octave" / name
    (pkg / "doc").mkdir(parents=True)
    functions(pkg / "inst", version, sums)
    for name_ in ("DESCRIPTION", "INDEX"):
        shutil.copy(PACKAGES / "octave" / name_, pkg / name_)
    set_version(pkg / "DESCRIPTION", version)
    set_date(pkg / "DESCRIPTION", date)
    shutil.copy(ROOT / "LICENSE", pkg / "COPYING")
    (pkg / "NEWS").write_text(
        f"Summary of important changes for version {version} ({date}):\n\n"
        f" * https://github.com/englib-community/Englib/releases/tag/v{version}\n")
    for f in ("NOTICE", "DISCLAIMER.md"):
        shutil.copy(ROOT / f, pkg / "doc" / f)

    def clean(info: tarfile.TarInfo) -> tarfile.TarInfo:
        """The same archive from the same files: no dates, owners or write bits for others."""
        info.mtime, info.uid, info.gid, info.uname, info.gname = 0, 0, 0, "", ""
        info.mode = 0o755 if info.isdir() else 0o644
        return info

    tgz = out / "octave" / f"{name}.tar.gz"
    with tgz.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as gz, \
            tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for path in sorted([pkg, *pkg.rglob("*")]):
            tar.add(path, arcname=str(path.relative_to(pkg.parent)), recursive=False,
                    filter=clean)
    shutil.rmtree(pkg)
    digest = sha256(tgz)
    tgz.with_name(f"{tgz.name}.sha256").write_text(f"{digest}  {tgz.name}\n")
    entry = out / "octave" / "englib.yaml"
    text = (PACKAGES / "octave" / "englib.yaml").read_text()
    entry.write_text(text.replace("SHA256", digest))
    set_version(entry, version)
    set_date(entry, date)
    return tgz


def set_date(path: Path, date: str) -> None:
    """Replaces the placeholder date in a file."""
    text = path.read_text()
    if "0000-00-00" not in text:
        raise SystemExit(f"{path}: no date to replace")
    path.write_text(text.replace("0000-00-00", date))


def release_date() -> str:
    """The date of the latest release, from CITATION.cff."""
    m = re.search(r'^date-released: "([0-9-]+)"', (ROOT / "CITATION.cff").read_text(), re.M)
    if not m:
        raise SystemExit("CITATION.cff has no date-released: use --date")
    return m.group(1)


def main() -> None:
    """Parses the command line and stages both packages."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--version", required=True, help="the release, such as 0.9.4")
    ap.add_argument("--archives", required=True, type=Path, help="folder of the archives")
    ap.add_argument("--out", required=True, type=Path, help="new folder for the packages")
    ap.add_argument("--date", default=None, help="date of the release (default: CITATION.cff)")
    args = ap.parse_args()
    if not re.fullmatch(r"\d+\.\d+\.\d+", args.version) or args.version == PLACEHOLDER:
        raise SystemExit(f"not a version: {args.version}")
    if args.out.exists():
        raise SystemExit(f"{args.out} exists")
    sums = checksums(args.version, args.archives)
    stage_matlab(args.version, sums, args.out)
    tgz = stage_octave(args.version, args.date or release_date(), sums, args.out)
    print(f"staged {args.version} in {args.out}: matlab/toolbox, octave/{tgz.name}")


if __name__ == "__main__":
    main()
