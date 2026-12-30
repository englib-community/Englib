# Language packages

**You want to use Englib in your language?** Take the package, and read its page:

| Language | Package | Page |
|---|---|---|
| Python | `englib-cert`, `englib-check` on PyPI | [python](../python/README.md) |
| JavaScript, TypeScript | `@englib/cert`, `@englib/check` on npm | [npm](npm/cert/README.md) |
| Rust | `englib-cert`, `englib-check` on crates.io | [cargo](cargo/englib-cert/README.md) |
| Java | `io.github.englib-community:englib-cert` on Maven Central | [maven](maven/README.md) |
| C++, Fortran with CMake | an archive on each GitHub release | [cmake](cmake/README.md) |
| Fortran with fpm | a git dependency | [fpm](fpm/README.md) |
| MATLAB, Octave | the folder [`matlab`](../matlab); packages are in preparation | [octave](octave/README.md) |

[Other languages](../docs/other-languages.md) shows an example in each. The rest of this page is for the people who make the
packages.

## What each folder holds

The packages that bring the native checker and the certificate helpers to other languages than
Python (`python/`). Each holds the program of the GitHub release of its version, checked against
the SHA-256 published with it; nothing here builds the checker.

- `npm/`: `@englib/check` (finds the package of the platform), `@englib/cert` (compiled from
  `examples/typescript/englib.ts`). The platform packages are written by `stage.py`.
- `cargo/`: `englib-check` (library and command), `englib-cert` (from
  `examples/rust/src/englib.rs`). The platform crates are written by `stage.py`.
- `maven/`: `io.github.englib-community:englib-check` (`check/`, with one classifier jar per
  platform) and `englib-cert` (from `examples/java/englib/Englib.java`), built with their POMs,
  sources, javadoc, checksums and signatures by `maven/build.py`; `maven/README.md` is its guide.
- `cmake/`: the CMake package `englib-cmake-X.Y.Z.tar.gz`, attached to each GitHub release:
  `englib::check` (the checker of the build machine, downloaded when the project is configured
  and checked against the SHA-256 written in the package), `englib::cert` (from
  `examples/cpp/englib.hpp`) and `englib::cert_fortran` (from `examples/fortran/englib.f90`).
- `fpm/`: the Fortran helper as an fpm package (the manifest is `fpm.toml` at the root, as git
  dependencies need it); fpm brings no program, so the checker comes from another package.
- `matlab/`: the MATLAB toolbox `Englib-X.Y.Z.mltbx`, from `matlab/+englib` and a few examples.
  `stage_matlab.py` stages its files, `matlab/buildToolbox.m` packs them (MATLAB R2023a or later).
  `.github/workflows/matlab.yml`, started by hand, tests the functions in several releases of
  MATLAB on Linux and Windows, then builds the toolbox.
- `octave/`: the Octave package `englib-octave-X.Y.Z.tar.gz` from the same functions, and
  `englib.yaml`, its entry for the list of Octave packages. `stage_matlab.py` makes both, and
  `octave/try.sh` installs and tests the archive. These two packages hold no program (the MATLAB
  File Exchange refuses them): the user calls `englib.setup`, which downloads the checker of the
  same release and compares its SHA-256 with the one written in the package.

The versions here are `0.0.0`: `python3 packages/stage.py --version X.Y.Z --archives DIR --out
OUT` writes the packages of release X.Y.Z from its archives (`scripts/release_archives.sh`
downloads them). `.github/workflows/npm.yml`, `crates.yml`, `maven.yml` and `cmake.yml` do this,
test the packages on each platform and publish them when the GitHub release is published
(`cmake.yml` attaches the CMake package to the release).

## MATLAB and Octave: the first publication, by hand

```bash
scripts/release_archives.sh X.Y.Z archives
python3 packages/stage_matlab.py --version X.Y.Z --archives archives --out out
packages/octave/try.sh out/octave/englib-octave-X.Y.Z.tar.gz       # needs Octave
```

1. **The order of a release matters.** File Exchange reads a GitHub release when it is published, and
   serves the `.mltbx` only if that file is attached by then; one attached later is not used (the
   entry then fails to build, or serves the zip of the source). So: push the tag (`checker.yml` makes
   the release, a draft, with the archives); start `matlab.yml` by hand with the version and
   `attach` checked (it tests several releases of MATLAB on Linux and Windows, builds the `.mltbx`
   and the Octave archive, and uploads both to the draft, refusing a release that is published
   already); publish the release; then start `matlab.yml` again without `attach`, which tests
   `englib.setup` on the real download (a draft has none).
   Last, `python3 scripts/verify_release.py X.Y.Z` (or the workflow `verify-release.yml`) lists what
   is missing among the GitHub release, PyPI, npm, crates.io, Maven Central and the image. A macOS job
   that a runner cancelled is the usual cause: `gh run rerun ID --failed`.
2. **Both files are on the release**: `Englib-X.Y.Z.mltbx` (the only `.mltbx`, with the version of
   the release) and `englib-octave-X.Y.Z.tar.gz`, the same bytes as those whose SHA-256 is in
   `englib.yaml`. The checker archives of each system (`.tar.xz`, and `.zip` for MATLAB, which opens
   it with its own `unzip`) stay on the release: `englib.setup` needs them.
3. **File Exchange** (https://www.mathworks.com/matlabcentral/fileexchange/), once: sign in with a
   MathWorks account, press Publish, connect the GitHub repository and choose GitHub Releases.
   Connect it rather than upload the file: a file that is uploaded must have a BSD license, and
   Englib has Apache-2.0. Later releases are taken over by themselves when the `.mltbx` is attached;
   its version must be that of the release.
4. **Octave packages** (https://github.com/gnu-octave/packages), once: open a pull request that adds
   `out/octave/englib.yaml` as `packages/englib.yaml`. For a later release, another one that adds
   the new version at the top of `versions`.
