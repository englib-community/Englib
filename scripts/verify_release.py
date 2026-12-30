#!/usr/bin/env python3
"""After a release is published: is every package of it there, and is it the right one?

    python3 scripts/verify_release.py 0.9.9

Looks (read only, nothing is changed) at the GitHub release (not a draft, exactly one `.mltbx`
of the version, an archive and its SHA-256 for each system in `.tar.xz` and `.zip`, the Octave
and CMake packages), PyPI, npm, crates.io, Maven Central and the container image (it must be
public). Prints one line for each and exits with 1 if something is missing, with the command
that mends the usual cause (a macOS job that a runner cancelled: `gh run rerun ID --failed`).
Maven Central only shows a package after a person has approved it in the Central Portal:
that is reported as waiting, and is not an error.
"""
import json
import sys
import urllib.error
import urllib.request

OWNER = "englib-community"
REPO = "Englib"
PLATFORMS = ["linux-x86_64", "linux-aarch64", "macos-arm64", "windows-x86_64"]
NPM_PLATFORMS = ["linux-x64", "linux-arm64", "darwin-arm64", "win32-x64"]
USER_AGENT = "englib-verify-release"


def get(url: str, headers: dict | None = None):
    """The body of a URL (bytes), or the HTTP status code (int) if it is not 200."""
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, **(headers or {})})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.read()
    except urllib.error.HTTPError as e:
        return e.code
    except urllib.error.URLError as e:
        return str(e.reason)


def github_release(version: str) -> list[str]:
    """What is wrong with the GitHub release v<version>."""
    body = get(f"https://api.github.com/repos/{OWNER}/{REPO}/releases/tags/v{version}")
    if isinstance(body, (int, str)):
        return [f"no published release v{version} ({body})"]
    rel = json.loads(body)
    names = {a["name"] for a in rel["assets"]}
    bad = []
    if rel.get("draft"):
        bad.append("the release is a draft")
    mltbx = sorted(n for n in names if n.endswith(".mltbx"))
    if mltbx != [f"Englib-{version}.mltbx"]:
        bad.append(f"the toolbox: expected Englib-{version}.mltbx alone, found {mltbx}")
    for p in PLATFORMS:
        for ext in (".tar.xz", ".zip"):
            f = f"englib-check-{version}-{p}{ext}"
            for n in (f, f + ".sha256"):
                if n not in names:
                    bad.append(f"missing {n}")
    for n in (f"englib-octave-{version}.tar.gz", f"englib-cmake-{version}.tar.gz"):
        if n not in names:
            bad.append(f"missing {n}")
    return bad


def pypi(version: str) -> list[str]:
    """What is wrong with the PyPI packages."""
    return [f"{p} {version} is not on PyPI" for p in ("englib-cert", "englib-check")
            if isinstance(get(f"https://pypi.org/pypi/{p}/{version}/json"), (int, str))]


def npm(version: str) -> list[str]:
    """What is wrong with the npm packages."""
    names = ["cert", "check"] + [f"check-{p}" for p in NPM_PLATFORMS]
    return [f"@englib/{n} {version} is not on npm" for n in names
            if isinstance(get(f"https://registry.npmjs.org/@englib%2f{n}/{version}"), (int, str))]


def crates(version: str) -> list[str]:
    """What is wrong with the crates (the platform crates are `englib-check-<platform>`)."""
    names = ["englib-cert", "englib-check"]
    return [f"crate {n} {version} is not on crates.io" for n in names
            if isinstance(get(f"https://crates.io/api/v1/crates/{n}/{version}"), (int, str))]


def maven(version: str) -> list[str]:
    """Maven Central: only a person's approval in the Central Portal puts a package there."""
    base = "https://repo1.maven.org/maven2/io/github/englib-community"
    return [f"{n} {version} is not on Maven Central yet (approve it in the Central Portal)"
            for n in ("englib-cert", "englib-check")
            if isinstance(get(f"{base}/{n}/{version}/{n}-{version}.pom"), (int, str))]


def image(version: str) -> list[str]:
    """What is wrong with the container image."""
    repo = f"{OWNER}/englib-check"
    tok = get(f"https://ghcr.io/token?scope=repository:{repo}:pull")
    token = None if isinstance(tok, (int, str)) else json.loads(tok).get("token")
    if not token:
        return [f"ghcr.io/{repo} is not public (or does not exist): a new package is private; "
                "make it public in the settings of the package (Change visibility)"]
    accept = ("application/vnd.oci.image.index.v1+json, application/vnd.oci.image.manifest.v1+json,"
              " application/vnd.docker.distribution.manifest.v2+json")
    r = get(f"https://ghcr.io/v2/{repo}/manifests/{version}",
            {"Authorization": f"Bearer {token}", "Accept": accept})
    return [f"image {repo}:{version} not found ({r})"] if isinstance(r, (int, str)) else []


CHECKS = [("GitHub release", github_release, True), ("PyPI", pypi, True), ("npm", npm, True),
          ("crates.io", crates, True), ("Maven Central", maven, False),
          ("container image", image, True)]


def main() -> int:
    """Runs every check; the exit status is 1 if a required one fails."""
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    version = sys.argv[1].lstrip("v")
    failed = False
    for name, check, required in CHECKS:
        bad = check(version)
        if not bad:
            print(f"ok       {name}")
        else:
            print(f"{'MISSING ' if required else 'waiting '} {name}")
            for line in bad:
                print(f"           {line}")
            failed = failed or required
    if failed:
        print("\nA macOS job cancelled by its runner is the usual cause: `gh run list --limit 20` "
              f"for the runs of v{version}, then `gh run rerun ID --failed`.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
