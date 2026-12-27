"""A pytest plugin: ``pytest --englib`` makes a test of each function with ``englib.proved``.

A test passes when the claim is proved. The environment variable ``ENGLIB_MODE`` says how, as for
the functions themselves: ``check`` for continuous integration. After the tests, one summary says
what was proved, also by calls of Englib inside other tests, and what the proofs assume.

pytest loads this file in every project where Englib is installed, so it imports nothing of Englib
until a file with a claim is found.
"""

from __future__ import annotations

import sys

import pytest


def pytest_addoption(parser):
    group = parser.getgroup("englib")
    group.addoption("--englib", action="store_true", default=False,
                    help="make a test of each function with englib.proved, in every Python file")
    parser.addini("englib", "always act as with --englib", type="bool", default=False)


def pytest_collect_file(file_path, parent):
    config = parent.config
    if file_path.suffix != ".py" or not (config.getoption("englib") or config.getini("englib")):
        return None
    try:
        text = file_path.read_bytes()       # a quick look, before anything is imported
    except OSError:
        return None
    if b"englib" not in text or b"proved(" not in text:
        return None
    return ClaimFile.from_parent(parent, path=file_path)


class ClaimFile(pytest.File):
    """A Python file with claims."""

    def collect(self):
        from englib._command import guards_of, load
        try:
            load(self.path)
        except (Exception, SystemExit) as e:
            raise self.CollectError(f"{self.path} cannot be imported: {type(e).__name__}: "
                                    f"{e}") from e
        for g in guards_of(self.path):
            yield Claim.from_parent(self, name=g.__name__ if g.__name__ != "fn" else g.name,
                                    guard=g)


class Claim(pytest.Item):
    """The claim of one function."""

    def __init__(self, *, guard, **kw):
        super().__init__(**kw)
        self.guard = guard

    def runtest(self):
        if self.guard._method:
            pytest.skip("a method, which is proved when it is used on an object")
        self.guard.prove()

    def repr_failure(self, excinfo, style=None):
        from englib import EnglibError
        if isinstance(excinfo.value, (EnglibError, TypeError, ValueError)):
            return f"{excinfo.type.__name__}: {excinfo.value}"
        return super().repr_failure(excinfo, style)

    def reportinfo(self):
        return self.path, self.guard.where[1] - 1, f"claim of {self.name}"


def _seen():
    """What Englib did in this process, or None if it was not used."""
    results = sys.modules.get("englib._results")
    if results is None:
        return None
    r = results.report()
    return {"proved": r.proved, "failed": r.failed, "assumed": r.assumed}


def pytest_sessionfinish(session):
    out = getattr(session.config, "workeroutput", None)     # a process of pytest-xdist
    if out is not None and (seen := _seen()):
        out["englib"] = seen


_workers = []


@pytest.hookimpl(optionalhook=True)
def pytest_testnodedown(node, error):
    if seen := getattr(node, "workeroutput", {}).get("englib"):
        _workers.append(seen)


def pytest_terminal_summary(terminalreporter):
    parts = [p for p in (_seen(), *_workers) if p]

    def lines(key):
        return list(dict.fromkeys(t for p in parts for t in p[key]))
    proved, failed = lines("proved"), lines("failed")
    if not proved and not failed:
        return
    terminalreporter.section("englib")
    old = sum("not checked again" in t for t in proved)
    terminalreporter.write_line(
        f"{len(proved)} claim{'s' * (len(proved) != 1)} proved" + (f" ({old} by a stored proof "
                                                                   "that was not checked again)"
                                          if old else "")
        + (f", {len(failed)} not proved" if failed else ""))
    if assumed := lines("assumed"):
        terminalreporter.write_line("assumed, to check by other means:")
        for a in assumed:
            terminalreporter.write_line(f"  - {a}")
