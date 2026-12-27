"""Tests of the command ``englib`` and of the pytest plugin, with a stand-in for the checker."""

import contextlib
import importlib.metadata
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib import _command, _proved, _results  # noqa: E402
from englib_cert import CheckResult  # noqa: E402

BEAM = """
import englib

@englib.proved(w=(1, 2), ensures=lambda s: s <= {limit})
def stress(w):
    return {factor} * w
"""


def says(ok):
    def check(certs, **_):
        import hashlib
        out = []
        for c in certs:
            raw = json.dumps(c).encode() if isinstance(c, dict) else Path(c).read_bytes()
            out.append(CheckResult("x", ok, None if ok else "no", summary="fine",
                                   evidence_needed=["the model is right"],
                                   raw={"sha256": hashlib.sha256(raw).hexdigest()}))
        return out
    return mock.patch("englib_cert.check", check)


class Command(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        for patch in (mock.patch.object(sys, "path", list(sys.path)), says(True),
                      mock.patch.dict(os.environ)):
            patch.__enter__()
            self.addCleanup(patch.__exit__, None, None, None)
        for k in ("ENGLIB_MODE", "ENGLIB_PROOFS"):
            os.environ.pop(k, None)

    def write(self, name, text=BEAM, **k):
        file = self.dir / name
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(textwrap.dedent(text.format(**{"limit": 9, "factor": 2, **k})))
        return file

    def run_(self, *args):
        """Run the command as a new process would: with no module imported."""
        for m in [m for m, v in sys.modules.items()
                  if str(getattr(v, "__file__", "") or "").startswith(str(self.dir))]:
            del sys.modules[m]
        _results.guards.clear()
        _proved._files.clear()
        importlib.invalidate_caches()
        sys.dont_write_bytecode = True
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = _command.main([str(a) for a in args])
        return status, out.getvalue()

    def test_the_life_of_a_proof(self):
        file = self.write("beam.py")
        self.assertEqual(self.run_("status", self.dir)[0], 1)
        self.assertEqual(self.run_("check", self.dir)[0], 1)
        status, out = self.run_("prove", self.dir)
        self.assertEqual(status, 0, out)
        self.assertIn("the model is right", out)
        for action in ("status", "check"):
            self.assertEqual(self.run_(action, file)[0], 0)
        with says(False):
            self.assertEqual(self.run_("status", file)[0], 0)
            self.assertEqual(self.run_("check", file)[0], 1)
        self.write("beam.py", factor=3)
        status, out = self.run_("status", file)
        self.assertEqual((status, "OUT OF DATE beam.stress" in out), (1, True), out)
        self.assertEqual(self.run_("check", file)[0], 1)
        self.assertEqual(self.run_("prove", file)[0], 0)
        self.assertEqual(self.run_("check", file)[0], 0)
        (cert,) = (self.dir / "englib_proofs").glob("*.cert.json")
        cert.write_text("{}")
        for action in ("status", "check"):
            self.assertEqual(self.run_(action, file)[0], 1)

    def test_nothing_is_a_success(self):
        self.write("plain.py", "x = 1\n")
        self.assertEqual(self.run_("check", self.dir)[0], 2)
        self.assertEqual(self.run_("check", self.dir / "none")[0], 2)
        self.write("method.py", """
            import englib
            class A:
                @englib.proved(x=(0, 1), ensures=lambda y: y <= 3)
                def f(self, x): return x
            """)
        self.assertEqual(self.run_("prove", self.dir)[0], 2)

    def test_undecided(self):
        self.write("beam.py")
        for name, text in [("broken.py", "import englib, nothing_like_this  # englib.proved(\n"),
                           ("leaves.py", "import englib, sys; sys.exit(0)  # englib.proved(\n"),
                           ("odd.py", BEAM.replace("{factor} * w", "w // 2"))]:
            file = self.write(name, text)
            status, out = self.run_("prove", self.dir, "-q")
            self.assertEqual((status, "UNDECIDED" in out, "1 proved" in out), (2, True, True), out)
            file.unlink()
        with mock.patch("englib_cert.check", side_effect=RuntimeError("no checker")):
            (self.dir / "englib_proofs" / "beam.stress.json").unlink()
            self.assertEqual(self.run_("prove", self.dir)[0], 2)

    def test_names(self):
        """Files of one name in two folders, and packages, keep apart; proofs are named as in
        use."""
        self.write("a/beam.py")
        self.write("b/beam.py", factor=4)
        self.write("pkg/__init__.py", "")
        self.write("pkg/sub/__init__.py", "")
        self.write("pkg/sub/beam.py", "from .base import K\n" + BEAM, factor="K")
        self.write("pkg/sub/base.py", "K = 1\n")
        status, out = self.run_("prove", self.dir)
        self.assertEqual((status, "3 proved" in out), (0, True), out)
        self.assertTrue((self.dir / "pkg/sub/englib_proofs/pkg.sub.beam.stress.json").exists())
        self.assertTrue((self.dir / "b/englib_proofs/beam.stress.json").exists())
        self.assertEqual(self.run_("check", self.dir)[0], 0)
        self.write("b/beam.py", BEAM.replace("stress", "force"))
        status, out = self.run_("status", self.dir / "b")
        self.assertEqual((status, "LEFT OVER" in out), (1, True), out)


@unittest.skipIf(importlib.util.find_spec("pytest") is None, "needs pytest")
class Plugin(unittest.TestCase):
    def pytest(self, folder, *args, **env):
        # an installed package has loaded the plugin already
        known = any(e.name == "englib" for e in importlib.metadata.entry_points(group="pytest11"))
        load = [] if known else ["-p", "englib_pytest"]
        return subprocess.run(
            [sys.executable, "-m", "pytest", *load, "-p", "no:cacheprovider", *args],
            cwd=folder, capture_output=True, text=True,
            env={**os.environ, "PYTHONPATH": str(ROOT / "python"), "PYTHONDONTWRITEBYTECODE": "1",
                 "ENGLIB_MODE": "", **env})

    def test_plugin(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            (folder / "conftest.py").write_text(textwrap.dedent("""
                import sys
                def pytest_runtest_setup():
                    if "englib" in sys.modules:
                        import englib_cert
                        from englib_cert import CheckResult
                        englib_cert.check = lambda certs, **k: [CheckResult(
                            "x", True, summary="fine", evidence_needed=["the model is right"],
                            raw={}) for _ in certs]
                """))
            (folder / "test_usual.py").write_text(
                "import sys\ndef test_light(): assert 'englib_cert' not in sys.modules\n")
            r = self.pytest(folder)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr[-1500:])
            self.assertNotIn("englib ==", r.stdout)
            (folder / "beam.py").write_text(BEAM.format(limit=9, factor=2))
            r = self.pytest(folder)
            self.assertIn("1 passed", r.stdout)             # the claims are not asked for
            r = self.pytest(folder, "--englib", "beam.py", ENGLIB_MODE="check")
            self.assertEqual((r.returncode, "StaleProof" in r.stdout), (1, True), r.stdout)
            r = self.pytest(folder, "--englib", "beam.py")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            for text in ("1 passed", "1 claim proved", "the model is right"):
                self.assertIn(text, r.stdout)
            (folder / "beam.py").write_text(BEAM.format(limit=9, factor="nothing"))
            r = self.pytest(folder, "--englib", "beam.py")
            self.assertEqual(r.returncode, 1, r.stdout)
            (folder / "beam.py").write_text("import nothing  # englib.proved(\n")
            r = self.pytest(folder, "--englib", "beam.py")
            self.assertNotEqual(r.returncode, 0, r.stdout)


if __name__ == "__main__":
    unittest.main()
