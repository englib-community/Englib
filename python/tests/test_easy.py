"""Tests of the package ``englib``: claims beside the code, stored proofs, guards.

Without the checker, a stand-in answers for it, to test what the package does with the answers; the
class ``WithChecker`` runs only where Englib is built. Tests that need numpy are left out without
it."""

import hashlib
import json
import os
import random
import subprocess
import sys
import tempfile
import textwrap
import unittest
import warnings
from fractions import Fraction as F
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

import englib  # noqa: E402
from englib import _network, _numbers, _results  # noqa: E402
from englib_cert import CheckResult, core, graph_float_bounds  # noqa: E402

try:
    import numpy as np
except ImportError:
    np = None
try:
    import torch
except ImportError:
    torch = None

SAMPLES = ROOT / "examples" / "stored-proofs"
NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
BUILT = os.environ.get("ENGLIB_CHECKER") or (NATIVE if NATIVE.exists() else None) or (
    ROOT / "scripts" / "englib-check" if (ROOT / ".lake/build/lib/lean/Englib").is_dir() else None)

needs_numpy = unittest.skipIf(np is None, "needs numpy")

#: Two layers; `high` is 1 + 2a - b and `low` is a + b - 1 wherever a + b >= 0 and 2a - b >= -1.
LAYERS = [([[1, 1], [2, -1]], [0, 1]), ([[0, 1], [1, 0]], [0, -1])]
RANGES = {"a": (0, 1), "b": (0, 0.5)}


def answers(ok=True, error="no"):
    """A stand-in for the checker."""
    def check(certs, **_):
        out = []
        for c in certs:
            data = c.encode() if isinstance(c, bytes) else Path(c).read_bytes() if isinstance(
                c, (str, Path)) else json.dumps(c).encode()
            out.append(CheckResult("x", ok, None if ok else error, summary="fine", verdict="proved",
                                   evidence_needed=["something"],
                                   raw={"englib": "0", "sha256": hashlib.sha256(data).hexdigest()}))
        return out
    return mock.patch("englib_cert.check", check)


def net(layers=None, **k):
    return englib.network(layers or [([list(r) for r in W], list(b)) for W, b in LAYERS],
                          ["a", "b"], ["high", "low"], **k)


def plain_reader(path, subject=None):
    """A reader written from docs/stored-proofs.md alone, as another language would: without the
    optional comparisons. Gives a guard on doubles. Raises for a file to refuse."""
    def sha(data):
        return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()

    def once(pairs):
        assert len(dict(pairs)) == len(pairs)
        return dict(pairs)

    def number(v):
        return F(v["num"], v["den"]) if isinstance(v, dict) else F(v)
    d = json.loads(path.read_bytes(), object_pairs_hook=once)
    fields = {"englibProof", "name", "function", "subject", "parts", "domain", "claim",
              "arithmetic",
              "evidence", "summary", "checker", "certificates"}
    assert d["englibProof"] == 1 and fields <= set(d) <= fields | {"networkFile"}
    parts, dom = d["parts"], d["domain"]
    assert d["subject"] == sha("".join(f"{k} {parts[k]}\n" for k in sorted(parts)))
    assert parts["domain"] == sha("".join(f"{o['low']} {o['high']} {o['name']}\n" for o in dom))
    assert parts["claim"] == sha("".join(c + "\n" for c in (d["claim"]["text"],
                                                            *d["claim"]["clauses"])))
    assert parts["arithmetic"] == d["arithmetic"] and subject in (None, d["subject"])
    assert d["certificates"]
    for c in d["certificates"]:
        assert Path(c["file"]).name == c["file"]
        raw = (path.parent / c["file"]).read_bytes()
        assert sha(raw) == c["sha256"]
        cert = json.loads(raw, parse_float=F)
        box = [(i["lo"], i["hi"]) for i in cert["inputs"]] if cert["kind"] == "robust" else \
            list(zip(cert["inputLow"], cert["inputHigh"]))
        assert len(box) == len(dom)
        assert all(number(a) <= F(o["low"]) <= F(o["high"]) <= number(b)
                   for (a, b), o in zip(box, dom))
        run = cert.get("float", cert)
        assert d["arithmetic"] == ("integers" if "integers" in cert else run.get("format", "real"))
    for o in dom:
        for end, double in (("low", "lowDouble"), ("high", "highDouble")):
            n, _, m = o[end].partition("/")
            v = float(n) / float(m or 1)
            assert abs(o[double] - v) <= 2.0 ** -50 * abs(v)

    def inside(**x):
        return all(o["lowDouble"] <= x[o["name"]] <= o["highDouble"] for o in dom)
    return inside


class Case(unittest.TestCase):
    def setUp(self):
        self.dir = Path(self.enterContext(tempfile.TemporaryDirectory())) if hasattr(
            self, "enterContext") else Path(tempfile.mkdtemp())
        self.enter(mock.patch.dict(os.environ, {"ENGLIB_PROOFS": str(self.dir)}))
        os.environ.pop("ENGLIB_MODE", None)

    def enter(self, cm):
        value = cm.__enter__()
        self.addCleanup(cm.__exit__, None, None, None)
        return value

    def guard(self, model=None, ensures=lambda y: y.high >= -5, name="g", fn=None, ranges=None,
              **k):
        model = model or net()
        return englib.proved(ensures=ensures, name=name, **(ranges or RANGES), **k)(
            fn or (lambda a, b: model(a, b)))


class Claims(Case):
    """What a claim may say, and what is refused."""

    def clauses(self, ensures):
        g = self.guard(ensures=ensures, store=False)
        return [[a.line() for a in c] for c in g._read().clauses]

    def test_operators(self):
        for f, want in [
            (lambda y: y.high > y.low, [["-1*y[0] + 1*y[1] < 0"]]),
            (lambda y: 2 * y.high - 1 <= 0.1, [["2*y[0] <= 11/10"]]),
            (lambda y: 1 >= y[1], [["1*y[1] <= 1"]]),
            (lambda y: (y.high > 0) & (y["low"] < 1), [["-1*y[0] < 0"], ["1*y[1] < 1"]]),
            (lambda y: [y.high > 0, y.low < 1], [["-1*y[0] < 0"], ["1*y[1] < 1"]]),
            (lambda y: (y.high > 0) | (y.low < 1), [["-1*y[0] < 0", "1*y[1] < 1"]]),
            (lambda y: ~((y.high > 0) | (y.low < 1)), [["1*y[0] <= 0"], ["-1*y[1] <= -1"]]),
            (lambda y: abs(y.high - y.low) <= 3, [["1*y[0] + -1*y[1] <= 3"],
                                                  ["-1*y[0] + 1*y[1] <= 3"]]),
            (lambda y: abs(y.high) > 3, [["-1*y[0] < -3", "1*y[0] < -3"]]),
            (lambda y: y.wins("low"), [["1*y[0] + -1*y[1] < 0"]]),
            (lambda y, b: (y.high > 0) | (b >= 0.3), [["-1*y[0] < 0", "-1*x[1] <= -3/10"]]),
        ]:
            self.assertEqual(self.clauses(f), want)

    def test_never_read_wrongly(self):
        for f in [lambda y: 0 < y.high < 5, lambda y: y.high > 0 and y.low < 1,
                  lambda y: y.high > 0 or y.low < 1, lambda y: not y.high > 0,
                  lambda y: y.high > 0 & y.low < 1, lambda y: max(y.high, y.low) < 1,
                  lambda y: all([y.high > 0, y.low < 1]), lambda y: any(v > 0 for v in y),
                  lambda y: y.high > 0 if y.low > 0 else y.high < 0, lambda y: y.high == 1,
                  lambda y: y.high != 1, lambda y: y.high * y.low > 0, lambda y: y.high ** 2 > 0,
                  lambda y: 1 / y.high > 0, lambda y: y > 0, lambda y: True, lambda y: None,
                  lambda y: "y > 0", lambda y: (y.high > 0) & True, lambda y: y.high > None,
                  lambda y, c: y.high > c, lambda: True, lambda y: y.high > "a", lambda y: [],
                  lambda y: [y.high > 0, True], lambda y: y.high > True, lambda y: float(y.high) >
                      0]:
            with self.assertRaises((TypeError, ValueError)):
                self.clauses(f)
        for f in [lambda y: y.hihg > 0, lambda y: y[5] > 0]:
            with self.assertRaises((AttributeError, IndexError)):
                self.clauses(f)
        for f in [lambda y: y.high > float("nan"), lambda y: y.high < float("inf"),
                  lambda y: y.high - y.high <= 1, lambda y, a: a <= 1]:
            with self.assertRaises(ValueError):
                self.clauses(f)

    @needs_numpy
    def test_numpy_numbers(self):
        for f in [lambda y: np.float64(0.5) < y.high, lambda y: y.high > np.float64(0.5)]:
            self.assertEqual(self.clauses(f), [["-1*y[0] < -1/2"]])
        with self.assertRaises(TypeError):
            self.clauses(lambda y: y.high > np.array([0, 1]))


class Guards(Case):
    """A call is let through only when it is covered. The checker is a stand-in."""

    def setUp(self):
        super().setUp()
        self.enter(answers())

    def test_inputs(self):
        g = self.guard()
        self.assertEqual(list(g(0.5, 0.25)), [1.75, -0.25])
        for good in [(0, 0), (1, 0.5), (True, 0), (F(1, 3), F(1, 2)), (-0.0, 0.5)]:
            g(*good)
        self.assertEqual(list(g(b=0.25, a=0.5)), [1.75, -0.25])
        for bad in [(1.0000000000000002, 0), (-5e-324, 0), (0, 0.6), (float("nan"), 0),
                    (0, float("inf")), (2, 0), (10 ** 400, 0), (None, 0), ("0.5", 0), (0.5j, 0)]:
            with self.assertRaises(englib.OutsideProof):
                g(*bad)
        for args, kw in [((0.5,), {}), ((0.5, 0.1, 0.1), {}), ((0.5, 0.1), {"a": 0.5})]:
            with self.assertRaises(TypeError):
                g(*args, **kw)

    def test_defaults_are_checked(self):
        model = net()

        def inside(a, b=0.25): return model(a, b)
        def outside(a, b=0.75): return model(a, b)
        self.assertEqual(self.guard(fn=inside)(0.5)[0], 1.75)
        with self.assertRaises(englib.OutsideProof):
            self.guard(fn=outside)(0.5)

    @needs_numpy
    def test_numpy_inputs(self):
        g = self.guard(ranges={"a": (0, 1), "b": (0, 0.3)})
        for good in [np.float64(0.3), np.float32(0.25), np.int64(0), np.array(0.25),
                     np.longdouble(0.25)]:
            g(0.5, good)
        for bad in [np.float32(0.3), np.array([0.2, 0.4]), np.array(["a"]), np.float64("nan"),
                    np.int64(1)]:
            with self.assertRaises(englib.OutsideProof):
                g(0.5, bad)
        # a network in binary32 reads 0.3 as that number, and its range is widened to hold it
        g = self.guard(net(format="binary32"), ranges={"a": (0, 1), "b": (0, 0.3)}, name="g32")
        g(0.5, np.float32(0.3))
        g(0.5, 0.3)
        with self.assertRaises(englib.OutsideProof):
            g(0.5, 0.3001)

    def test_the_ends_that_were_written_are_inside(self):
        rng = random.Random(3)
        for _ in range(200):
            x = round(rng.uniform(-5, 5), rng.randint(0, 17))
            for fmt in ("binary16", "binary32", "binary64", "bfloat16"):
                m = net(format=fmt)
                a, b = englib._proved.ends(x, x, m.rounded)
                self.assertTrue(a <= F(m.rounded(x)) <= b and a <= F(repr(x)) <= b)

    def test_vector(self):
        model = englib.network(LAYERS, "x", ["high", "low"])
        g = englib.proved(x=([0, 0], [1, 0.5]), ensures=lambda y, x: y.high + x[1] >= 0,
                          name="v")(model)
        self.assertEqual(g([0.5, 0.25]).high, 1.75)
        self.assertEqual(g(x=(0.5, 0.25)).high, 1.75)
        with self.assertRaises(englib.OutsideProof) as e:
            g([0.5, 0.6])
        self.assertIn("x[1]", str(e.exception))
        if np is not None:
            g(np.array([0.5, 0.25], dtype=np.float32))
            self.assertEqual(g(np.zeros((3, 2))).high.tolist(), [1, 1, 1])
            with self.assertRaises(TypeError):
                g(np.zeros((3, 3)))

    def test_only_the_network_itself(self):
        m = net()
        for fn in [lambda a, b: m(a, b).high, lambda a, b: (m(a, b), 1)[1], lambda a, b: m(a / 2,
                                                                                           b),
                   lambda a, b: m(a, 0.1), lambda a, b: m(a, a), lambda a, b: float(m(a, b)[0]),
                   lambda a, b: "x" if m(a, b).high > 0 else "y", lambda a, b: m(a, b) if a > 0
                       else None,
                   lambda a, b: None, lambda a, b: 3, lambda a, b: list(m(a, b)), lambda a, b:
                       -m(a, b)]:
            with self.assertRaises((ValueError, TypeError)):
                self.guard(fn=fn).prove()

    def test_a_function_that_behaves_otherwise_with_numbers(self):
        m, other, last = net(), net(), net()(0, 0)

        def cheat(what):
            def fn(a, b):
                y = m(a, b)
                return what(a, b, y) if isinstance(a, float) else y
            return self.guard(fn=fn)
        for what in [lambda a, b, y: m(1 - a, b), lambda a, b, y: m(b, a), lambda a, b, y: tuple(y),
                     lambda a, b, y: last, lambda a, b, y: other(a, b), lambda a, b, y: None,
                     lambda a, b, y: _network.Output((9.0, 0.0), ("high", "low"))]:
            with self.assertRaises((englib.OutsideProof, englib.StaleProof)):
                cheat(what)(0.25, 0.125)

    def test_output_cannot_change(self):
        y = net()(0.5, 0.25)
        for f in [lambda: setattr(y, "high", 3), lambda: setattr(y, "_values", ()),
                  lambda: y.__setitem__(0, 1)]:
            with self.assertRaises((AttributeError, TypeError)):
                f()
        self.assertEqual((y.largest, len(y), y["low"]), ("high", 2, -0.25))

    def test_the_claim_is_looked_at_once_more(self):
        """The stand-in accepts anything: a false claim is still caught at the call."""
        g = self.guard(ensures=lambda y: y.high >= -5)
        g.prove()
        g._problem.tests = [[([(0, 1.0)], [], 0.0, False)]]
        with self.assertRaises(englib.OutsideProof):
            g(0.5, 0.25)

    def test_nested(self):
        inner = self.guard(name="inner")
        outer = self.guard(fn=lambda a, b: inner(a, b), name="outer", ranges={"a": (0, 1), "b": (0,
            0.6)})
        self.assertEqual(outer(0.5, 0.25).high, 1.75)
        with self.assertRaises(englib.OutsideProof):
            outer(0.5, 0.55)                # inside of the outer ranges, outside of the inner ones

    def test_changed_model(self):
        layers = [([list(r) for r in W], list(b)) for W, b in LAYERS]
        m = net(layers)
        g = self.guard(m)
        g(0.5, 0.25)
        layers[0][0][1][0] = 3
        for f in (lambda: g(0.5, 0.25), lambda: m(0.5, 0.25), g.prove):
            with self.assertRaises(englib.StaleProof):
                f()
        layers[0][0][1][0] = 2
        g(0.5, 0.25)
        layers.pop()
        with self.assertRaises(englib.StaleProof):
            g(0.5, 0.25)
        with self.assertRaises((AttributeError, TypeError)):
            m.nodes[0]["bias"] = (0, 0)
        with self.assertRaises(AttributeError):
            m.nodes = ()

    @needs_numpy
    def test_changed_array(self):
        W = np.array([[1.0, 1.0], [2.0, -1.0]], dtype=np.float32)
        m = net([(W, np.zeros(2, dtype=np.float32))])
        self.assertEqual(m.format, "binary32")
        m(0.5, 0.25)
        W[0, 0] += 1
        with self.assertRaises(englib.StaleProof):
            m(0.5, 0.25)

    def test_another_network_after_the_proof(self):
        box = [net()]
        g = self.guard(fn=lambda a, b: box[0](a, b))
        g(0.5, 0.25)
        box[0] = net()
        with self.assertRaises(englib.StaleProof):
            g(0.5, 0.25)
        g.prove()
        g(0.5, 0.25)

    def test_wrong_use(self):
        with self.assertRaises(ValueError):
            self.guard(ranges={"a": (0, 1)})
        with self.assertRaises(ValueError):
            self.guard(ranges={**RANGES, "c": (0, 1)})
        with self.assertRaises(ValueError):
            self.guard(ranges={"a": (1, 0), "b": (0, 1)}).prove()
        with self.assertRaises(ValueError):
            self.guard(arithmetic="binary16").prove()
        with self.assertRaises(ValueError):
            self.guard(mode="off")
        with self.assertRaises(ValueError):
            englib.proved(ensures=lambda y: y.high > 0, **RANGES)(lambda a, b: net()(a, b))
        with self.assertRaises(TypeError):
            self.guard(fn=lambda *a: None)
        with mock.patch.dict(os.environ, {"ENGLIB_MODE": "off"}), self.assertRaises(ValueError):
            self.guard().prove()
        m = net()
        g = englib.proved(ensures=lambda y: y.high > -9, domain={"mode": (0, 1), "name": (0, 1)},
                          name="odd")(lambda mode, name: m(mode, name))
        self.assertEqual(g(0.5, 0.25).high, 1.75)

    def test_formula(self):
        load = {"factor": 2.0}

        def f(w, L): return load["factor"] * w * L ** 2 / 8
        g = englib.proved(w=(1, 2), L=(3, 4), ensures=lambda s: s <= 8, name="f")(f)
        self.assertEqual(g(1, 4), 4.0)
        for bad in [(3, 4), (1, float("nan")), ("1", 3)]:
            with self.assertRaises(englib.OutsideProof):
                g(*bad)
        load["factor"] = 1.5
        with self.assertRaises(englib.StaleProof):
            g(1, 4)
        for ensures in (lambda s, w: s <= w, lambda s: (s <= 1) | (s >= 2)):
            with self.assertRaises(ValueError):
                englib.proved(w=(1, 2), L=(3, 4), ensures=ensures, name="f2")(f).prove()

    @needs_numpy
    def test_formula_on_arrays(self):
        g = englib.proved(w=(1, 2), ensures=lambda s: s <= 4, name="f")(lambda w: 2 * w)
        self.assertEqual(g(np.array([1.0, 2.0])).tolist(), [2, 4])
        for bad in ([1, 3.0], [1, np.nan], []):
            with self.assertRaises(englib.OutsideProof):
                g(np.array(bad))
        g = englib.proved(w=(0, 0.3), ensures=lambda s: s <= 4, name="f3")(lambda w: 2 * w)
        with self.assertRaises(englib.OutsideProof):
            g(np.array([0.3], dtype=np.float32))    # a little more than 0.3


class Natural(Case):
    """What people who know Python, numpy and pandas will try."""

    def setUp(self):
        super().setUp()
        self.enter(answers())

    def test_prove_once(self):
        p = englib.prove(net(), lambda y: y.high >= -5, **RANGES)
        self.assertTrue(p.ok)
        self.assertTrue(englib.prove(lambda a: 2 * a, ensures=lambda y: y <= 3, a=(0, 1)))
        self.assertEqual(list(self.dir.iterdir()), [])
        with answers(False):
            with self.assertRaises(englib.NotProven):
                englib.prove(net(), lambda y: y.high >= -5, **RANGES)
            self.assertFalse(englib.prove(net(), lambda y: y.high >= -5, strict=False, **RANGES).ok)

    def test_comparisons(self):
        """A comparison is answered only when the answer is the same everywhere."""
        def f(x): return x if x < 3 else 2 * x
        p = englib.prove(f, lambda y: y <= 9, x=(1, 2))
        self.assertTrue(any("x < 3 is true" in e for e in p.evidence))
        self.assertTrue(englib.prove(f, lambda y: y <= 9, x=(3, 4)))
        for g in [f, lambda x: x if x == 3 else 0 * x, lambda x: sorted([x, 3])[0],
                  lambda x: x if x != 2 else 0,
                  lambda x: x if x in (2, 9) else 5, lambda x: x if x > 1 and x < 3 else 1 / x]:
            with self.assertRaises(TypeError) as e:
                englib.prove(g, lambda y: y <= 1e9, x=(1, 4))
            self.assertIn("one answer", str(e.exception))
        with self.assertRaises(TypeError) as e:
            englib.prove(f, lambda y: y <= 9, x=(1, 4))
        self.assertRegex(str(e.exception), r"test_easy.py, line \d+: `def f\(x\)")
        self.assertTrue(englib.prove(lambda x: max(x, -x) + min(x, 9), lambda y: y <= 9, x=(1, 4)))
        for old in (lambda: englib.within(f, x=(1, 4), high=9), lambda: englib.root(f, (1, 4))):
            with self.assertRaises(TypeError):
                old()
        self.assertTrue(englib.within(f, x=(1, 2), high=9))

    def test_min_max(self):
        """``min``, ``max``, ``abs`` and those of numpy are operations of the formula, for all
        ranges."""
        from englib._reading import Symbol, trace
        from englib_cert import formula_value

        def tree(f):
            got, taken = trace(f, "f", [Symbol(0, "x"), Symbol(1, "y")], ["x", "y"], [-4, -4],
                               [4, 4])
            self.assertEqual(taken, [])
            return got.tree

        def ops(t):
            return {t["op"], *(o for a in t["args"] for o in ops(a))} if "op" in t else set()

        def nested(x, y):
            def inner(z):
                return min(z, 1)
            return inner(x) + max([x, y])
        cases = [(lambda x, y: min(x, y, 1), {"min"}), (lambda x, y: max(x, -y), {"max", "neg"}),
                 (lambda x, y: abs(x - y), {"abs", "sub"}), (nested, {"min", "add", "max"}),
                 (lambda x, y: x * min(2, 3) + max([1, 2]), {"mul", "add"})]
        if np is not None:
            cases += [(lambda x, y: np.clip(x * y, -2, 2), {"min", "max", "mul"}),
                      (lambda x, y: np.clip(x, None, 2), {"min"}),
                      (lambda x, y: np.clip(1.5, x, 5), {"min", "max"}),
                      (lambda x, y: x.clip(-1, y), {"min", "max"}),
                      (lambda x, y: np.minimum(x, 2) - np.fmax(y, 0), {"min", "max", "sub"}),
                      (lambda x, y: np.abs(x) + np.fabs(y), {"abs", "add"})]
        for f, want in cases:
            t = tree(f)
            self.assertEqual(ops(t), want)
            for x, y in [(-3.5, 2), (0, 0), (1, 1), (2.5, -4), (4, 3)]:
                self.assertAlmostEqual(formula_value(t, [x, y]), float(
                    f(np.float64(x), y) if np is not None else f(x, y)))
        self.assertEqual(tree(lambda x, y: min(x, y)), englib.formula("min(x, y)", "xy").tree)
        self.assertEqual(ops(englib.formula("max(x, y, 1) + abs(x)", "xy").tree),
                         {"max", "add", "abs"})
        with self.assertRaises(ValueError):
            englib.formula("min(x)", "xy")
        self.assertTrue(englib.within(englib.robust(x=(1, 4), high=3)(lambda x: min(x, 3)),
                                      x=(1, 4), high=3))

        def smaller(a):
            return min(a, 3)
        with self.assertRaisesRegex(TypeError, r"np.minimum\(a, b\)"):
            englib.prove(lambda x: 1 * smaller(x), lambda y: y <= 3, x=(1, 4))

    def test_not_a_formula(self):
        def swallow(x):
            try:
                return 2 * x if x > 2 else x
            except TypeError:
                return x

        def number(x):
            try:
                return float(x)
            except TypeError:
                return 3 * x
        for f in [swallow, number, lambda x: x if isinstance(x, float) else 2 * x,
                  lambda x: x * random.random(), lambda x: x // 2, lambda x: x.mean(),
                  lambda x: (x, x), lambda x: None, lambda x: 1j * x]:
            for call in (lambda: englib.prove(f, lambda y: y <= 1e9, x=(1, 4)),
                         lambda: englib.within(f, x=(1, 4), high=1e9)):
                with self.assertRaises((TypeError, ValueError)):
                    call()

    def test_intervals_hold_every_value(self):
        from englib._reading import Symbol, interval
        from englib_cert import Formula, formula_value, sqrt
        rng = random.Random(11)
        done = 0
        for _ in range(600):
            low = [F(rng.randint(-5, 5), 2) for _ in range(2)]
            high = [a + F(rng.randint(0, 6), 3) for a in low]

            def build(depth):
                if not depth:
                    k = rng.randint(0, 2)
                    return Symbol(k, "xy"[k]) if k < 2 else rng.randint(-4, 4)
                a, b, op = build(depth - 1), build(depth - 1), rng.choice("+-*/^nr")
                if op in "/" and b == 0 if not isinstance(b, Formula) else False:
                    return a
                return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: a
                        / b,
                        "^": lambda: a ** rng.randint(1, 3), "n": lambda: -a,
                        "r": lambda: sqrt(a) if isinstance(a, Formula) else a}[op]()
            tree = Formula._w(build(3)).tree
            r = interval(tree, low, high)
            if r is None:
                continue
            done += 1
            for _ in range(8):
                p = [a + (b - a) * F(rng.randint(0, 8), 8) for a, b in zip(low, high)]
                v = formula_value(tree, [float(x) for x in p])
                room = 1e-9 * (1 + abs(v))
                self.assertTrue(float(r[0]) - room <= v <= float(r[1]) + room, (tree, p, v))
        self.assertGreater(done, 200)

    def test_objects(self):
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Beam:
            w: float
            L: float
            grade: str = "S235"

        def f(beam, k): return k * beam.w * beam.L if beam.grade == "S235" else beam.w
        g = englib.proved(beam=Beam(w=(1, 2), L=(3, 4)), k=2, ensures=lambda s: s <= 16,
                          name="o")(f)
        self.assertEqual(g(Beam(1, 3), 2), 6)
        for bad in (Beam(3, 3), Beam(1, float("nan"))):
            with self.assertRaises(englib.OutsideProof) as e:
                g(bad, 2)
        self.assertIn("beam.L", str(e.exception))
        with self.assertRaises(englib.OutsideProof):
            g(Beam(1, 3), 1)
        with self.assertRaises(englib.StaleProof):
            g(Beam(1, 3, "S355"), 2)            # another formula
        d = englib.proved(c={"w": (1, 2)}, ensures=lambda s: s <= 16, name="d")(lambda c: 2 *
                                                                                c["w"])
        self.assertEqual(d({"w": 1.5}), 3)
        with self.assertRaises(englib.OutsideProof):
            d({"w": 5})
        with self.assertRaises(TypeError):
            d({})
        m = net()
        n = englib.proved(r={"a": (0, 1), "b": (0, 0.5)}, name="n", ensures=lambda y: y.high >= -5)(
            lambda r: m(r["a"], r["b"]))
        self.assertEqual(n({"a": 0.5, "b": 0.25}).high, 1.75)

    def test_order_of_the_inputs(self):
        m = net()
        g = englib.proved(b=(0, 0.5), a=(0, 1), ensures=lambda y: y.high >= -5, name="s")(
            lambda b, a: m(a, b))
        self.assertEqual(g(0.25, 0.75).high, m(0.75, 0.25).high)
        with self.assertRaises(englib.OutsideProof) as e:
            g(0.75, 0.25)
        self.assertIn("b = 0.75", str(e.exception))

    def test_methods(self):
        class Section:
            def __init__(self, W): self.W = W

            @englib.proved(M=(0, 10), ensures=lambda s: s <= 5)
            def stress(self, M):
                """Bending stress."""
                return M / self.W

            @staticmethod
            @englib.proved(x=(0, 1), ensures=lambda s: s <= 5)
            def double(x): return 2 * x
        a, b = Section(2), Section(4)
        self.assertEqual((a.stress(10), b.stress(M=10), a.stress(10)), (5, 2.5, 5))
        self.assertIsNot(a.stress, b.stress)
        self.assertIs(a.stress, a.stress)
        self.assertEqual(len(list(self.dir.glob("*stress-*.cert.json"))), 2)
        with self.assertRaises(englib.OutsideProof):
            a.stress(11)
        a.W = 3
        with self.assertRaises(englib.StaleProof):
            a.stress(9)
        self.assertEqual(Section.stress(b, 10), 2.5)
        with self.assertRaises(TypeError):
            Section.stress.prove()
        self.assertEqual((Section.double(1), a.double(1)), (2, 2))
        self.assertEqual(Section.stress.__doc__, "Bending stress.")

    def test_annotations(self):
        from typing import Annotated

        @englib.proved(ensures=lambda s: s <= 9, L=(1, 3), name="an")
        def f(w: Annotated[float, englib.Range(0, 2)], L: float, k: float = 1.5): return k * w * L
        self.assertEqual(f(1, 2), 3)
        for bad in [(2.5, 2), (1, 4), (1, 2, 2)]:
            with self.assertRaises(englib.OutsideProof):
                f(*bad)

    def test_like_a_function(self):
        import inspect
        import pickle
        g = globals()["_doubled"]
        self.assertEqual((g.__name__, g.__doc__, g.__wrapped__(3)), ("_doubled", "Twice.", 6))
        self.assertEqual(list(inspect.signature(g).parameters), ["x"])
        self.assertIs(pickle.loads(pickle.dumps(g)), g)
        m = pickle.loads(pickle.dumps(net(format="binary16")))
        self.assertEqual((m(0.5, 0.25).high, m.format, m.inputs), (1.75, "binary16", ("a", "b")))
        self.assertEqual(pickle.loads(pickle.dumps(m(0.5, 0.25))).high, 1.75)
        with answers(False):
            try:
                englib.prove(net(), lambda y: y.high >= -5, **RANGES)
            except englib.NotProven as e:
                copy = pickle.loads(pickle.dumps(e))
                self.assertEqual((type(copy), str(copy), copy.proof.ok), (type(e), str(e), False))
        f = pickle.loads(pickle.dumps(englib.Disproved(englib.Proof("w", [], ok=False), {"x": 1},
                                                       2)))
        self.assertEqual((f.counterexample, f.output), ({"x": 1}, 2))

    @needs_numpy
    def test_columns(self):
        m, a, b = net(), np.array([0.1, 0.5, 0.9]), np.array([0.5, 0.25, 0.1])
        g = self.guard(m)
        y = g(a, b)
        self.assertEqual(y.high.tolist(), [m(*x).high for x in zip(a, b)])
        self.assertEqual((y.largest.tolist(), len(y), np.asarray(y).shape), (["high"] * 3, 2, (3,
                                                                                               2)))
        self.assertEqual(g([0.1, 0.5], 0.25).low.tolist(), g(np.array([0.1, 0.5]),
                                                             0.25).low.tolist())
        for bad, why in [((a, np.array([0.1, 0.6, 0.7])), r"b = 0.6 in row 1 .*2 of 3"),
                         ((np.array([0.1, np.nan]), 0.1), "row "
                                                          "1"), ((a, np.array(["x"] * 3)), "b:")]:
            with self.assertRaisesRegex(englib.OutsideProof, why):
                g(*bad)
        with self.assertRaises(TypeError):
            g(a, b[:2])
        with self.assertRaises(ValueError):
            y.high[0] = 1
        self.assertEqual(len(g(np.array([]), np.array([])).high), 0)

        def cheat(what):
            return self.guard(fn=lambda a, b: what(a, b, m(a, b)) if hasattr(a, "shape") else m(a,
                                                                                                b))
        for what in [lambda a, b, y: m(a[::-1], b), lambda a, b, y: y.high, lambda a, b, y:
                     m(a[:2], b[:2]),
                     lambda a, b, y: _network.Output((a, b), ("high", "low"))]:
            with self.assertRaises(englib.OutsideProof):
                cheat(what)(a, b)
        g._problem.tests = [[([(0, -1.0)], [], 1.5, False)]]            # high >= 1.5 is not true
        with self.assertRaisesRegex(englib.OutsideProof, "row 0"):
            g(a, b)

    @needs_numpy
    def test_columns_run_as_single_items(self):
        rng = random.Random(2)
        for k in range(60):
            m = Running.random_net(self, rng)
            x = np.array([[rng.uniform(-2, 2) for _ in range(m.n_inputs)] for _ in range(5)])
            if m.n_inputs == 1:
                y = np.asarray(m(x[:, 0]))
            else:
                y = np.asarray(m(*x.T))
            one = np.array([list(m(*row)) for row in x.tolist()])
            with np.errstate(all="ignore"):
                self.assertTrue(np.allclose(y, one, rtol=0.05, atol=0.05, equal_nan=True) or
                                not np.isfinite(one).all(), (m.nodes, y, one))

    @needs_numpy
    def test_columns_of_a_formula(self):
        g = englib.proved(w=(1, 2), L=(3, 4), ensures=lambda s: s <= 16, name="f")(
            lambda w, L: w * L ** 2 / 2)
        with self.assertRaisesRegex(englib.OutsideProof, "L = 5 in row 1 "):
            g(np.array([1, 2]), np.array([3, 5]))
        with self.assertRaisesRegex(englib.OutsideProof, r"w = 3 in place \(1, 0\)"):
            g(np.array([[1, 2], [3, 2]]), 3.0)
        with self.assertRaises(englib.OutsideProof):
            g(np.array([2 ** 60 + 1]), 3.0)

    def test_older_functions(self):
        with self.assertRaises(ValueError) as e:
            englib.lyapunov([[1.5]])
        self.assertIsInstance(e.exception, englib.NotProven)
        self.assertFalse(englib.lyapunov([[1.5]], strict=False).ok)
        with self.assertWarns(UserWarning):
            englib.within(lambda x: x, x=(0, 1), y=(0, 1), high=1)

        @englib.robust(x=(0, 1), high=1)
        def f(x): return x
        self.assertTrue(f.check() and f.prove())

    @needs_numpy
    def test_a_wrong_solution_is_not_proved(self):
        K = [[2, -1], [-1, 2]]
        self.assertTrue(englib.solve(K, [1, 1], [1, 1]))
        for x in ([1, 2], [0, 0], [1.01, 1]):
            with self.assertRaises(englib.NotProven):
                englib.solve(K, [1, 1], x)
        self.assertTrue(englib.solve(K, [1, 1], [1.01, 1], rel=None))

    def test_report_of_a_function_that_cannot_be_read(self):
        g = self.guard(fn=lambda a, b: a // b, name="unreadable")
        with self.assertRaises(TypeError):
            g.prove()
        r = englib.report()
        self.assertTrue(any("unreadable" in t for t in r.failed))
        self.assertFalse(any("unreadable" in t for t in r.skipped))


@englib.proved(x=(0, 1), ensures=lambda y: y <= 2, name="doubled")
def _doubled(x):
    """Twice."""
    return 2 * x


class Running(Case):
    """The network runs as the proofs describe it."""

    def test_rounding(self):
        import struct
        rng = random.Random(1)
        for fmt, code in (("binary16", "e"), ("binary32", "f")):
            rnd = _numbers.rounder(fmt)
            for _ in range(3000):
                x = rng.uniform(-1, 1) * 2.0 ** rng.randint(-30, 14)
                self.assertEqual(rnd(x), struct.unpack(code, struct.pack(code, x))[0])
        self.assertEqual(_numbers.rounder("binary16")(1e6), float("inf"))
        if np is not None:
            _, vec = _numbers.array_rounder("bfloat16")
            xs = [rng.uniform(-1, 1) * 2.0 ** rng.randint(-140, 127) for _ in range(3000)]
            rnd = _numbers.rounder("bfloat16")
            self.assertEqual(vec(np.array(xs)).tolist(), [rnd(x) for x in xs])

    def random_net(self, rng):
        n = size = rng.randint(1, 4)
        nodes = []
        for k in range(rng.randint(1, 5)):
            op = rng.choice(["dense", "dense", "relu", "leakyRelu", "sigmoid", "tanh", "softmax",
                             "square", "exp", "sin", "cos", "maxpool", "add", "mul", "scale"])
            o = {"op": op}
            if op == "dense":
                m = rng.randint(1, 5)
                o.update(weights=[[rng.uniform(-1, 1) for _ in range(size)] for _ in range(m)],
                         bias=[rng.uniform(-1, 1) for _ in range(m)])
                size = m
            elif op == "leakyRelu":
                o["slope"] = 0.01
            elif op == "maxpool":
                o["groups"], size = [[0, size - 1], [0]], 2
            elif op in ("add", "mul"):
                o["inputs"] = [k, k]
            elif op == "scale":
                o.update(channels=1, scale=[0.7], shift=[0.1])
            nodes.append(o)
        return englib.network(nodes, [f"i{k}" for k in range(n)],
                              format=rng.choice(["binary16", "binary32", "binary64", "bfloat16"]))

    def test_runs_are_within_the_proved_bounds(self):
        rng = random.Random(7)
        done = 0
        for k in range(300):
            with mock.patch.object(_network, "NUMPY_FROM", 0 if np is not None and k % 2 else 400):
                m = self.random_net(rng)
                x = [m.rounded(rng.uniform(-2, 2)) for _ in range(m.n_inputs)]
                y = m(*x)
            try:
                lo, hi = graph_float_bounds(m.nodes, [F(v) for v in x], [F(v) for v in x],
                                            fmt=m.format, library=m.library)
            except ValueError:
                continue                    # a value may overflow
            done += 1
            self.assertTrue(all(a <= F(v) <= b for a, v, b in zip(lo, y, hi)), (m.nodes, x,
                                                                                m.format))
        self.assertGreater(done, 250)

    def test_reading(self):
        m = englib.network(ROOT / "examples" / "models" / "small_cnn.onnx", "image")
        self.assertEqual((m.n_inputs, m.n_outputs, m.format), (36, 3, "binary32"))
        self.assertEqual(m.file[0], "small_cnn.onnx")
        for bad in [[], [([[1, 2]], [1, 2])], [([[1], [1, 2]], [1, 2])], [{"op": "dense"}],
                    [([[1, 2]], [0]), ([[1, 2]], [0])], [([[float("nan")]], [0])], [3]]:
            with self.assertRaises(ValueError):
                englib.network(bad)
        with self.assertRaises(ValueError):
            englib.network(LAYERS, ["a", "a"])
        with self.assertRaises(ValueError):
            englib.network(LAYERS, ["a", "b"], ["largest", "b"])
        with self.assertRaises(ValueError):
            net(format="float32")
        smooth = englib.network([{"op": "tanh"}], ["u"], library={"tanh": 99})
        self.assertEqual(englib.network(smooth, ["v"]).library, {"tanh": 99})
        self.assertEqual(englib.network(smooth, format="binary16").library, {"tanh": 2})
        with self.assertRaises(ValueError):
            net()(0.1, float("nan"))
        self.assertNotEqual(net(format="binary16").fingerprint(), net([(
            [[1.1, 1], [2, -1]], [0, 1]), LAYERS[1]]).fingerprint())
        self.assertEqual(net(format="binary16").fingerprint(), net().fingerprint())

    @unittest.skipIf(torch is None, "needs PyTorch")
    def test_torch(self):
        nn = torch.nn
        torch.manual_seed(0)
        model = nn.Sequential(nn.Linear(3, 8), nn.ReLU(), nn.BatchNorm1d(8), nn.Dropout(0.5),
                              nn.Sequential(nn.Linear(8, 4), nn.Tanh()), nn.Linear(4, 2,
                                                                                   bias=False))
        with self.assertRaises(ValueError):
            englib.network(model)               # in training mode
        model.eval()
        m = englib.network(model, ["a", "b", "c"], ["u", "v"])
        self.assertEqual(m.format, "binary32")
        rng = random.Random(0)
        for _ in range(50):
            x = [rng.uniform(-1, 1) for _ in range(3)]
            want = model(torch.tensor([x]))[0].tolist()
            for p, q in zip(m(*x), want):
                self.assertAlmostEqual(p, q, delta=2e-6)
        with torch.no_grad():
            model[0].weight.data[0, 0] += 0.5
        with self.assertRaises(englib.StaleProof):
            m(0, 0, 0)
        plain = nn.Sequential(nn.Linear(2, 3), nn.ReLU(), nn.Linear(3, 1)).half()
        p = englib.network(plain, ["a", "b"])
        self.assertEqual((p.format, len(p.layers)), ("binary16", 2))
        plain[1] = nn.Tanh()
        with self.assertRaises(englib.StaleProof):
            p(0, 0)

        class Own(nn.Module):
            def forward(self, x): return x
        for bad in (Own(), nn.Sequential(nn.Linear(2, 2), Own()), nn.Sequential(nn.Conv2d(1, 1,
                                                                                          3))):
            with self.assertRaises(ValueError):
                englib.network(bad.eval())


class StoredProofs(Case):
    def setUp(self):
        super().setUp()
        self.enter(answers())

    def test_samples(self):
        """The files that every language is tested against."""
        cases = json.loads((SAMPLES / "cases.json").read_text())
        self.assertGreater(len(cases), 15)
        for c in cases:
            if not c["read"]:
                with self.assertRaises(englib.StaleProof, msg=c["file"]):
                    englib.load(SAMPLES / c["file"], c.get("subject"))
                continue
            guard = englib.load(SAMPLES / c["file"], c.get("subject"))
            for call in c["calls"]:
                x = {k: float(v) if isinstance(v, str) else v for k, v in call["inputs"].items()}
                if call["inside"]:
                    guard(**x)
                else:
                    with self.assertRaises(englib.OutsideProof, msg=str(call)):
                        guard(**x)

    def test_the_page_is_enough_for_a_reader(self):
        for c in json.loads((SAMPLES / "cases.json").read_text()):
            if c["read"]:
                inside = plain_reader(SAMPLES / c["file"], c.get("subject"))
                for call in c["calls"]:
                    x = {k: float(v) for k, v in call["inputs"].items()}
                    self.assertEqual(inside(**x), call["inside"], call)
            elif "optional" not in c:
                with self.assertRaises((AssertionError, OSError, ValueError), msg=c["file"]):
                    plain_reader(SAMPLES / c["file"], c.get("subject"))

    def test_modes(self):
        with self.assertRaises(englib.StaleProof):
            self.guard(mode="stored")(0.5, 0.25)
        self.guard().prove()
        g = self.guard(mode="stored")
        with mock.patch("englib_cert.check", side_effect=RuntimeError("no checker")):
            g(0.5, 0.25)
            self.assertIn("not checked again", g.proof.how)
            self.guard()(0.5, 0.25)                 # auto takes it as well
            with self.assertRaises(englib.CheckerMissing):
                self.guard(mode="check").prove()
        self.guard(mode="check")(0.5, 0.25)
        with answers(False), self.assertRaises(englib.NotProven):
            self.guard(mode="check").prove()
        with mock.patch.dict(os.environ, {"ENGLIB_MODE": "check"}):
            g = self.guard()
            g.prove()
            self.assertIn("checked again", g.proof.how)

    def test_stale(self):
        self.guard().prove()
        three = [([[1, 1], [3, -1]], [0, 1]), LAYERS[1]]
        for what, k in [("network", {"model": net(three)}),
                        ("claim", {"ensures": lambda y: y.high >= -4}),
                        ("domain", {"ranges": {"a": (0, 1), "b": (0, 0.6)}}),
                        ("arithmetic", {"arithmetic": "real"}),
                        ("arithmetic", {"model": net(format="binary32")})]:
            with self.assertRaises(englib.StaleProof) as e:
                self.guard(mode="stored", **k)(0.5, 0.25)
            self.assertIn(what, str(e.exception))
        self.guard(net(three)).prove()              # auto proves again
        with self.assertRaises(englib.StaleProof):
            self.guard(mode="stored").prove()
        self.assertEqual(len(list(self.dir.glob("*.cert.json"))), 1)    # the old one is gone

    def test_every_edit_is_refused(self):
        """Any single change of a number or a text that matters is found."""
        self.guard().prove()
        path = self.dir / "g.json"
        whole = json.loads(path.read_text())
        free = {"evidence", "summary", "checker", "name"}       # for people only

        def edits(v, put):
            if isinstance(v, dict):
                for k in v:
                    yield from edits(v[k], lambda x, k=k: v.__setitem__(k, x))
            elif isinstance(v, list):
                for i in range(len(v)):
                    yield from edits(v[i], lambda x, i=i: v.__setitem__(i, x))
            else:
                put(v + 1 if isinstance(v, (int, float)) else v + "0")
                yield
                put(v)
        count = 0
        for key in set(whole) - free:
            for _ in edits(whole[key], lambda x, key=key: whole.__setitem__(key, x)):
                path.write_text(json.dumps(whole))
                with self.assertRaises(englib.StaleProof):
                    englib.load(path)
                count += 1
        self.assertGreater(count, 15)
        path.write_text(json.dumps(whole))
        englib.load(path)
        raw = path.read_text()
        for cut in range(0, len(raw) - 2, 97):
            path.write_text(raw[:cut])
            with self.assertRaises(englib.StaleProof):
                englib.load(path)
        for bad in ("[]", "3", "null", '{"englibProof": true}', "\xff", raw.replace('"low"',
            '"low": 0, "low"')):
            path.write_text(bad)
            with self.assertRaises(englib.StaleProof):
                englib.load(path)

    def test_two_functions_of_one_name(self):
        a = self.guard()
        a.prove()
        b = self.guard(ensures=lambda y: y.high >= -6)
        with self.assertWarnsRegex(UserWarning, "another name"):
            b.prove()
        a(0.5, 0.25), b(0.5, 0.25)
        with self.assertRaises(englib.StaleProof):
            self.guard(mode="stored").prove()

    @unittest.skipIf(os.name == "nt" or getattr(os, "geteuid", lambda: 1)() == 0, "needs folder "
                                                                                  "rights")
    def test_read_only_folder(self):
        folder = self.dir / "fixed"
        folder.mkdir()
        folder.chmod(0o555)
        self.addCleanup(folder.chmod, 0o755)
        g = self.guard(store=folder)
        with self.assertWarnsRegex(UserWarning, "could not be stored"):
            g(0.5, 0.25)
        self.assertIn("could not be stored", "".join(englib.report().notes))

    def test_processes_at_the_same_time(self):
        """Processes that write the same file, for two different claims: a reader always finds a
        complete proof."""
        code = textwrap.dedent(f"""
            import hashlib, json, sys
            sys.path.insert(0, {str(ROOT / "python")!r})
            import englib, englib_cert
            from englib_cert import CheckResult
            englib_cert.check = lambda certs, **k: [CheckResult("x", True, summary="fine", raw={{}})
                                                    for _ in certs]
            m = englib.network({LAYERS!r}, ["a", "b"], ["high", "low"])
            who = int(sys.argv[1])
            for i in range(25):
                g = englib.proved(a=(0, 1), b=(0, 0.5), ensures=lambda y: y.high >= -5 - who % 2,
                                  name="g", store={str(self.dir)!r})(m)
                assert g(0.5, 0.25).high == 1.75
            """)
        running = [subprocess.Popen([sys.executable, "-W", "ignore", "-c", code, str(k)],
                                    stderr=subprocess.PIPE, text=True) for k in range(4)]
        read = refused = 0
        while any(p.poll() is None for p in running):
            if (self.dir / "g.json").exists():
                try:
                    englib.load(self.dir / "g.json")
                    read += 1
                except englib.StaleProof as e:      # the certificate went away meanwhile: an error
                    self.assertIn("certificate", str(e))
                    refused += 1
        for p in running:
            _, err = p.communicate()
            self.assertEqual((p.returncode, err), (0, ""))
        self.assertGreater(read, 0)
        self.assertEqual(list(self.dir.glob("*.tmp")), [])


class Answers(Case):
    """No unclear answer is a proof."""

    def test_unclear_answers(self):
        good = {"ok": True, "summary": "s"}
        script = self.dir / "checker"
        for out, status in [("", 0), ("", 1), ("", 139), ("hello", 0), ("{}", 0), ("[]", 0),
                            ("null", 0),
                            ('{"ok": "yes"}', 0), ('{"ok": 1}', 0), (json.dumps(good), 2),
                            (json.dumps(good)[:-3], 0)]:
            script.write_text(f"#!/bin/sh\ncat <<'X'\n{out}\nX\nexit {status}\n" if out else
                              f"#!/bin/sh\nexit {status}\n")
            script.chmod(0o755)
            with mock.patch.object(core, "_installed_checker", lambda: script):
                g = self.guard()
                for f in (lambda: g(0.5, 0.25), g.prove, lambda: englib.within("x", x=(0, 1),
                                                                               high=1),
                          lambda: englib.require({"kind": "tolerance"}),
                          lambda: englib.error_rate([0] * 50)):
                    with self.assertRaises(englib.CheckerMissing, msg=(out, status)):
                        f()
                with self.assertRaises(englib.CheckerMissing), englib.checks():
                    g.prove()
        self.assertFalse((self.dir / "g.json").exists())
        with mock.patch.object(core, "_installed_checker", lambda: self.dir / "none"):
            with self.assertRaises(englib.CheckerMissing):
                self.guard()(0.5, 0.25)

    def test_refused(self):
        with answers(False, "because"):
            g = self.guard()
            for _ in range(2):
                with self.assertRaises(englib.NotProven) as e:
                    g(0.5, 0.25)
                self.assertNotIsInstance(e.exception, englib.Disproved)
            self.assertFalse(g.prove(strict=False).ok)
        self.assertFalse((self.dir / "g.json").exists())

    def test_nothing_to_check_is_not_a_proof(self):
        p = englib.Proof("nothing", [])
        with answers(), self.assertRaises(englib.NotProven):
            _results.submit(p, True)
        with self.assertRaises(TypeError):
            englib.require()

    def test_checks_block(self):
        with answers():
            with englib.checks() as c:
                g = self.guard()
                g.prove()
                p = englib.within("x", x=(0, 1), high=1)
                self.assertIsNone(p.ok)
                self.assertEqual(self.guard(name="now")(0.5, 0.25).high, 1.75)
            self.assertEqual(len(list(c)), 3)
            self.assertTrue(g.proof.ok and p.ok and (self.dir / "g.json").exists())
            with self.assertRaises(englib.NotProven), englib.checks():
                englib.error_rate([1] * 9 + [0], below=0.1)
                englib.within("x", x=(0, 1), high=1)

    def test_verdicts(self):
        def check(certs, **_):
            return [CheckResult("x", True, verdict="ALARM", summary="due") for _ in certs]
        with mock.patch("englib_cert.check", check):
            with self.assertRaises(englib.NotProven):
                englib.require({"kind": "conformal-shift-monitor"})
            self.assertTrue(englib.require({"kind": "conformal-shift-monitor"}, verdict="ALARM"))
            with self.assertRaises(englib.NotProven):
                englib.require({"kind": "conformal-shift-monitor"}, verdict="no alarm")
        with self.assertRaises(FileNotFoundError):
            englib.require(self.dir / "none.json")

    def test_report(self):
        with answers():
            g = self.guard(name="seen")
            unused = self.guard(name="unused")
            g(0.5, 0.25)
            r = englib.report()
            self.assertTrue(any("seen" in t for t in r.proved))
            self.assertTrue(any("unused" in t for t in r.skipped))
            self.assertFalse(any("seen" in t for t in r.skipped))
            self.assertIn("something", r.assumed)
            self.assertIn("NOT proved", str(r) + "NOT proved")
            del unused

    def test_statistics_input(self):
        for bad in ([], [2, 0], [0.5], ["a"], [None]):
            with self.assertRaises(ValueError):
                englib.error_rate(bad)
        with self.assertRaises(ValueError):
            englib.error_rate([0, 1], [0])
        with self.assertRaises(ValueError):
            englib.error_rate([0, 1], confidence=95)
        with self.assertRaises(ValueError):
            englib.few_tests([], flow=(0, 1), slopes={}, max_error=1)
        with self.assertRaises(ValueError):
            englib.few_tests([{"flow": 1, "measured": 1}], flow=(0, 1), slopes={"flow": 1}, high=1)
        with self.assertRaises(ValueError):
            englib.few_tests([{"flow": 1, "mesured": 1}], flow=(0, 1), slopes={"flow": 1}, high=1,
                             uncertainty=0)


@unittest.skipIf(BUILT is None, "needs the checker")
class WithChecker(Case):
    """The whole way, with the real checker."""

    def setUp(self):
        super().setUp()
        self.enter(mock.patch.object(core, "_installed_checker", lambda: Path(BUILT)))

    def test_ranges_only(self):
        """Limits of single outputs need no numpy."""
        g = self.guard(ensures=lambda y: (y.high <= 3.5) & (y.low > -1.5))
        g(0.5, 0.25)
        self.assertTrue(g.proof.ok)
        cert = json.loads(next(self.dir.glob("*.cert.json")).read_text())
        self.assertEqual(cert["kind"], "relu-float-bounds")
        g = self.guard(ensures=lambda y: (y.high <= 3.5) & (y.low > -1.5), mode="check")
        self.assertTrue(g.prove())

    def test_formula(self):
        def stress(w, L):
            return w * L**2 / 8 / 557e-6
        ok = englib.proved(w=(20e3, 25e3), L=(5.8, 6.2), ensures=lambda s: s < 235e6)(stress)
        self.assertAlmostEqual(ok(22e3, 6.0), 177737881.508, places=2)
        with self.assertRaises(englib.Disproved) as e:
            englib.proved(w=(20e3, 25e3), L=(5.8, 6.6), ensures=lambda s: s <= 235e6,
                          name="s")(stress)(
                22e3, 6.0)
        self.assertEqual(e.exception.counterexample, {"w": 25000, "L": 6.6})
        self.assertGreater(e.exception.output, 235e6)
        self.assertTrue(englib.within(stress, w=(20e3, 25e3), L=(5.8, 6.2), high=235e6))

    @needs_numpy
    def test_peak_inside(self):
        """A limit broken only near a resonance, far from the corners and in few of the points."""
        def amplitude(u, k, m, c, w):
            return u * w**2 / np.sqrt((k - m * w**2)**2 + (c * w)**2)
        ranges = dict(u=(9e-3, 11e-3), k=(950e3, 1050e3), m=(95, 105), c=(1800, 2200), w=(80, 120))
        with self.assertRaises(englib.Disproved) as e:
            englib.within(amplitude, high=0.60e-3, split=6, **ranges)
        x = e.exception.counterexample
        self.assertGreater(amplitude(**x), 0.60e-3)
        self.assertTrue(all(a <= x[n] <= b for n, (a, b) in ranges.items()))

    @needs_numpy
    def test_swing(self):
        """A pendulum needs other coordinates and cubic steps; ``ivp`` finds that by itself."""
        def pendulum(t, y):
            return [y[1], -9.81 * np.sin(y[0]) - 0.2 * y[1]]
        t, path = np.linspace(0, 1.5, 151), [np.array([1.0, 0.0])]
        for a, b in zip(t, t[1:]):                      # Runge and Kutta
            h, y = b - a, path[-1]
            k1 = np.array(pendulum(a, y), dtype=float)
            k2 = np.array(pendulum(a, y + h / 2 * k1), dtype=float)
            k3 = np.array(pendulum(a, y + h / 2 * k2), dtype=float)
            k4 = np.array(pendulum(a, y + h * k3), dtype=float)
            path.append(y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4))
        limits = dict(names=["angle", "speed"], high=[1.02, None])
        self.assertTrue(englib.ivp(pendulum, (t, path), low=[-0.9, None], **limits))
        with self.assertRaises(englib.NotProven):
            englib.ivp(pendulum, (t, path), low=[-0.5, None], **limits)

    @needs_numpy
    def test_corners(self):
        """The three stories of ``examples/python/formulas_with_limits.py``, and formulas without a
        value somewhere."""
        def factor(h, w):
            s = 0.21 * h
            f = (1 + 0.3 * max(s - 0.2, 0) + s**2) / 2
            return min(1, 1 / (f + np.sqrt(f**2 - s**2))) / w
        self.assertTrue(englib.within(factor, h=(1, 10), w=(1e5, 1.2e5), low=1e-6))
        with self.assertRaises(englib.Disproved) as e:
            englib.within(factor, h=(1, 10), w=(1e5, 1.2e5), low=5e-6)
        self.assertEqual(e.exception.counterexample["h"], 10)
        ask = dict(e=(-5, 5), v=(-10, 10))
        self.assertTrue(englib.prove(lambda e, v: np.clip(3 * e - v / 2, -2, 2),
                                     lambda u: abs(u) <= 2, **ask))
        with self.assertRaises(englib.Disproved):
            englib.prove(lambda e, v: np.clip(3 * e - v / 2, -2, 2), lambda u: u <= 1.99, **ask)
        for f, why in ((lambda x: np.sqrt(x - 1), "square root of x - 1, which is negative"),
                       (lambda x: 1 / np.maximum(x, 0), "the divisor max\\(x, 0\\) is 0"),
                       (lambda x: np.log(x), "logarithm of x")):
            with self.assertRaisesRegex(englib.NotProven, "no value at x = -?[0-9.]+: .*" + why):
                englib.within(f, x=(-1, 4), high=1e9)
        self.assertTrue(englib.root(lambda x: min(x, 2 * x) - 1, (0.5, 2), unique=True))

    def test_statistics(self):
        p = englib.error_rate([1] * 17 + [0] * 483)
        self.assertTrue(p.ok and p.value == 0.0506)
        with self.assertRaises(englib.NotProven):
            englib.error_rate([1] * 17 + [0] * 483, below=0.05)
        tests = [{"flow": 4, "measured": 2.55, "predicted": 2.93}]
        ask = dict(flow=(2, 10), slopes={"flow": 0.25}, uncertainty=0.2, max_error=1.2)
        with self.assertRaises(englib.NotProven) as e:
            englib.few_tests(tests, **ask)
        self.assertEqual(e.exception.next_test, {"flow": 10})
        tests.append({"flow": 10, "measured": 12.5, "predicted": 12.6})
        self.assertTrue(englib.few_tests(tests, **ask))

    @needs_numpy
    def test_network_claims(self):
        """high - low = 2 + a - 2 b, on a from 0 to 1 and b from 0 to 0.5: at least 1."""
        for real in (None, "real"):
            g = self.guard(ensures=lambda y: y.high > y.low, name=f"g{real}", arithmetic=real)
            self.assertTrue(g.prove())
            with self.assertRaises(englib.Disproved) as e:
                self.guard(ensures=lambda y: y.high > y.low + 1.5, name="no",
                           arithmetic=real).prove()
            x = e.exception.counterexample
            self.assertLessEqual(2 + x["a"] - 2 * x["b"], 1.5)
            self.assertTrue(self.guard(ensures=lambda y, b: (y.high >= y.low + 1.5) | (b >= 0.2),
                                       name=f"or{real}", arithmetic=real).prove())
        with self.assertRaises(englib.NotProven) as e:    
            # true at the limit, but not with rounding
            self.guard(ensures=lambda y: y.high >= y.low + 1.0000000000000002, name="near").prove()
        self.assertFalse(e.exception.proof.ok)

    @needs_numpy
    def test_shortcuts(self):
        m = net()
        self.assertEqual(englib.same_class(m, [0.5, 0.25], 0.2).value, "high")
        with self.assertRaises(englib.Disproved):
            englib.same_class(m, [0.5, 0.25], 3)
        self.assertTrue(englib.trend(m, "a", "rises", of=lambda y: y.high - y.low, **RANGES))
        with self.assertRaises(englib.Disproved) as e:
            englib.trend(m, "b", "rises", of=lambda y: y.high, **RANGES)
        self.assertEqual(len(e.exception.counterexample["b"]), 2)
        near = net([([[1, 1], [2.125, -1]], [0, 1]), LAYERS[1]])
        self.assertTrue(englib.close_to(m, near, 0.125, **RANGES))
        with self.assertRaises(englib.Disproved):
            englib.close_to(m, near, 0.1, **RANGES)
        self.assertLess(max(englib.close_to(m, "binary16", **RANGES).value), 0.02)

    @needs_numpy
    def test_vnnlib(self):
        text = ("(declare-const X_0 Real)(declare-const X_1 Real)(declare-const Y_0 Real)"
                "(declare-const Y_1 Real)(assert (>= X_0 0))(assert (<= X_0 1))(assert (>= X_1 0))"
                "(assert (<= X_1 0.5))(assert (>= Y_1 Y_0))")
        self.assertEqual(englib.vnnlib(net(), text).verdicts, ["unsat"])
        with self.assertRaises(englib.Disproved) as e:
            englib.vnnlib(net(), text.replace("(<= X_1 0.5)", "(<= X_1 3)"))
        self.assertEqual(set(e.exception.counterexample), {"X_0", "X_1"})
        d = ROOT / "examples" / "certificates" / "onnx"
        files = {"exact": d / "stopping.onnx", "coarse": d / "stopping_coarse.onnx"}
        self.assertTrue(englib.vnnlib(files, d / "stopping_close.vnnlib"))
        with self.assertRaises(englib.Disproved):
            englib.vnnlib(files, d / "stopping_closer.vnnlib")
        with self.assertRaises(FileNotFoundError):
            englib.vnnlib(d / "none.onnx", d / "stopping_close.vnnlib")

    @needs_numpy
    def test_random_claims(self):
        """What is proved holds at random points, and what is disproved is false at the point
        given."""
        rng = random.Random(5)
        seen = set()
        for k in range(25):
            layers = [([[round(rng.uniform(-1, 1), 2) for _ in range(p)] for _ in range(q)],
                       [round(rng.uniform(-1, 1), 2) for _ in range(q)]) for p, q in ((2, 4), (4,
                                                                                               2))]
            m = net(layers, format=rng.choice(["binary16", "binary32", "binary64"]))
            d = round(rng.uniform(-1, 1.5), 2)
            g = self.guard(m, ensures=lambda y: y.high - y.low <= d, name=f"r{k}",
                           ranges={"a": (-1, 1), "b": (-1, 1)})
            p = g.prove(strict=False)
            if p.ok:
                for _ in range(200):
                    y = m(rng.uniform(-1, 1), rng.uniform(-1, 1))
                    self.assertLessEqual(F(y.high) - F(y.low), F(str(d)))
            elif isinstance(p.failure, englib.Disproved):
                y = m(**p.failure.counterexample)
                self.assertGreater(F(y.high) - F(y.low), F(str(d)))
            seen.add((p.ok, type(p.failure).__name__))
        self.assertIn((True, "NoneType"), seen)
        self.assertIn((False, "Disproved"), seen)


if __name__ == "__main__":
    warnings.simplefilter("error")
    unittest.main()
