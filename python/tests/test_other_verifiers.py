"""Tests of ``verifier_hints`` (``englib_cert.other_verifiers``): the tree of splits found again
from its leaves, and certificates from a recorded run of α,β-CROWN. The last ones need numpy, and no
checker."""

from __future__ import annotations

import json
import random
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import OnnxNet, onnx_vnnlib_proof_certificate, verifier_hints  # noqa: E402

try:
    import numpy  # noqa: F401
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "examples" / "python" / "data" / "abcrown_stopping.json"
MODEL = ROOT / "examples" / "models" / "stopping.onnx"


def leaves(tree):
    return 1 if "split" not in tree else leaves(tree["below"]) + leaves(tree["above"])


def cases(r, low, high, signs, depth):
    """The leaves of a random tree of splits, of 2 inputs first, then of 6 ReLUs."""
    free = [(k, j) for k in range(2) for j in range(3) if (k, j) not in signs]
    if depth == 0 or r.random() < 0.15 or not free:
        return [{"low": low, "high": high, "signs": [[*key, s] for key, s in signs.items()]}]
    if not signs and r.random() < 0.6:
        j = r.randrange(2)
        v = low[j] + (high[j] - low[j]) * r.choice([0.25, 0.5, 0.75])
        down, up = list(high), list(low)
        down[j] = up[j] = v
        return cases(r, low, down, signs, depth - 1) + cases(r, up, high, signs, depth - 1)
    key = r.choice(free)
    return [t for s in (-1, 1) for t in cases(r, low, high, {**signs, key: s}, depth - 1)]


def reach(tree, x, z):
    """The splits on the way of an input with these signs of the ReLUs."""
    out = set()
    while "split" in tree:
        k, j = tree["split"]
        up = x[j] > tree["value"] if k == "input" else z[k, j] > 0
        out.add((k, j, up, tree.get("value")))
        tree = tree["above" if up else "below"]
    return out


def query(limit):
    lines = ["(declare-const X_0 Real)", "(declare-const X_1 Real)", "(declare-const Y_0 Real)"]
    lines += [f"(assert (>= X_{i} 0))(assert (<= X_{i} 1))" for i in range(2)]
    return "\n".join(lines + [f"(assert (>= Y_0 {limit}))"])


class Trees(unittest.TestCase):
    def test_random_trees(self):
        """As many leaves as were given, in any order, and each point in its own."""
        for seed in range(200):
            r = random.Random(seed)
            given = cases(r, [0.0, 0.0], [1.0, 1.0], {}, 7)
            r.shuffle(given)
            tree = verifier_hints(given)
            self.assertEqual(leaves(tree), len(given))
            for _ in range(5):
                x = [r.random(), r.random()]
                z = {(k, j): r.choice((-1, 1)) for k in range(2) for j in range(3)}
                own, = [t for t in given if all(a <= v <= b for a, v, b in
                                                zip(t["low"], x, t["high"]))
                        and all(z[k, j] == s for k, j, s in t["signs"])]
                way = reach(tree, x, z)
                self.assertEqual({(k, j, s > 0) for k, j, s in own["signs"]},
                                 {t[:3] for t in way if t[0] != "input"})

    def test_stopped(self):
        """A verifier that was stopped leaves cases out: the tree has the others."""
        for seed in range(100):
            r = random.Random(seed)
            given = cases(r, [0.0, 0.0], [1.0, 1.0], {}, 6)
            some = r.sample(given, r.randrange(1, len(given) + 1))
            self.assertGreaterEqual(leaves(verifier_hints(some)), 1)
        self.assertEqual(verifier_hints([]), {})

    def test_disjuncts(self):
        """The claims and the box tell the disjunct, up to a factor and to single precision."""
        text = query("2.302") + "(declare-const Y_1 Real)"
        text = text.replace("(assert (>= Y_0 2.302))", "").replace(
            "(declare-const Y_0 Real)", "(declare-const Y_0 Real)(declare-const Y_1 Real)", 1)
        text = text[:text.rindex("(declare-const Y_1 Real)")]
        text += "(assert (or (and (>= Y_0 2.302)) (and (<= Y_1 Y_0) (<= Y_1 0.3) (>= X_0 0.5))))"
        with tempfile.TemporaryDirectory() as tmp:
            prop = Path(tmp) / "p.vnnlib"
            prop.write_text(text)
            one = {"claims": [[-2.0, 0, -4.604000091552734]], "slopes": [[0, [0.5]]]}
            two = {"claims": [[0, 1, 0.30000001192092896], [-1, 1, 0]],
                   "low": [0.5, 0], "high": [1, 1]}
            self.assertEqual(verifier_hints([two, one], prop), [{"slopes": [[0, [0.5]]]}, {}])
            self.assertEqual(verifier_hints([two], prop), [{}, {}])
            for bad in ({**two, "low": [0, 0]}, {"claims": [[1, 0, 0]]}):
                with self.assertRaises(ValueError):
                    verifier_hints([bad], prop)


@unittest.skipUnless(HAS_NUMPY, "needs numpy")
class Recorded(unittest.TestCase):
    def test_certificates(self):
        """The recorded splits are those of the certificates, and their leaves cover the box."""
        record = json.loads(RECORD.read_text(encoding="utf-8"))
        net = OnnxNet(MODEL.read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copyfile(MODEL, Path(tmp) / MODEL.name)
            prop = Path(tmp) / "p.vnnlib"
            for kind, node in (("neurons", 1), ("inputs", 0)):
                prop.write_text(query(record[kind]["limit"]))
                tree, = verifier_hints(record[kind]["leaves"], prop)
                self.assertEqual(leaves(tree), len(record[kind]["leaves"]))
                cert = onnx_vnnlib_proof_certificate(Path(tmp) / MODEL.name, prop, hints=[tree])
                steps = [s for s in cert["proofs"][0] if "split" in s]
                self.assertTrue(steps)
                self.assertTrue(all(s["split"][0] == node for s in steps[:2]))
        self.assertLess(net.run([F(1), F(1)])[-1][0], F(2302, 1000))


if __name__ == "__main__":
    unittest.main()
