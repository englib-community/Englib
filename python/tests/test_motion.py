"""Tests of the kinds ``frequency-response``, ``critical-speeds`` and ``linkage``: the producers,
and the checker's answers against brute force. The tests with the checker are left out where Englib
is not built, those with random machines where numpy is not installed."""

import copy
import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, critical_speeds, critical_speeds_certificate,  # noqa: E402
                         frequency_response_certificate, linkage_certificate, linkage_positions,
                         response_amplitude, whirl_frequencies)

try:
    import numpy as np
except ImportError:
    np = None

CHECKER = next((p for p in (ROOT / ".lake/build/bin/englib-check",) if p.exists()), None)
with_checker = unittest.skipUnless(CHECKER, "needs the checker")
random_machines = unittest.skipUnless(CHECKER and np, "needs the checker and numpy")


def answers(certs) -> list:
    return check(certs, checker=CHECKER)


def one_mass(limit, **changes) -> dict:
    """2 kg, 4 N s/m, 100 N/m, 2.8 N: the peak is 0.1 m, at the square root of 48 rad/s."""
    c = frequency_response_certificate(
        [[2]], [[4]], [[100]], (0, 20), [{"name": "f", "force": [2.8]}],
        [{"name": "x", "displacement": [1], "limit": limit}], unit="rad/s", samples=0)
    return {**c, **changes}


class FrequencyResponse(unittest.TestCase):
    def test_hand_solution(self):
        a = response_amplitude([[2]], [[4]], [[100]], {"force": [2.8]}, {"displacement": [1]},
                               math.sqrt(48), "rad/s")
        self.assertAlmostEqual(a, 0.1, 12)

    def test_samples_find_a_broken_limit(self):
        with self.assertRaisesRegex(ValueError, "above its limit"):
            frequency_response_certificate(
                [[2]], [[4]], [[100]], (0, 20), [{"name": "f", "force": [2.8]}],
                [{"name": "x", "displacement": [1], "limit": 0.09}], unit="rad/s")

    @with_checker
    def test_malformed(self):
        good = one_mass(0.11)
        cases = [{"unit": "hertz"}, {"band": [-1, 2]}, {"band": [3, 2]}, {"loads": []},
                 {"outputs": []}, {"M": [[0]]}, {"M": [[-1]]}, {"K": [[-5]]}, {"C": [[1, 2]]},
                 {"loads": good["loads"] * 2}, {"loads": [{"name": "f"}]},
                 {"loads": [{"name": "f", "force": [1, 2]}]},
                 {"outputs": [{"name": "x", "displacement": [1], "limit": 0}]},
                 {"uncertain": [{"name": "k", "lo": 1, "hi": 0, "K": [[1]]}]},
                 {"uncertain": [{"name": "k", "lo": 0, "hi": 1}]}]
        rs = answers([good] + [one_mass(0.11, **c) for c in cases])
        self.assertTrue(rs[0].ok, rs[0].error)
        for c, r in zip(cases, rs[1:]):
            self.assertFalse(r.ok, c)

    @random_machines
    def test_against_a_fine_sweep(self):
        """Random machines: a limit 3 % above the true peak is proved, 3 % below it is refused with
        a frequency where the amplitude is over the limit."""
        rng = random.Random(1)
        certs, peaks = [], []
        for _ in range(12):
            n = rng.randint(1, 4)
            A = np.array([[rng.uniform(-1, 1) for _ in range(n)] for _ in range(n)])
            K = np.round(200 * (A @ A.T) + np.diag([rng.uniform(50, 900) for _ in range(n)]), 2)
            M = np.diag([round(rng.uniform(0.5, 3), 2) for _ in range(n)])
            z = 10 ** rng.uniform(-3, -1)
            C = np.round(z * K / 10, 5) + np.round(z * M, 5)
            if n > 1 and rng.random() < 0.5:           # a gyroscopic part
                g = round(rng.uniform(0, 1), 3)
                C[0, 1] += g
                C[1, 0] -= g
            f = [round(rng.uniform(-1, 1), 2) for _ in range(n)]
            o = [round(rng.uniform(-1, 1), 2) for _ in range(n)]
            load = {"name": "f", rng.choice(["force", "velocity", "acceleration"]): f}
            out = {"name": "o", rng.choice(["displacement", "velocity", "acceleration"]): o}
            lo, hi = 0.5, 45
            grid = set(np.linspace(lo, hi, 3000))
            for w0 in np.sqrt(np.linalg.eigvals(np.linalg.solve(M, K)).real):
                for s in np.linspace(-20 * z, 20 * z, 1601):
                    if lo <= w0 * (1 + s) <= hi:
                        grid.add(w0 * (1 + s))
            amp = lambda w, m=(M, C, K, load, out): self.amplitude(*m, w)
            peak = max(map(amp, grid))
            for s in (1.03, 0.97):
                certs.append(frequency_response_certificate(
                    M.tolist(), C.tolist(), K.tolist(), (lo, hi), [load],
                    [{**out, "limit": float(f"{peak * s:.12g}")}], unit="rad/s", samples=0))
            peaks.append((peak, amp))
        rs = answers(certs)
        for k, (peak, amp) in enumerate(peaks):
            self.assertTrue(rs[2 * k].ok, rs[2 * k].error)
            self.assertFalse(rs[2 * k + 1].ok)
            message = rs[2 * k + 1].error
            value = float(message.split("reaches ")[1].split(" at ")[0])
            w = float(message.split(" at ")[1].split(" rad/s")[0])
            self.assertAlmostEqual(value / peak, 1, delta=0.01, msg=message)
            self.assertAlmostEqual(amp(w) / value, 1, delta=0.01, msg=message)

    @staticmethod
    def amplitude(M, C, K, load, out, w) -> float:
        """The amplitude of an output, by numpy."""
        n = len(M)
        at = lambda item, keys: sum(np.array(item.get(k, [0] * n)) * (1j * w) ** j
                                    for j, k in enumerate(keys))
        z = np.linalg.solve(K - w * w * M + 1j * w * C, at(load, ("force", "velocity",
                                                                  "acceleration")))
        return abs(at(out, ("displacement", "velocity", "acceleration")) @ z)


DISC = ([[25, 0], [0, 1]], [[0, 0], [0, 2]], [[1_000_000, 0], [0, 30_000]])


class CriticalSpeeds(unittest.TestCase):
    def test_hand_solution(self):
        f = critical_speeds(*DISC, 1000, "forward", unit="rad/s")
        b = critical_speeds(*DISC, 1000, "backward", unit="rad/s")
        self.assertEqual([round(x, 6) for x in f], [200])
        self.assertEqual([round(x, 6) for x in b], [100, 200])
        w = whirl_frequencies(*DISC, 100, unit="rad/s")
        self.assertAlmostEqual(w["backward"][0], 100)          # critical: whirl = speed

    def test_a_range_that_is_not_clear(self):
        with self.assertRaisesRegex(ValueError, "near 200"):
            critical_speeds_certificate(*DISC, [{"whirl": "forward", "clear": [150, 250]}],
                                        unit="rad/s")

    @with_checker
    def test_malformed(self):
        good = critical_speeds_certificate(*DISC, [{"whirl": "forward", "clear": [0, 150]}],
                                           unit="rad/s")
        cases = [{"planes": "one"}, {"claims": []}, {"M": [[25, 0], [0, 0]]}, {"multiple": 0},
                 {"K": [[1, 0], [0, 0]]}, {"K": [[1, 2], [0, 5]]}, {"G": [[0, 1], [-1, 0]]},
                 {"claims": [{"whirl": "forward"}]}, {"unit": "km/h"},
                 {"claims": [{"whirl": "forward", "clear": [0, 0]}]},
                 {"claims": [{"whirl": "forward", "critical": [[201, 199]], "upTo": 300}]},
                 {"claims": [{"whirl": "backward", "critical": [[199, 201], [99, 101]],
                              "upTo": 300}]}]
        rs = answers([good] + [{**copy.deepcopy(good), **c} for c in cases])
        self.assertTrue(rs[0].ok, rs[0].error)
        for c, r in zip(cases, rs[1:]):
            self.assertFalse(r.ok, c)

    @random_machines
    def test_against_eigenvalues(self):
        """Random rotors, with both kinds of planes: the critical speeds are those that numpy
        gives, and the checker accepts the certificate that locates them."""
        rng = np.random.default_rng(2)
        certs = []
        for k in range(20):
            n = int(rng.integers(1, 4))
            same = k % 2 == 0
            m = n if same else 2 * n
            A = rng.normal(size=(m, m))
            K = np.round(100 * A @ A.T + 50 * np.eye(m), 2)
            K = (K + K.T) / 2
            M = np.diag(np.round(rng.uniform(1, 3, m), 2))
            if same:
                B = np.diag(np.round(rng.uniform(0, 4, m), 2))
                N = {"forward": M - B, "backward": M + B}
            else:
                B = np.zeros((m, m))
                for i in range(n):
                    B[i, n + i] = round(float(rng.uniform(0, 4)), 2)
                    B[n + i, i] = -B[i, n + i]
                N = {"any": M - 1j * B}
            planes = "same" if same else "different"
            claims = []
            for w, Nw in N.items():
                mu = np.linalg.eigvals(np.linalg.solve(K, Nw)).real
                true = sorted(1 / math.sqrt(x) for x in mu if x > 1e-9)
                top = round(true[0] * 3 if true else 50.0, 2)
                found = critical_speeds(M.tolist(), B.tolist(), K.tolist(), top, w, planes, "rad/s")
                self.assertEqual(len(found), sum(x < top for x in true))
                for x, y in zip(found, true):
                    self.assertAlmostEqual(x / y, 1, places=6)
                claims.append({"whirl": w, "upTo": top})
            certs.append(critical_speeds_certificate(
                M.tolist(), B.tolist(), K.tolist(), claims, planes=planes, unit="rad/s"))
        spoilt = []
        for c in certs:
            for j, x in enumerate(c["claims"]):
                if x["critical"]:                              # leave one critical speed out
                    d = copy.deepcopy(c)
                    del d["claims"][j]["critical"][0]
                    spoilt.append(d)
        rs = answers(certs + spoilt)
        for r in rs[:len(certs)]:
            self.assertTrue(r.ok, r.error)
        self.assertGreater(len(spoilt), 10)
        for r in rs[len(certs):]:
            self.assertFalse(r.ok)


def four_bar(a, b, c, d, start, limits=(), turn=(0, 360)) -> dict:
    """Pivots ``d`` apart, crank ``a``, coupler ``b``, rocker ``c``."""
    return linkage_certificate(
        [{"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [d, 0]},
         {"name": "B", "around": "A", "at": [a, 0]}, {"name": "C", "start": start}],
        [("B", "C", b), ("C", "D", c)], turn, limits=limits, steps=0)


class Linkage(unittest.TestCase):
    MU = {"name": "mu", "type": "angle", "points": ["B", "C", "D"]}

    def test_hand_solution(self):
        places = dict(linkage_positions(four_bar(1, 5, 5, 7, [4, 4]), 4))
        for angle, want in ((0, (4, 4)), (90, (4, 4)), (180, (3, 3)), (270, (3, 3)), (360, (4, 4))):
            for x, y in zip(places[angle]["C"], want):
                self.assertAlmostEqual(x, y, 7)

    def test_a_blocked_crank(self):
        with self.assertRaisesRegex(ValueError, "do not close"):
            linkage_positions(four_bar(4, 5, 5, 7, [5.5, 4.77]))

    @with_checker
    def test_malformed(self):
        good = four_bar(1, 5, 5, 7, [4, 4], [{**self.MU, "min": 70}])
        cases = [{"links": good["links"][:1]}, {"links": good["links"] * 2}, {"points": []},
                 {"points": good["points"][1:]}, {"points": good["points"] + good["points"][:1]},
                 {"turn": {"from": 0, "to": 0}}, {"turn": {"from": 0, "to": 361}},
                 {"turn": {"from": -10, "to": 100}}, {"startWithin": 0},
                 {"limits": [self.MU]}, {"limits": [{**self.MU, "min": 100, "max": 70}]},
                 {"limits": [{**self.MU, "min": 0, "max": 181}]},
                 {"limits": [{**self.MU, "points": ["A", "B", "C"], "min": 0}]},
                 {"limits": [{"name": "d", "type": "distance", "points": ["A"], "min": 1}]},
                 {"links": [{"from": "B", "to": "C", "length": -5}, good["links"][1]]}]
        rs = answers([good] + [{**copy.deepcopy(good), **c} for c in cases])
        self.assertTrue(rs[0].ok, rs[0].error)
        for c, r in zip(cases, rs[1:]):
            self.assertFalse(r.ok, c)

    @with_checker
    def test_four_bars_against_the_formula(self):
        """Random four-bar linkages: they turn all around exactly when the diagonal BD, from
        ``|d − a|`` to ``d + a``, always forms a triangle with coupler and rocker; the extreme
        transmission angles come from the law of cosines."""
        rng = random.Random(3)
        certs, want = [], []
        while len(certs) < 45:
            a, b, c, d = (round(rng.uniform(1, 10), 2) for _ in range(4))
            lo, hi = abs(d - a), d + a
            closes = lambda x: (b * b + c * c - x * x) / (2 * b * c)
            if not -0.98 < closes(lo) < 0.98 or abs(closes(hi) + 1) < 0.02 or lo < 0.05:
                continue
            turns = closes(hi) > -1
            # C at 0 degrees, above the line of the pivots.
            t = lo
            x = (b * b - c * c + t * t) / (2 * t)
            y = math.sqrt(max(b * b - x * x, 0))
            start = [round(a + (x if d > a else -x), 6), round(y, 6)]
            if not turns:
                certs.append(four_bar(a, b, c, d, start))
                want.append((False, a, b, c, d))
                continue
            m0, m1 = (math.degrees(math.acos(closes(v))) for v in (lo, hi))
            for ds, ok in (((-0.5, 0.5), True), ((0.5, 0.5), False), ((-0.5, -0.5), False)):
                certs.append(four_bar(a, b, c, d, start, [
                    {**self.MU, "min": round(max(m0 + ds[0], 0), 4),
                     "max": round(min(m1 + ds[1], 180), 4)}]))
                want.append((ok, a, b, c, d))
        rs = answers(certs)
        self.assertGreater(sum(w[0] for w in want), 4)
        for r, w in zip(rs, want):
            self.assertEqual(r.ok, w[0], (w, r.error))


if __name__ == "__main__":
    unittest.main()
