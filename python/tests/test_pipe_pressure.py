"""Limits on the pressure in water networks (kind ``pipe-network``).

Random networks with loops: a rough state (its flows balance, its energy does not) and a precise one
of the same network. An accepted limit on the rough state must hold in the precise one, and the
checker must accept each limit that leaves the room it asks for."""

import copy
import os
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (PipeNetwork, check, fraction_text, pipe_network_certificate,  # noqa: E402
                         read_fraction)

CHECKER = os.environ.get("ENGLIB_CHECK") or next(
    (str(p) for p in [ROOT / ".lake" / "build" / "bin" / "englib-check"] if p.exists()), None)


def network(rng):
    """A random connected network with loops, one or two reservoirs, whole numbers of litres."""
    n = rng.randint(3, 8)
    pipes = [(rng.randrange(i), i) for i in range(1, n)]
    for _ in range(rng.randint(1, 4)):
        u, v = rng.sample(range(n), 2)
        pipes.append((u, v))
    pipes = [(u, v, F(rng.randint(100, 5000))) for u, v in pipes]
    reservoirs = {0: F(60)}
    if n > 4 and rng.random() < 0.5:
        reservoirs[n - 1] = F(rng.randint(50, 60))
    return PipeNetwork(n, pipes, reservoirs, [F(rng.randint(0, 10), 1000) for _ in range(n)],
                       elevations=[F(rng.randint(0, 40)) for _ in range(n)],
                       min_pressure_head=F(-999))


def rough(cert, rng):
    """The same network with its heads moved by a random amount, and the tolerance that this needs
    (quadratic law)."""
    c = copy.deepcopy(cert)
    fixed = {r["node"] for r in c["reservoirs"]}
    heads = [read_fraction(h) for h in c["heads"]]
    heads = [h if i in fixed else h + F(rng.randint(-1000, 1000), 1000)
             for i, h in enumerate(heads)]
    flows = [read_fraction(q) for q in c["flows"]]
    tol = max(abs(heads[p["u"]] - heads[p["v"]] - read_fraction(p["resistance"]) * q * abs(q))
              for p, q in zip(c["pipes"], flows))
    c["heads"] = [fraction_text(h) for h in heads]
    c["tolerance"] = fraction_text(tol)
    return c, heads, tol


class TestPressure(unittest.TestCase):
    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_random_networks(self):
        rng = random.Random(5)
        certs, expected = [], []
        for _ in range(60):
            net = network(rng)
            fine = pipe_network_certificate(net)
            exact = [read_fraction(h) for h in fine["heads"]]
            c, heads, tol = rough(fine, rng)
            junctions = [i for i in range(net.n) if i not in net.reservoirs]
            error = len(junctions) * tol
            slack = F(1, 10**6)  # far more than the error of the precise state
            for i in junctions:
                self.assertLessEqual(abs(heads[i] - exact[i]), error + slack)
            i = rng.choice(junctions)
            p = heads[i] - net.elevations[i]
            for side, limit, ok in (("minPressureHead", p - error, True),
                                    ("minPressureHead", p - error + slack, False),
                                    ("maxPressureHead", p + error, True),
                                    ("maxPressureHead", p + error - slack, False)):
                d = copy.deepcopy(c)
                del d["minPressureHead"]
                d[side] = [fraction_text(limit) if k == i else None for k in range(net.n)]
                certs.append(d)
                expected.append(ok)
                if ok:  # what is accepted holds in the precise state
                    q = exact[i] - net.elevations[i]
                    self.assertTrue(limit <= q + slack if side[1] == "i" else q - slack <= limit)
        for c, ok, r in zip(certs, expected, check(certs, checker=CHECKER)):
            self.assertEqual(r.ok, ok, r.error)
            if ok:
                self.assertEqual(r.verdict, "pressure-ok")
            else:
                self.assertEqual(r.outcome, "not-proved", r.error)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_messages(self):
        net = PipeNetwork(3, [(0, 1, F(100)), (1, 2, F(200))], {0: F(60)},
                          [F(0), F(1, 10), F(1, 10)], elevations=[F(60), F(20), F(40)],
                          min_pressure_head=F(20))
        r = check([pipe_network_certificate(net)], checker=CHECKER)[0]
        self.assertFalse(r.ok)
        self.assertEqual(r.outcome, "refused")
        self.assertIn("node 2: the pressure head is 14", r.error)
        self.assertIn("6 is missing", r.error)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_malformed(self):
        net = PipeNetwork(2, [(0, 1, F(100))], {0: F(60)}, [F(0), F(1, 10)],
                          elevations=[F(60), F(20)], min_pressure_head=F(20))
        good = pipe_network_certificate(net)
        changes = [{"minPressureHead": x} for x in (True, "x", {}, [20], [20, "x"], [None, None],
                                                    "1/0", [None, "1/0"])]
        changes += [{"elevations": x} for x in ([60], [60, None], 20, [])]
        changes += [{"tolerance": -1}]
        for change, r in zip(changes, check([{**good, **x} for x in changes],
                                         checker=CHECKER)):
            self.assertFalse(r.ok, change)

    def test_producer_needs_elevations(self):
        net = PipeNetwork(2, [(0, 1, F(100))], {0: F(60)}, [F(0), F(1, 10)],
                          min_pressure_head=F(20))
        with self.assertRaises(ValueError):
            pipe_network_certificate(net)


if __name__ == "__main__":
    unittest.main()
