"""The producer of ``cnc-program`` certificates: the helpers refuse what the checker would refuse,
and the checker's answers on small programs (needs the checker, as the other tests)."""

import copy
import hashlib
import unittest

from englib_cert import (box_obstacle, check, cnc_program_certificate, end_mill, polygon_obstacle)


def make(program: str, **kw) -> dict:
    """A tool 12 mm wide in a holder of 40 mm, one clamp, a machine of 500 × 400 × 300."""
    args = dict(start=(0, 0, 300), offsets={"G54": (250, 200, 100)},
                travel=((0, 0, 0), (500, 400, 300)), max_feed=3000, spindle=(1000, 12000),
                tools=[end_mill(1, 6, 30, 20, 50)],
                obstacles=[box_obstacle("clamp", (210, 290), (230, 250), (80, 110))])
    args.update(kw)
    return cnc_program_certificate(program, **args)


class Producer(unittest.TestCase):
    def test_polygons(self):
        box = box_obstacle("b", (0, 2), (0, 1), (5, 6))
        self.assertEqual(len(box["triangles"]), 2)
        self.assertEqual(box["z"], [5, 6])
        corners = [(2, 0), (1, 2), (-1, 2), (-2, 0), (-1, -2), (1, -2)]
        hexagon = polygon_obstacle("h", corners, (0, 1))
        self.assertEqual(len(hexagon["triangles"]), 4)
        with self.assertRaises(ValueError):
            polygon_obstacle("arrow", [(0, 0), (4, 0), (1, 1), (0, 4)], (0, 1))
        with self.assertRaises(ValueError):
            polygon_obstacle("line", [(0, 0), (1, 0)], (0, 1))

    def test_decimals_stay_exact(self):
        cert = make("G21\nG0 X1", max_feed="0.5")
        self.assertEqual(cert["machine"]["maxFeed"], 0.5)
        text = "G21 G54 G0 X1\n"
        self.assertEqual(make(text)["programSha256"], hashlib.sha256(text.encode()).hexdigest())
        self.assertNotIn("programSha256", make(text, tie_to_file=False))


class Checker(unittest.TestCase):
    PROGRAM = "G21 G90 G54\nT1 M6\nG0 X0 Y0 Z30\nM3 S8000\nG1 Z-3 F200\nG1 X30 F600\nG0 Z30\n"

    def test_accepts_and_refuses(self):
        stock = box_obstacle("stock", (200, 300), (170, 230), (80, 100), stock=True)
        clamp = box_obstacle("clamp", (210, 290), (230, 250), (80, 110))
        good, plunge, low, arc = check([
            make(self.PROGRAM), make(self.PROGRAM + "G0 X0 Y40 Z-10\n"),
            make(self.PROGRAM + "G0 X-10 Z-10\n", obstacles=[stock, clamp]),
            make(self.PROGRAM + "G2 X1 Y1 I1 J0\n")])
        self.assertTrue(good.ok, good.error)
        self.assertEqual(good.verdict, "moves-clear")
        self.assertFalse(plunge.ok)               # a rapid move into the clamp
        self.assertIn("line 8", plunge.error)
        self.assertFalse(low.ok)                  # a rapid move below the top of the stock
        self.assertIn("stock", low.error)
        self.assertFalse(arc.ok)
        self.assertIn("G2 is not in the subset", arc.error)

    def test_changed_program_is_noticed(self):
        cert = make(self.PROGRAM)
        cert = copy.deepcopy(cert)
        cert["program"] = cert["program"].replace("S8000", "S9000")
        self.assertIn("SHA-256", check([cert])[0].error)

    def test_obstacle_beside_a_straight_move(self):
        # the holder (radius 20) passes a clamp whose edge is 19 mm away from its axis: refused;
        # at 21 mm: accepted. The holder is at the height of the clamp (machine z 70 to 120).
        def run(gap):
            clamp = box_obstacle("clamp", (200, 300), (200 + gap, 220 + gap), (80, 140))
            program = ("G21 G90 G54\nT1 M6\nM3 S8000\nG0 X0 Y0 Z-60\nG1 X20 F600\n")
            return check([make(program, obstacles=[clamp],
                               tools=[end_mill(1, 6, 30, 20, 50)])])[0]
        self.assertTrue(run(21).ok)
        self.assertFalse(run(19).ok)


if __name__ == "__main__":
    unittest.main()
