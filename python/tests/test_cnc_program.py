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
        self.assertIn("no radius tolerance", arc.error)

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

    def test_rapid_modes(self):
        # a rapid move from above the table to (100, 100, 20) mm, with a clamp at the height of the
        # end near the first corner of the box: straight, it passes far from the clamp; one axis
        # after the other, z first, the leg along x goes through the clamp; x and y first, then
        # z, it does not; and when nothing is known, the box includes the clamp.
        clamp = box_obstacle("clamp", (90, 110), (0, 20), (0, 50))
        program = "G21 G54\nT1 M6\nG0 X100 Y100 Z20\nM30\n"

        def run(rapid):
            return check([make(program, offsets={"G54": (0, 0, 0)}, obstacles=[clamp],
                               rapid=rapid)])[0]
        self.assertTrue(run("straight").ok)
        self.assertTrue(run(("x", "y", "z")).ok)
        self.assertFalse(run(("z", "x", "y")).ok)
        self.assertFalse(run(None).ok)
        self.assertIn("box", run(None).error)

    def test_cycles_and_home(self):
        program = ("G21 G90 G54 G99\nT1 M6\nM3 S8000\nG83 X10 Z-5 R2 Q2 F100\nY20\nG80\n"
                   "G91 G28 Z0\nG28 X0\nM30\n")
        stock = box_obstacle("stock", (0, 100), (0, 100), (30, 50), stock=True)
        base = dict(offsets={"G54": (0, 0, 50)}, obstacles=[stock])
        kw = dict(base, home=(0, 0, 300), peck_clearance=1)
        good, no_home, no_peck, no_q = check([
            make(program, **kw), make(program, peck_clearance=1, **base),
            make(program, home=(0, 0, 300), **base), make(program.replace(" Q2", ""), **kw)])
        self.assertTrue(good.ok, good.error)
        self.assertIn("no home position", no_home.error)
        self.assertIn("peck clearance", no_peck.error)
        self.assertIn("Q", no_q.error)

    def test_arcs(self):
        # a circle of radius 20 mm round the origin, the tool of 6 mm radius, from (20, 0)
        def run(clamp, program, tolerance=0.01):
            return check([make(program, offsets={"G54": (0, 0, 0)}, obstacles=[clamp],
                               start=(20, 0, 0), arc_tolerance=tolerance, rapid="straight",
                               travel=((-100, -100, -50), (100, 100, 300)))])[0]
        quarter = "G21 G90 G54\nT1 M6\nM3 S1000\nG3 X0 Y20 I-20 J0 F100\nM30\n"
        long_way = quarter.replace("G3", "G2")
        # a clamp on the circle at 225 degrees: only the long way round (clockwise) passes it
        on_the_circle = box_obstacle("clamp", (-16, -12), (-16, -12), (-5, 5))
        self.assertTrue(run(on_the_circle, quarter).ok)
        refused = run(on_the_circle, long_way)
        self.assertFalse(refused.ok)
        self.assertIn("may touch", refused.error)
        # a clamp beside the circle at 45 degrees, 14 mm and 4 mm outside it
        beside = lambda c: box_obstacle("clamp", (c - 1, c + 1), (c - 1, c + 1), (-5, 5))
        self.assertTrue(run(beside(24.04), quarter).ok)
        self.assertFalse(run(beside(16.97), quarter).ok)
        # a full circle, and a start that is not on the circle
        full = "G21 G90 G54\nT1 M6\nM3 S1000\nG3 X20 Y0 I-20 J0 F100\nM30\n"
        self.assertFalse(run(on_the_circle, full).ok)
        self.assertTrue(run(box_obstacle("far", (40, 41), (40, 41), (-5, 5)), full).ok)
        off = run(beside(24.04), quarter.replace("X0 Y20", "X0 Y21"))
        self.assertIn("not on the circle", off.error)
        no_tolerance = run(beside(24.04), quarter, tolerance=None)
        self.assertIn("no radius tolerance", no_tolerance.error)

    def test_planes_g92_and_subprograms(self):
        def run(program, obstacles, **kw):
            args = dict(offsets={"G54": (0, 0, 0)}, obstacles=obstacles, start=(0, 0, 0),
                        arc_tolerance=0.01, rapid="straight",
                        travel=((-100, -100, -50), (100, 100, 300)))
            args.update(kw)
            return check([make(program, **args)])[0]
        # a quarter of a circle in the plane of Z and X (G18), from (0, 0, 20) to (20, 0, 0), the
        # centre at (20, 0, 20): it bulges down and to the left; a clamp 10 mm to the left and
        # below is clear, one at the lower left corner of the box (the arc itself passes 6 mm
        # from it) is not seen as clear, because the box is what is checked
        arc = "G21 G90 G54\nT1 M6\nM3 S1000\nG0 X0 Y0 Z20\nG18 G3 X20 Z0 I20 K0 F100\nM30\n"
        far = box_obstacle("clamp", (-40, -30), (-5, 5), (-50, -30))
        corner = box_obstacle("clamp", (3, 5), (-5, 5), (0, 2))
        self.assertTrue(run(arc, [far]).ok, run(arc, [far]).error)
        self.assertIn("may touch", run(arc, [corner]).error)
        # in the plane of Y and Z, with R
        yz = arc.replace("G18 G3 X20 Z0 I20 K0", "G19 G3 Y20 Z0 R20")
        self.assertTrue(run(yz, [far]).ok, run(yz, [far]).error)
        # G92: the tool is where it says; a later G54 is refused
        shifted = "G21 G90 G54\nT1 M6\nM3 S1000\nG92 X50\nG1 X60 F100\nM30\n"
        res = run(shifted, [far])
        self.assertTrue(res.ok, res.error)
        self.assertIn("after G92", run(shifted.replace("G1 X60", "G54 G1 X60"), [far]).error)
        # a subprogram, run twice: the second run reaches the clamp
        sub = ("G21 G91 G54\nT1 M6\nM3 S1000\nM98 P10 L{}\nM30\n"
               "O10\nG1 X30 F100\nM99\n")
        wall = box_obstacle("wall", (50, 60), (-5, 5), (-10, 10))
        self.assertTrue(run(sub.format(1), [wall]).ok)
        self.assertIn("line 7", run(sub.format(2), [wall]).error)
        self.assertIn("no subprogram", run(sub.format(1).replace("P10", "P11"), [wall]).error)

    def test_arcs_by_radius(self):
        # the same arcs as above, with R in place of I and J: no tolerance needed
        def run(clamp, program):
            return check([make(program, offsets={"G54": (0, 0, 0)}, obstacles=[clamp],
                               start=(20, 0, 0), rapid="straight",
                               travel=((-100, -100, -50), (100, 100, 300)))])[0]
        quarter = "G21 G90 G54\nT1 M6\nM3 S1000\nG3 X0 Y20 R20 F100\nM30\n"
        long_way = quarter.replace("G3 X0 Y20 R20", "G2 X0 Y20 R-20")
        on_the_circle = box_obstacle("clamp", (-16, -12), (-16, -12), (-5, 5))
        self.assertTrue(run(on_the_circle, quarter).ok)
        self.assertIn("may touch", run(on_the_circle, long_way).error)
        beside = lambda c: box_obstacle("clamp", (c - 1, c + 1), (c - 1, c + 1), (-5, 5))
        self.assertTrue(run(beside(24.04), quarter).ok)
        self.assertFalse(run(beside(16.97), quarter).ok)
        self.assertIn("less than half the chord", run(
            beside(24.04), quarter.replace("R20", "R10")).error)

    def test_cutter_compensation_and_more_cycles(self):
        # a clamp 8 mm from the line of the tool of 6 mm radius: free, until the tool axis may be
        # up to 3 mm off the programmed line
        clamp = box_obstacle("clamp", (10, 12), (8, 12), (-5, 5))
        program = "G21 G90 G54\nT1 M6\nM3 S1000\nG41 D1\nG1 X40 F100\nG40\nM30\n"
        kw = dict(offsets={"G54": (0, 0, 0)}, obstacles=[clamp], start=(0, 0, 0), rapid="straight",
                  travel=((-100, -100, -50), (100, 100, 300)))
        none, small, big = check([make(program, **kw),
                                  make(program, cutter_compensation_reach=1, **kw),
                                  make(program, cutter_compensation_reach=3, **kw)])
        self.assertIn("no reach for cutter compensation", none.error)
        self.assertTrue(small.ok, small.error)
        self.assertIn("may touch", big.error)
        # tapping and boring leave the hole at the feed; G73 needs its peck clearance
        hole = "G21 G90 G54\nT1 M6\nM3 S1000\nG84 X10 Y10 Z-5 R2 F100\nG80\nM30\n"
        far = box_obstacle("far", (60, 61), (60, 61), (-5, 5))
        ok73, no73 = check([
            make(hole.replace("G84", "G73").replace("R2", "R2 Q2"), peck_clearance=1,
                 offsets={"G54": (0, 0, 20)}, obstacles=[far], start=(0, 0, 100), rapid="straight"),
            make(hole.replace("G84", "G73").replace("R2", "R2 Q2"), offsets={"G54": (0, 0, 20)},
                 obstacles=[far], start=(0, 0, 100), rapid="straight")])
        self.assertTrue(ok73.ok, ok73.error)
        self.assertIn("peck clearance", no73.error)
        tap = check([make(hole, offsets={"G54": (0, 0, 20)}, obstacles=[far], start=(0, 0, 100),
                          rapid="straight")])[0]
        self.assertTrue(tap.ok, tap.error)


if __name__ == "__main__":
    unittest.main()
