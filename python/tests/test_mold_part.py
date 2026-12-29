"""The producer of ``mold-part`` certificates, and the checker's answers on small meshes (needs the
checker, as the other tests)."""

import struct
import unittest

from englib_cert import check, draft_sine, mold_part_certificate, read_stl, suggest_pull

#: A pyramid on a triangle in the plane z = 0 (mm): closed, counter-clockwise from outside.
VERTS = [(-10, -10, 0), (10, -10, 0), (0, 10, 0), (0, 0, 10)]
TRIS = [(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]


def make(verts=VERTS, tris=TRIS, **kw) -> dict:
    args = dict(pull=(0, 0, 1), parting_point=(0, 0, 0), min_draft_sine="0.4")
    args.update(kw)
    return mold_part_certificate(verts, tris, **args)


class Producer(unittest.TestCase):
    def test_draft_sine_rounds_up(self):
        self.assertEqual(str(draft_sine(0)), "0")
        self.assertEqual(str(draft_sine(90)), "1")
        self.assertEqual(str(draft_sine(1)), "0.017453")        # sin 1° = 0.0174524...
        self.assertEqual(str(draft_sine(30)), "0.500001")       # 0.5 is not reached by the float
        with self.assertRaises(ValueError):
            draft_sine(91)

    def test_arguments(self):
        with self.assertRaises(ValueError):
            make(min_draft_sine=None)                      # no draft at all
        with self.assertRaises(ValueError):
            make(min_draft_degrees=1)                      # two drafts
        with self.assertRaises(ValueError):
            make(pull=(0, 0, 0.5))
        with self.assertRaises(ValueError):
            make(tris=[(0, 1)])


def stl_binary(verts, tris) -> bytes:
    """The pyramid as a binary STL file: every corner is a separate float32 point."""
    out = bytearray(80) + struct.pack("<I", len(tris))
    for t in tris:
        out += struct.pack("<12fH", 0, 0, 0, *[c for i in t for c in verts[i]], 0)
    return bytes(out)


def stl_text(verts, tris) -> bytes:
    """The same as an ASCII STL file."""
    s = "solid pyramid\n"
    for t in tris:
        s += "facet normal 0 0 0\nouter loop\n"
        s += "".join("vertex %s %s %s\n" % tuple(verts[i]) for i in t)
        s += "endloop\nendfacet\n"
    return (s + "endsolid pyramid\n").encode()


class Stl(unittest.TestCase):
    def test_both_forms_give_the_same_mesh(self):
        for data in (stl_binary(VERTS, TRIS), stl_text(VERTS, TRIS)):
            verts, tris = read_stl(data)
            self.assertEqual(len(verts), 4)                # the corners are welded
            self.assertEqual(len(tris), 4)
            cert = mold_part_certificate(verts, tris, pull=(0, 0, 1), parting_point=(0, 0, 0),
                                         min_draft_sine="0.4")
            self.assertEqual(check([cert])[0].verdict, "demoldable")

    def test_rounding_and_errors(self):
        verts, _ = read_stl(stl_text([(0.1, 0.2, 0.3), (1, 0, 0), (0, 1, 0)], [(0, 1, 2)]))
        self.assertEqual([str(c) for c in verts[0]], ["0.1", "0.2", "0.3"])
        with self.assertRaises(ValueError):
            read_stl(b"not an stl file")


class Suggestion(unittest.TestCase):
    def test_finds_the_direction_and_the_checker_agrees(self):
        found = suggest_pull(VERTS, TRIS, min_draft_sine="0.4")
        self.assertEqual(found["pull"], (0, 0, 1))
        cert = mold_part_certificate(VERTS, TRIS, min_draft_sine="0.4", **found)
        self.assertEqual(check([cert])[0].verdict, "demoldable")

    def test_none_when_there_is_no_direction(self):
        self.assertIsNone(suggest_pull(VERTS, TRIS, min_draft_sine="0.95"))
        self.assertIsNone(suggest_pull(VERTS, TRIS, min_draft_sine="0.4", candidates=[(1, 0, 0)]))

    def test_a_tilted_part_needs_the_normal_of_a_face(self):
        # the pyramid turned by a rotation of 3-4-5, and made 5 times larger in x: no axis works
        tilted = [(5 * x, 4 * y - 3 * z, 3 * y + 4 * z) for x, y, z in VERTS]
        axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        self.assertIsNone(suggest_pull(tilted, TRIS, min_draft_sine="0.4", candidates=axes))
        found = suggest_pull(tilted, TRIS, min_draft_sine="0.4")
        self.assertEqual(found["pull"], (0, 3, -4))
        cert = mold_part_certificate(tilted, TRIS, min_draft_sine="0.4", **found)
        self.assertEqual(check([cert])[0].verdict, "demoldable")


class Checker(unittest.TestCase):
    def test_answers(self):
        good, hole, inside_out, wrong_way, steep, crossing = check([
            make(), make(tris=TRIS[:-1]), make(tris=[(a, c, b) for a, b, c in TRIS]),
            make(pull=(1, 0, 0)), make(min_draft_sine="0.95"),
            make(parting_point=(0, 0, 5))])
        self.assertTrue(good.ok, good.error)
        self.assertEqual(good.verdict, "demoldable")
        self.assertIn("not a closed oriented surface", hole.error)
        self.assertIn("volume is not positive", inside_out.error)
        self.assertIn("plane of parting", wrong_way.error)
        self.assertIn("less than the draft", steep.error)
        self.assertIn("crosses the plane of parting", crossing.error)

    def test_surface_checks(self):
        """The three checks that are asked for: a pinched vertex, a crossing, a thin wall."""
        twin = [(x + 3, y, z) for x, y, z in VERTS]
        two = VERTS + twin
        two_tris = TRIS + [(a + 4, b + 4, c + 4) for a, b, c in TRIS]
        # an inverted pyramid that has the corner 1 of the first as its corner 0
        down = [(10 + x + 10, -10 + y + 10, -z) for x, y, z in VERTS]
        index = {0: 1, 1: 4, 2: 5, 3: 6}
        pinch_tris = TRIS + [(index[a], index[c], index[b]) for a, b, c in TRIS]
        good, pinched, pinch_off, crossing, cross_off, thin, thick, bad_wall = check([
            make(no_pinch=True, no_crossing=True, min_wall=1),
            make(verts=VERTS + down[1:], tris=pinch_tris, min_draft_sine="0.1", no_pinch=True),
            make(verts=VERTS + down[1:], tris=pinch_tris, min_draft_sine="0.1"),
            make(verts=two, tris=two_tris, no_crossing=True),
            make(verts=two, tris=two_tris),
            make(min_wall=11), make(min_wall=1), make(min_wall=0)])
        self.assertTrue(good.ok, good.error)
        self.assertIn("is pinched", pinched.error)
        self.assertTrue(pinch_off.ok, pinch_off.error)
        self.assertIn("meet", crossing.error)
        self.assertTrue(cross_off.ok, cross_off.error)
        self.assertIn("thinner", thin.error)
        self.assertTrue(thick.ok, thick.error)
        self.assertIn("positive", bad_wall.error)

    def test_vertex_out_of_the_list_and_decimals(self):
        res = check([make(tris=TRIS + [(0, 1, 9)]), make(verts=[(0.0005, 0, 0)] + VERTS[1:])])
        self.assertIn("not in the list", res[0].error)
        self.assertIn("three decimals", res[1].error)


if __name__ == "__main__":
    unittest.main()
