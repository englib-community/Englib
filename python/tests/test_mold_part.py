"""The producer of ``mold-part`` certificates, and the checker's answers on small meshes (needs the
checker, as the other tests)."""

import unittest

from englib_cert import check, draft_sine, mold_part_certificate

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

    def test_vertex_out_of_the_list_and_decimals(self):
        res = check([make(tris=TRIS + [(0, 1, 9)]), make(verts=[(0.0005, 0, 0)] + VERTS[1:])])
        self.assertIn("not in the list", res[0].error)
        self.assertIn("three decimals", res[1].error)


if __name__ == "__main__":
    unittest.main()
