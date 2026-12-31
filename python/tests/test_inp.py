"""Tests of the ``.inp`` reader (pure Python, no checker needed)."""

import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import inp_triangles, read_inp, sides_between  # noqa: E402

#: A square of two triangles (the second is clockwise), as Abaqus/CAE writes a part.
SQUARE = """*Heading
** a comment
*Part, name=Plate
*Node
 10, 0., 0.
 20, 1e-1, 0., 0.
 30, 0.1, 0.1
 40, 0., 0.1
*Element, type=DC2D3,
 elset=all
 1, 10, 20, 30
 2, 10, 40,
 30
*Nset, nset=Left, internal
 10, 40
*Nset, nset=More
 left, 20
*Elset, elset=Both, generate
 1, 2, 1
*End Part
*Assembly, name=A
*Instance, name=Plate-1, part=Plate
*End Instance
*End Assembly
*Material, name=Steel
*Conductivity
 50.,
"""


def read(text, call=inp_triangles, **more):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "a.inp"
        p.write_text(text)
        return call(p, **more)


class Inp(unittest.TestCase):
    def test_mesh(self):
        m = read(SQUARE)
        self.assertEqual(m["nodes"], [(0, 0), (F(1, 10), 0), (F(1, 10), F(1, 10)), (0, F(1, 10))])
        self.assertEqual(m["triangles"], [(0, 1, 2), (0, 2, 3)])
        self.assertEqual(m["numbers"], [10, 20, 30, 40])
        self.assertEqual(m["nsets"], {"LEFT": [0, 3], "MORE": [0, 1, 3]})
        self.assertEqual(m["elsets"], {"ALL": [0, 1], "BOTH": [0, 1]})
        self.assertIn("CONDUCTIVITY", read(SQUARE, read_inp)["skipped"])

    def test_sides(self):
        m = read(SQUARE)
        held, rest = sides_between(m["triangles"], m["nsets"]["LEFT"])
        self.assertEqual(held, [(1, 2)])
        self.assertEqual(rest, [(0, 0), (0, 1), (1, 1)])

    def test_one_set(self):
        text = SQUARE + "*Elset, elset=One\n2\n"
        self.assertEqual(len(read(text, elset="one")["triangles"]), 1)
        with self.assertRaisesRegex(ValueError, "no element set 'two'"):
            read(text, elset="two")

    def test_what_changes_the_mesh_is_refused(self):
        moved = SQUARE.replace("part=Plate\n", "part=Plate\n 1., 0., 0.\n")
        cases = {"moved": moved, "INCLUDE": SQUARE + "*Include, input=b.inp\n",
                 "coordinate system": SQUARE.replace("*Node\n", "*Node, system=C\n"),
                 "NGEN": SQUARE + "*Ngen\n10, 20\n", "revolution": SQUARE.replace("DC2D3", "CAX3"),
                 "not CPS4": SQUARE.replace("DC2D3", "CPS4"),
                 "given twice": SQUARE.replace(" 20, 1e-1", " 10, 1e-1"),
                 "no node 50": SQUARE.replace("10, 20, 30", "10, 20, 50"),
                 "plane z = 0": SQUARE.replace(" 30, 0.1, 0.1", " 30, 0.1, 0.1, 1"),
                 "on a line": SQUARE.replace(" 30, 0.1, 0.1", " 30, 0.2, 0."),
                 "placed once": SQUARE + "*Instance, name=B, part=Plate\n",
                 "not reached": SQUARE.replace(" 1, 2, 1", " 1, 2, 3"),
                 "no set 'top'": SQUARE + "*Nset, nset=T\n top\n"}
        for message, text in cases.items():
            with self.subTest(message):
                self.assertNotEqual(text, SQUARE)
                with self.assertRaisesRegex(ValueError, message):
                    read(text)


if __name__ == "__main__":
    unittest.main()
