"""Tests of the ``.inp`` reader (pure Python, no checker needed)."""

import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import (faces_between, inp_tetrahedra, inp_triangles, read_inp,  # noqa: E402
                         sides_between, tet_boundary)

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


#: Two tetrahedra on both sides of the triangle 1-2-3; the second has a signed volume below 0.
SOLID = """*NODE, NSET=ALL
1, 0, 0, 0
2, 1, 0, 0
3, 0, 1, 0
4, 0, 0, 1
5, 0, 0, -1
*ELEMENT, TYPE=C3D4, ELSET=BODY
7, 1, 2, 3, 4
9, 1, 2, 3, 5
*NSET, NSET=WALL
1, 2, 4, 5
*SURFACE, NAME=Hot
7, S3
LOW, S2
*SURFACE, NAME=Skin, TYPE=ELEMENT
BODY,
*SURFACE, NAME=Dots, TYPE=NODE
WALL,
*ELSET, ELSET=LOW
9
*STEP
*END STEP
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

    def corners(self, m, name):
        """The corners of each face of a surface, as node numbers of the file."""
        return [{m["numbers"][a] for j, a in enumerate(m["tetrahedra"][k]) if j != i}
                for k, i in m["surfaces"][name]]

    def test_tetrahedra(self):
        m = read(SOLID, inp_tetrahedra)
        self.assertEqual(m["nodes"][4], (0, 0, -1))
        self.assertEqual([set(t) for t in m["tetrahedra"]], [{0, 1, 2, 3}, {0, 1, 2, 4}])
        for t in m["tetrahedra"]:
            p, q, r, s = (m["nodes"][a] for a in t)
            u, v, w = ([x - y for x, y in zip(e, p)] for e in (q, r, s))
            self.assertGreater(sum(u[i] * (v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2])
                                   for i in range(3)), 0)
        self.assertEqual(m["elsets"], {"BODY": [0, 1], "LOW": [1]})
        # S3 is 2-4-3; S2 is 1-4-2, where the element has node 5 in the fourth place
        self.assertEqual(self.corners(m, "HOT"), [{2, 3, 4}, {1, 2, 5}])
        self.assertEqual(m["surfaces"]["SKIN"], tet_boundary(m["tetrahedra"]))
        self.assertNotIn("DOTS", m["surfaces"])
        self.assertIn("SURFACE", read(SOLID, read_inp)["skipped"])

    def test_every_face_label(self):
        # the numbering of the faces in the manuals of both programs
        for label, nodes in {"S1": {1, 2, 3}, "S2": {1, 2, 4}, "S3": {2, 3, 4},
                             "S4": {1, 3, 4}}.items():
            m = read(SOLID.replace("7, S3\nLOW, S2", f"7, {label}"), inp_tetrahedra)
            self.assertEqual(self.corners(m, "HOT"), [nodes])

    def test_faces(self):
        m = read(SOLID, inp_tetrahedra)
        held, rest = faces_between(m["tetrahedra"], m["nsets"]["WALL"])
        self.assertEqual((len(held), len(rest)), (2, 4))
        one = read(SOLID, inp_tetrahedra, elset="low")
        self.assertEqual(len(one["tetrahedra"]), 1)
        self.assertEqual(self.corners(one, "HOT"), [{1, 2, 5}])

    def test_solids_that_are_refused(self):
        cases = {"not C3D10": SOLID.replace("C3D4", "C3D10"),
                 "in a plane": SOLID.replace("4, 0, 0, 1", "4, 1, 1, 0"),
                 "need 4 nodes": SOLID.replace("7, 1, 2, 3, 4", "7, 1, 2, 3"),
                 "no face 'S5'": SOLID.replace("7, S3", "7, S5"),
                 "no set 'top'": SOLID.replace("LOW, S2", "top, S2"),
                 "surface HOT is given twice": SOLID + "*SURFACE, NAME=hot\n7, S1\n"}
        for message, text in cases.items():
            with self.subTest(message), self.assertRaisesRegex(ValueError, message):
                self.assertNotEqual(text, SOLID)
                read(text, inp_tetrahedra)


if __name__ == "__main__":
    unittest.main()
