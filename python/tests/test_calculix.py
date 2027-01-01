"""Tests of the reader of CalculiX results (pure Python, no checker needed)."""

import struct
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (faces_between, frd_times, frd_values, inp_tetrahedra,  # noqa: E402
                         read_dat, read_frd, tet_fem, tet_film)

#: A point of a text block: the mark, the number, the values.
NODES = [(1, (0, 0, 0)), (2, (1, 0, 0)), (30, (0, 1, 0)), (4, (0, 0, 1))]


def text_rows(rows):
    return "".join(f" -1{n:10d}" + "".join(f"{x:12.5E}" for x in v) + "\n" for n, v in rows)


def head(key, count, form):
    return f"    {key}{'':18}{count:12d}{'':37}{form:1d}\n"


def block(name, parts, time, count, form):
    """The head of a block of values; the last part is one that the viewer computes."""
    out = f"  100CL  101{time:12.9f}{count:12d}{'':20} 0    1{'':10}{form:2d}\n"
    out += f" -4  {name:8s}{len(parts):5d}    1\n"
    for i, p in enumerate(parts):
        out += f" -5  {p:8s}    1    2{i + 1:5d}    0" + ("    1ALL" if p == "ALL" else "") + "\n"
    return out


DISP = [(n, (-0.5 * n, -1e-3, 2e-10)) for n, _ in NODES]
MESH = (head("2C", 4, 1) + text_rows(NODES) + " -3\n" + head("3C", 1, 1) +
        f" -1{7:10d}{3:5d}{0:5d}{1:5d}\n -2" + "".join(f"{n:10d}" for n, _ in NODES) + "\n -3\n")
TEXT = ("    1C\n    1UPGM               CalculiX\n" + MESH +
        "    1PSTEP                         1           1           1\n" +
        block("DISP", ["D1", "D2", "D3", "ALL"], 1, 4, 1) + text_rows(DISP) + " -3\n" +
        block("NDTEMP", ["T"], 1, 4, 1) + text_rows([(n, (20.5,)) for n, _ in NODES]) + " -3\n" +
        block("NDTEMP", ["T"], 2, 4, 1) + text_rows([(n, (n,)) for n, _ in NODES]) + " -3\n" +
        " 9999\n")


class Frd(unittest.TestCase):
    def read(self, text, reader=read_frd):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "a.frd"
            path.write_bytes(text if isinstance(text, bytes) else text.encode())
            return reader(path)

    def refused(self, text, words, reader=read_frd):
        with self.assertRaises(ValueError) as e:
            self.read(text, reader)
        self.assertIn(words, str(e.exception))

    def test_text(self):
        r = self.read(TEXT)
        self.assertEqual(r["nodes"][30], (0, 1, 0))
        self.assertEqual(r["elements"], {7: (3, (1, 2, 30, 4))})
        self.assertEqual(r["results"][0]["parts"], ["D1", "D2", "D3"])
        self.assertEqual(frd_values(r, "DISP", [30, 1]), [(-15, -1e-3, 2e-10), (-.5, -1e-3, 2e-10)])
        self.assertEqual(frd_times(r, "NDTEMP"), [1, 2])
        self.assertEqual(frd_values(r, "NDTEMP", [4, 30], time=2), [4, 30])

    def test_binary(self):
        data = (b"    1C\n" + head("2C", 4, 3).encode() +
                b"".join(struct.pack("<i3d", n, *p) for n, p in NODES) +
                head("3C", 1, 2).encode() + struct.pack("<8i", 7, 3, 0, 1, 1, 2, 30, 4) +
                block("DISP", ["D1", "D2", "D3", "ALL"], 1, 4, 2).encode() +
                b"".join(struct.pack("<i3f", n, *v) for n, v in DISP) + b" 9999\n")
        r, t = self.read(data), self.read(TEXT)
        self.assertEqual((r["nodes"], r["elements"]), (t["nodes"], t["elements"]))
        for a, b in zip(frd_values(r, "DISP", [1, 2, 30, 4]), frd_values(t, "DISP", [1, 2, 30, 4])):
            for x, y in zip(a, b):
                self.assertAlmostEqual(x, y, places=6)
        for cut in range(10, len(data) - 1):
            with self.assertRaises(ValueError):
                self.read(data[:cut])

    def test_long_rows(self):
        parts = [f"P{i}" for i in range(8)]
        line = f" -1{1:10d}" + "".join(f"{i:12.5E}" for i in range(6)) + "\n -2" + " " * 10
        line += f"{6:12.5E}{7:12.5E}\n -3\n"
        r = self.read(block("SDV", parts, 1, 1, 1) + line + " 9999\n")
        self.assertEqual(r["results"][0]["values"], {1: tuple(range(8))})

    def test_refused(self):
        self.refused(TEXT[:-6], "cut short")
        self.refused(TEXT.replace(" 2.05000E+01", "         NaN", 1), "not a number")
        self.refused(TEXT.replace(" 2.05000E+01", " 2.05000E+1x", 1), "not a number")
        self.refused(TEXT.replace(text_rows(DISP[:1]), "", 1), "3 found")
        self.refused(TEXT.replace(text_rows(DISP[1:2]), text_rows(DISP[:1]), 1), "given twice")
        self.refused(TEXT.replace(f" -1{7:10d}{3:5d}", f" -1{7:10d}{6:5d}"), "wrong number")
        r = self.read(TEXT)
        for call, words in ((lambda: frd_values(r, "NDTEMP", [1]), "2 blocks"),
                            (lambda: frd_values(r, "STRESS", [1]), "DISP, NDTEMP"),
                            (lambda: frd_values(r, "DISP", [5]), "node 5"),
                            (lambda: frd_values(r, "DISP", [2], nodes=[(1.01, 0, 0)]),
                             "another mesh")):
            with self.assertRaises(ValueError) as e:
                call()
            self.assertIn(words, str(e.exception))

    def test_real_result(self):
        """A file written by CalculiX: the solver of this library gives the same temperatures, up
        to the digits in the file."""
        part = inp_tetrahedra(ROOT / "examples" / "data" / "calculix_block.inp")
        r = read_frd(ROOT / "examples" / "data" / "calculix_block.frd")
        U = frd_values(r, "NDTEMP", part["numbers"], nodes=part["nodes"])
        mesh = {"nodes": part["nodes"], "tetrahedra": part["tetrahedra"]}
        held, _ = faces_between(part["tetrahedra"], part["nsets"]["LEFT"])
        mine = tet_fem(a=.2, f=.001, fixed=[{"faces": held, "value": 20}], **mesh,
                       exchange=tet_film(faces=part["surfaces"]["COOLED"], film=.0005,
                                         outside=20, **mesh))
        self.assertLess(max(abs(x - y) for x, y in zip(U, mine)), 1e-4)

    def test_dat(self):
        text = ("\n                        S T E P       1\n\n"
                " displacements (vx,vy,vz) for set NREF and time  0.1000000E+01\n\n"
                "         1 -1.800000E+02 -7.206417E+01 -1.846496E-10\n\n"
                " total force (fx,fy,fz) for set NLOAD and time  0.1000000E+01\n\n"
                "       -9.707606E+03  1.074742E+00 -1.293957E-06\n")
        r = self.read(text, read_dat)
        self.assertEqual(r["tables"][0],
                         {"what": "displacements", "parts": ["vx", "vy", "vz"], "set": "NREF",
                          "time": 1, "rows": [[1, -180, -72.06417, -1.846496e-10]]})
        self.assertEqual(r["tables"][1]["rows"], [[-9707.606, 1.074742, -1.293957e-06]])
        self.assertEqual(r["skipped"], ["S T E P       1"])
        self.refused(text.replace("-7.206417E+01", "NaN"), "not a number", read_dat)


if __name__ == "__main__":
    unittest.main()
