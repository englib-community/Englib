"""Tests of the ``.vtu`` reader and of the ``prediction`` producer (pure Python, no checker
needed)."""

import base64
import struct
import sys
import tempfile
import unittest
import zlib
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import prediction_model, read_vtu, vtu_triangles  # noqa: E402

POINTS = [0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0]
#: The second triangle is clockwise.
ARRAYS = {"Points": ("Float64", "d", POINTS), "connectivity": ("Int64", "q", [0, 1, 2, 1, 2, 3]),
          "offsets": ("Int64", "q", [3, 6]), "types": ("UInt8", "B", [5, 5]),
          "u": ("Float32", "f", [0.0, 1.0, 2.0, 3.5])}


def coded(letter, values, form):
    raw = struct.pack(f"<{len(values)}{letter}", *values)
    if form == "zlib":
        cut = max(1, len(raw) // 2)
        parts = [zlib.compress(raw[:cut]), zlib.compress(raw[cut:])]
        head = struct.pack("<5I", 2, cut, len(raw) - cut, *map(len, parts))
        return base64.b64encode(head) + base64.b64encode(b"".join(parts))
    data = struct.pack("<I", len(raw)) + raw
    return data if form == "raw" else base64.b64encode(data)


def vtu(form, types=None):
    """A small file in one of the forms solvers write: text, base64, zlib, raw appended."""
    appended = b""

    def array(name):
        nonlocal appended
        kind, letter, values = ARRAYS[name]
        if name == "types" and types:
            values = types
        n = 3 if name == "Points" else 1
        a = f'<DataArray type="{kind}" Name="{name}" NumberOfComponents="{n}" '
        if form == "ascii":
            return a + f'format="ascii">{" ".join(map(str, values))}</DataArray>'
        data = coded(letter, values, form)
        if form == "raw":
            a += f'format="appended" offset="{len(appended)}"/>'
            appended += data
            return a
        return a + f'format="binary">\n{data.decode()}\n</DataArray>'
    pack = ' compressor="vtkZLibDataCompressor"' if form == "zlib" else ""
    text = (f'<?xml version="1.0"?><VTKFile type="UnstructuredGrid" '
            f'byte_order="LittleEndian"{pack}>'
            '<UnstructuredGrid><Piece NumberOfPoints="4" NumberOfCells="2"><Points>'
            f'{array("Points")}</Points><Cells>{array("connectivity")}{array("offsets")}'
            f'{array("types")}</Cells><PointData>{array("u")}</PointData></Piece>'
            '</UnstructuredGrid>')
    end = b"</VTKFile>"
    if form == "raw":
        end = b'<AppendedData encoding="raw">_' + appended + b"</AppendedData>" + end
    return text.encode() + end


class Vtu(unittest.TestCase):
    def read(self, content, call, *args):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "a.vtu"
            p.write_bytes(content)
            return call(p, *args)

    def test_every_form_gives_the_same(self):
        want = self.read(vtu("ascii"), read_vtu)
        self.assertEqual(want["cells"], [[0, 1, 2], [1, 2, 3]])
        self.assertEqual(want["point_data"]["u"], [0.0, 1.0, 2.0, 3.5])
        for form in ("base64", "zlib", "raw"):
            with self.subTest(form=form):
                self.assertEqual(self.read(vtu(form), read_vtu), want)

    def test_triangles_are_turned_counterclockwise(self):
        nodes, triangles, values = self.read(vtu("zlib"), vtu_triangles, "u")
        for a, b, c in triangles:
            (x0, y0), (x1, y1), (x2, y2) = nodes[a], nodes[b], nodes[c]
            self.assertGreater((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0), 0)
        self.assertEqual(values, [0.0, 1.0, 2.0, 3.5])

    def test_what_is_not_read_is_said(self):
        with self.assertRaisesRegex(ValueError, "no field 'T'"):
            self.read(vtu("ascii"), vtu_triangles, "T")
        with self.assertRaisesRegex(ValueError, "only triangles"):
            self.read(vtu("ascii", types=[5, 22]), vtu_triangles, "u")
        with self.assertRaisesRegex(ValueError, "cut short"):
            self.read(vtu("raw").replace(b'offset="0"', b'offset="9999"'), read_vtu)


class Model(unittest.TestCase):
    INPUTS = [{"role": "load", "reference": 2}, {"role": "coefficient", "reference": 4}]
    BOX = [(1, 4), (2, 8)]

    def range(self, lo, hi, **more):
        return prediction_model({"goal": {"lo": lo, "hi": hi}}, self.INPUTS, self.BOX, **more)

    def test_same_as_the_checker(self):
        """The numbers of ``Tests/Prediction.lean``."""
        self.assertEqual(self.range(10, 12), (F(5, 2), 48))
        self.assertEqual(self.range(-12, -10), (-48, F(-5, 2)))
        self.assertEqual(self.range(-1, 1), (-4, 4))
        self.assertEqual(self.range(10, 12, scale=-1), (-48, F(-5, 2)))


if __name__ == "__main__":
    unittest.main()
