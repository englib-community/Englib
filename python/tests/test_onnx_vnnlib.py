"""Tests of the producer of ``onnx-vnnlib-proof`` (``englib_cert.onnx_vnnlib``): the reader of ONNX
files, the queries of version 2.0 and the graph of several networks. They need no checker; those
that search for proofs need numpy.
"""

from __future__ import annotations

import struct
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import graph_eval, onnx_nodes  # noqa: E402
from englib_cert.arrays import resolve  # noqa: E402
from englib_cert.onnx_vnnlib import (OnnxNet, OnnxVnnlibCounterexample, _aliases,  # noqa: E402
                                     _box, _merge, _Query, _run, onnx_vnnlib_proof_certificate)
from englib_cert.vnnlib import parse_vnnlib  # noqa: E402

try:
    import numpy  # noqa: F401
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

ROOT = Path(__file__).resolve().parents[2]
MODELS = ROOT / "examples" / "models"
FILES = ROOT / "examples" / "certificates" / "onnx"


def vint(n):
    return bytes([n]) if n < 128 else bytes([n % 128 + 128]) + vint(n >> 7)


def msg(field, body):
    body = body.encode() if isinstance(body, str) else body
    return vint(8 * field + 2) + vint(len(body)) + body


def num(field, n):
    return vint(8 * field) + vint(n)


def tensor(name, dims, kind, raw):
    return msg(5, b"".join(num(1, d) for d in dims) + num(2, kind) + msg(8, name) + msg(9, raw))


def info(field, name, dims):
    shape = b"".join(msg(1, num(1, d)) for d in dims)
    return msg(field, msg(1, name) + msg(2, msg(1, num(1, 1) + msg(2, shape))))


def node(op, ins, out, attrs=b""):
    return msg(1, b"".join(msg(1, i) for i in ins) + msg(2, out) + msg(4, op) + attrs)


#: The attribute ``transB = 1`` of ``Gemm``.
TRANS_B = msg(5, msg(1, "transB") + num(3, 1) + num(20, 2))


def model(dims, graph, opset=13):
    return num(1, 8) + msg(8, num(2, opset)) + msg(7, graph + info(11, "x", dims)
                                                   + info(12, "y", []))


class Reader(unittest.TestCase):
    def test_small_cnn(self):
        """The two readers of ONNX files agree, but for the rounding of the batch normalisation."""
        data = (MODELS / "small_cnn.onnx").read_bytes()
        net = OnnxNet(data)
        nodes, shape = onnx_nodes(data)
        self.assertEqual(net.inputs, [[1] + shape])
        x = [F(k % 7, 7) for k in range(36)]
        for a, b in zip(net.run(x)[-1], graph_eval(nodes, x), strict=True):
            self.assertLess(abs(a - b), F(1, 2 ** 40))

    def test_types(self):
        """Weights of each floating-point type have the exact value of their bytes."""
        for kind, code in ((1, "<f"), (11, "<d"), (10, "<e"), (16, "<f")):
            raw = struct.pack(code, 0.1)
            want = struct.unpack(code, raw)[0]
            if kind == 16:                      # the upper half of a binary32 number
                raw = raw[2:]
                want = struct.unpack("<f", b"\0\0" + raw)[0]
            net = OnnxNet(model([1], tensor("c", [1], kind, raw) + node("Mul", ["x", "c"], "y")))
            self.assertEqual(net.run([1])[-1], [F(want)])

    def test_refused(self):
        nan = struct.pack("<f", float("nan"))
        for data in (model([1], node("Erf", ["x"], "y")), model([1], node("Relu", ["z"], "y")),
                     model([1], tensor("c", [1], 1, nan) + node("Add", ["x", "c"], "y")),
                     model([1, 2], node("Mul", ["x", "x"], "y")),
                     model([2, 2], node("Softmax", ["x"], "y"))):
            with self.assertRaises(ValueError):
                OnnxNet(data)


class Queries(unittest.TestCase):
    TEXT = """(vnnlib-version <2.0>) ; [ a comment
        (declare-network f (declare-input A real [1, 2]) (declare-hidden H real [2] "h")
          (declare-output B real []))
        (declare-network g (equal-to f) (declare-input C real [1,2]) (declare-output D real []))
        (assert (<= C[0, 1] D)) (assert (!= H[1] B)) (assert (== A[0,0] C[0,0]))"""

    def test_version_2(self):
        q = _Query(self.TEXT)
        self.assertEqual([net[0] for net in q.nets], ["f", "g"])
        self.assertTrue(q.real)
        p = parse_vnnlib(q.text)
        self.assertEqual((p.n_inputs, p.n_outputs, len(p.disjuncts)), (4, 4, 2))
        atom = p.disjuncts[0][0]
        self.assertEqual((atom.x_coef, atom.y_coef), ((0, 0, 0, 1), (0, 0, 0, -1)))

    def test_refused(self):
        for a, b in (("C[0, 1]", "C[0, 2]"), ("C[0, 1]", "C[1]"), ("<2.0>", "<2.1>")):
            with self.assertRaises(ValueError):
                _Query(self.TEXT.replace(a, b))

    def test_aliases(self):
        self.assertEqual(_aliases(5, [(3, 1), (4, 3), (0, 0)]), [0, 1, 2, 1, 1])

    def test_box(self):
        """Bounds that come from a comparison of two inputs."""
        q = parse_vnnlib("(declare-const X_0 Real)(declare-const X_1 Real)(declare-const Y_0 Real)"
                         "(assert (and (<= 0 X_0) (<= X_1 1) (>= X_1 (+ X_0 0.25))))")
        lo, hi = _box(2, q.disjuncts[0])
        self.assertEqual((lo, hi), ([0, F(1, 4)], [F(3, 4), 1]))

    def test_merge(self):
        """Two networks side by side give the values named, one after the other."""
        ops = [("affine", 0, [[(0, 1), (1, 2)], [(1, -1)]], [0, 1]), ("relu", 1)]
        both = _merge(4, [([0, 1], ops, [(1, 2), (2, 2)]), ([3, 2], ops, [(2, 2)])])
        x = [F(1), F(2), F(3), F(4)]
        one, two = _run(ops, x[:2]), _run(ops, [x[3], x[2]])
        self.assertEqual(_run(both, x)[-1], one[1] + one[2] + two[2])
        self.assertEqual(_merge(2, [([0, 1], ops, [(2, 2)])]), ops)


@unittest.skipUnless(HAS_NUMPY, "numpy is needed to search for proofs")
class Proofs(unittest.TestCase):
    def test_examples(self):
        nets = {"slow": FILES / "stopping.onnx", "fast": FILES / "stopping.onnx"}
        cert = onnx_vnnlib_proof_certificate(nets, FILES / "stopping_faster.vnnlib",
                                             folder=FILES.parent)
        self.assertEqual(cert["networks"][1]["onnx"]["file"], "onnx/stopping.onnx")
        self.assertEqual(len(cert["proofs"]), 1)
        self.assertTrue(cert["proofs"][0])
        self.assertEqual(bytes(resolve(cert, FILES.parent)["property"]),
                         (FILES / "stopping_faster.vnnlib").read_bytes())

    def test_twins(self):
        """The bounds of two networks that are nearly the same hold at random inputs, are better for
        the difference, and the certificate names the twins."""
        import numpy as np

        from englib_cert._box_search import Boxes, Twins
        gen = np.random.default_rng(4)
        W = [np.round(gen.normal(size=s), 3) for s in ((5, 3), (5, 5), (2, 5))]
        ops, near = [], []
        for k, w in enumerate(W):
            for out, rows in ((ops, w), (near, w + np.round(gen.uniform(-1, 1, w.shape) / 500, 5))):
                out.append(("affine", 2 * k, [[(j, F(str(v))) for j, v in enumerate(r)]
                                              for r in rows], [F(k, 7)] * len(rows)))
                if k < 2:
                    out.append(("relu", 2 * k + 1))
        # with a sum in each network: the second layer plus the first one
        for net in (ops, near):
            net.insert(3, ("add", 3, 1))
            net[4:] = [("relu", 4), ("affine", 5, *net[5][2:])]
        whole = _merge(3, [([0, 1, 2], net, [(6, 2)]) for net in (ops, near)])
        lo, hi = np.full((4, 3), -1.0), np.linspace(-0.5, 1, 12).reshape(4, 3)
        S = Boxes(whole, lo[0], hi[0])
        pairs = {8 + k: 1 + k for k in range(7)}
        self.assertTrue(Twins.fits(S, pairs))
        self.assertFalse(Twins.fits(S, {9: 1, 10: 2}))
        T = Twins(S, pairs)
        C = np.repeat(np.array([[-1.0, 0, 1, 0], [1, 0, -1, 0], [0, 1, 0, -1], [0, 2, 1, -2]]), 4, 0)
        b = np.tile(np.arange(4), 4)
        val, plain = (G.down(G.top, C, 0.0, 0.0, *G.ranges_of(lo, hi), [None] * G.top, b)[0]
                      for G in (T, S))
        for p in range(16):
            y = S.run(gen.uniform(lo[b[p]], hi[b[p]], (200, 3)))[-1]
            self.assertTrue((y @ C[p] >= val[p] - 1e-9).all())
        self.assertTrue((val[:12] > plain[:12] + 0.05).all())
        nets = {"exact": FILES / "stopping.onnx", "coarse": FILES / "stopping_coarse.onnx"}
        cert = onnx_vnnlib_proof_certificate(nets, FILES / "stopping_near.vnnlib")
        self.assertEqual(cert["twins"], [[1, 1 + cert["twins"][0][2], cert["twins"][0][2]]])

    def test_middle(self):
        """A solution in the middle of the box is found before any search, with many inputs: here the
        sum of the sizes of 10 inputs in [-1, 1] is below 1 / 100 only near 0."""
        n = 10
        both = [float((i == j) - (i == j + n)) for i in range(2 * n) for j in range(n)]
        nodes = tensor("W", [2 * n, n], 1, struct.pack(f"<{len(both)}f", *both)) + tensor(
            "V", [1, 2 * n], 1, struct.pack(f"<{2 * n}f", *[1.0] * 2 * n)) + node(
                "Gemm", ["x", "W"], "h", TRANS_B) + node("Relu", ["h"], "r") + node(
                    "Gemm", ["r", "V"], "y", TRANS_B)
        lines = [f"(declare-const X_{j} Real)" for j in range(n)] + ["(declare-const Y_0 Real)"]
        lines += [f"(assert (>= X_{j} -1))(assert (<= X_{j} 1))" for j in range(n)]
        lines.append("(assert (<= Y_0 0.01))")
        with tempfile.TemporaryDirectory() as tmp:
            net, prop = Path(tmp) / "net.onnx", Path(tmp) / "prop.vnnlib"
            net.write_bytes(model([1, n], nodes))
            prop.write_text("\n".join(lines))
            with mock.patch("englib_cert._graph_backward.search", side_effect=AssertionError):
                with self.assertRaises(OnnxVnnlibCounterexample) as e:
                    onnx_vnnlib_proof_certificate(net, prop)
        self.assertEqual(e.exception.input, [0] * n)

    def test_hints(self):
        nets = {"slow": FILES / "stopping.onnx", "fast": FILES / "stopping.onnx"}
        cut = {"split": ["input", 0], "value": 0.5, "below": {}, "above": {}}
        cert = onnx_vnnlib_proof_certificate(nets, FILES / "stopping_faster.vnnlib", hints=[cut])
        self.assertEqual(cert["proofs"][0][0], {"split": [0, 0], "value": 0.5})
        with self.assertRaises(ValueError):
            onnx_vnnlib_proof_certificate(nets, FILES / "stopping_faster.vnnlib", hints=[])

    def test_solution(self):
        """The solution of a false query gives each of two equal inputs its value."""
        nets = {"exact": FILES / "stopping.onnx", "coarse": FILES / "stopping_coarse.onnx"}
        with self.assertRaises(OnnxVnnlibCounterexample) as e:
            onnx_vnnlib_proof_certificate(nets, FILES / "stopping_closer.vnnlib")
        x, y = e.exception.input, e.exception.output
        self.assertEqual(x[:2], x[2:])
        self.assertGreaterEqual(abs(y[0] - y[1]), F(1, 1000))


if __name__ == "__main__":
    unittest.main()
