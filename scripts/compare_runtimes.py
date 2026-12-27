#!/usr/bin/env python3
"""Compare the requantisation laws of ``quantized-graph-proof`` with real runtimes.

    python3 scripts/compare_runtimes.py [--rounds N]

It runs one operation at a time, and compares output by output, in ONNX Runtime (package
``onnxruntime``) and in TensorFlow Lite (package ``tensorflow``, whose schema module also writes the
small models; ``ai-edge-litert`` too if it is there), on sums chosen near ties, at the ends of the range and at random, and prints how many
outputs each law gives. A runtime that is not installed is skipped: without any, it does nothing.
Install them in a virtual environment of their own. The results are a test on the processor at hand,
not a proof. ``docs/kinds/quantized-graph-proof.md`` has a table of them.
"""

from __future__ import annotations

import argparse
import math
import os
import random
import sys
from fractions import Fraction as F
from importlib import metadata
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
os.environ.setdefault("TF_CPP_MIN_LOG_LEVEL", "3")

try:
    import numpy as np
except ImportError:
    sys.exit("compare_runtimes: numpy is not installed, nothing to do")

from englib_cert import fixed_point_multiplier, requantize  # noqa: E402

FORMULA, ORT = "onnx-qlinear-10", "onnxruntime-float32-1.20"
XNN, AVERAGE = "litert-xnnpack-float32-2.18", "litert-average-2.18"
SINGLE, DOUBLE = "litert-single-rounding-2.18", "litert-double-rounding-2.18"
#: Outputs of one operation, the left shift of an addition of LiteRT, and its range.
WIDTH, ADD_SHIFT, LOW, HIGH = 256, 20, -128, 127
TOP = 2 ** 31 - 1
RNG = random.Random(0)


# -- models for ONNX Runtime, in the wire format of protobuf --------------------------------------

def varint(n):
    n, out = n % 2 ** 64, b""
    while n > 127:
        n, out = n >> 7, out + bytes([n & 127 | 128])
    return out + bytes([n])


def field(k, v):
    if isinstance(v, int):
        return varint(k << 3) + varint(v)
    v = v.encode() if isinstance(v, str) else v
    return varint(k << 3 | 2) + varint(len(v)) + v


TYPES = {"float32": 1, "uint8": 2, "int8": 3, "int32": 6}


def onnx_model(op, inputs, constants, shape, out_shape, dtype, domain=""):
    """One operation on the input ``x`` and constants."""
    def value(name, dims):
        dims = b"".join(field(1, field(1, d)) for d in dims)
        return field(1, name) + field(2, field(1, field(1, TYPES[dtype]) + field(2, dims)))

    def tensor(name, a):
        a = np.asarray(a)
        return (b"".join(field(1, d) for d in a.shape) + field(2, TYPES[a.dtype.name])
                + field(8, name) + field(9, a.tobytes()))
    node = b"".join(field(1, i) for i in inputs) + field(2, "y") + field(4, op)
    node += field(7, domain) if domain else b""
    graph = (field(1, node) + field(2, "g")
             + b"".join(field(5, tensor(k, v)) for k, v in constants.items())
             + field(11, value("x", shape)) + field(12, value("y", out_shape)))
    return (field(1, 8) + field(7, graph) + field(8, field(1, "") + field(2, 17))
            + field(8, field(1, "com.microsoft") + field(2, 1)))


# -- models for TensorFlow Lite -------------------------------------------------------------------

def lite_model(op, version, options, tensors):
    """One operation: the last of ``tensors`` is its output. Each is ``(shape, type, data, scales,
    zero, axis)``, with ``data`` ``None`` for an input."""
    import flatbuffers
    from tensorflow.lite.python import schema_py_generated as S
    model, code, graph, o = S.ModelT(), S.OperatorCodeT(), S.SubGraphT(), S.OperatorT()
    code.builtinCode = getattr(S.BuiltinOperator, op)
    code.deprecatedBuiltinCode, code.version = code.builtinCode, version
    model.version, model.buffers, model.operatorCodes = 3, [S.BufferT()], [code]
    graph.tensors = []
    for shape, kind, data, scales, zero, axis in tensors:
        t, q = S.TensorT(), S.QuantizationParametersT()
        q.scale = [float(s) for s in np.atleast_1d(scales)]
        q.zeroPoint, q.quantizedDimension = [int(zero)] * len(q.scale), axis
        t.shape, t.type, t.quantization = list(shape), getattr(S.TensorType, kind), q
        t.name, t.buffer = f"t{len(graph.tensors)}", 0
        if data is not None:
            b = S.BufferT()
            b.data = np.frombuffer(np.asarray(data).tobytes(), np.uint8)
            model.buffers.append(b)
            t.buffer = len(model.buffers) - 1
        graph.tensors.append(t)
    n = len(tensors) - 1
    graph.inputs = [i for i in range(n) if tensors[i][2] is None]
    graph.outputs, o.inputs, o.outputs = [n], list(range(n)), [n]
    name, values = options
    o.builtinOptions = getattr(S, name + "T")()
    for k, v in values.items():
        setattr(o.builtinOptions, k, v)
    o.opcodeIndex, o.builtinOptionsType = 0, getattr(S.BuiltinOptions, name)
    graph.operators, model.subgraphs = [o], [graph]
    b = flatbuffers.Builder(1024)
    b.Finish(model.Pack(b), b"TFL3")
    return bytes(b.Output())


def lite_runtimes():
    """The interpreters: a name and a function from a model and its inputs to its output."""
    found = []
    for package, module in (("tensorflow", "tensorflow.lite.python.interpreter"),
                            ("ai_edge_litert", "ai_edge_litert.interpreter")):
        try:
            m = __import__(module, fromlist=["Interpreter"])
        except ImportError:
            continue
        named = " ".join([package, metadata.version(metadata.packages_distributions()[package][0])])
        for kernels, kind in (("reference", "BUILTIN_REF"), ("default, XNNPACK", "AUTO"),
                              ("optimised, no XNNPACK", "BUILTIN_WITHOUT_DEFAULT_DELEGATES")):
            def run(model, xs, m=m, kind=getattr(m.OpResolverType, kind)):
                it = m.Interpreter(model_content=model, experimental_op_resolver_type=kind,
                                   num_threads=1)
                it.allocate_tensors()
                for d, x in zip(it.get_input_details(), xs):
                    it.set_tensor(d["index"], x)
                it.invoke()
                return it.get_tensor(it.get_output_details()[0]["index"]).ravel()
            found.append((f"{named}, {kernels}", run))
    return found


# -- the laws -------------------------------------------------------------------------------------

def f32(x):
    return np.float32(x)


def frac(x):
    return F(float(x))


def clamped(v, zero, low=LOW, high=HIGH):
    return max(low, min(high, v + zero))


def fixed(law, x, factor):
    M, s = fixed_point_multiplier(F(factor))
    return requantize(law, x, multiplier=M, shift=s)


def ties_up(x, factor):
    """Two roundings, the second with ties up: the optimised kernels of LiteRT; not a law."""
    M, s = fixed_point_multiplier(F(factor))
    high = ((x << max(s, 0)) * M + 2 ** 30) >> 31
    e = max(-s, 0)
    return (high + (1 << e >> 1)) >> e


class Count:
    """How many outputs agree, for each runtime, operation and law."""

    def __init__(self):
        self.rows: dict = {}

    def add(self, who, op, law, ours, theirs):
        r = self.rows.setdefault((who, op, law), [0, 0])
        r[0] += sum(int(a) == int(b) for a, b in zip(ours, theirs))
        r[1] += len(ours)

    def show(self):
        for (who, op, law), (same, n) in self.rows.items():
            print(f"{who:48s} {op:26s} {law:30s} {same}/{n}" + (" equal" if same == n else ""))


def scales(kind):
    """An input scale, weight scales and an output scale: powers of two, which give ties, or at
    random."""
    if kind == 0:
        return f32(.5), f32([2.0 ** -RNG.randrange(20) for _ in range(WIDTH)]), f32(1)
    if kind == 1:
        some = [.5, .25, .125, 1 / 3, .1, .75, 1 / 1024]
        return f32(1), f32([RNG.choice(some) for _ in range(WIDTH)]), f32(1)
    least = -16 if kind == 2 else -9
    return (f32(RNG.uniform(.001, .1)),
            f32([math.exp(RNG.uniform(least, -3)) for _ in range(WIDTH)]), f32(RNG.uniform(.01, 1)))


def total(factor):
    """A sum whose multiple by ``factor`` is near a tie, near 0, or beyond the range."""
    t = RNG.choice([RNG.uniform(-128, 128), RNG.randrange(-128, 128) + .5, RNG.uniform(-1, 1),
                    RNG.uniform(-300, 300)])
    return max(-TOP, min(TOP, round(t / factor) + RNG.choice([0, 0, 0, 1, -1])))


def onnxruntime(count, rounds):
    import onnxruntime as rt

    def run(model, x):
        return rt.InferenceSession(model, providers=["CPUExecutionProvider"]).run(
            None, {"x": x})[0].ravel()
    who = f"onnxruntime {rt.__version__}"
    for t in range(rounds):
        for kind, low, high in ((np.int8, -128, 127), (np.uint8, 0, 255)):
            xs, ws, ys = scales(t % 4)
            zx, zy = RNG.randrange(low, high + 1), RNG.randrange(low, high + 1)
            # the input is its zero point, so that each sum is a bias
            sums = [total(float(xs) * float(w) / float(ys)) for w in ws]
            zeros = np.zeros(WIDTH, np.int8)
            c = dict(xs=xs, xz=kind(zx), w=np.ones((WIDTH, 1, 1, 1), np.int8), ws=ws, wz=zeros,
                     ys=ys, yz=kind(zy), b=np.array(sums, np.int32))
            y = run(onnx_model("QLinearConv", ["x", *c], c, (1, 1, 1, 1), (1, WIDTH, 1, 1),
                               kind.__name__), np.full((1, 1, 1, 1), zx, kind))
            for law, f in ((ORT, [frac(f32(f32(xs * w) / ys)) for w in ws]),
                           (FORMULA, [frac(xs) * frac(w) / frac(ys) for w in ws])):
                count.add(who, f"QLinearConv {kind.__name__}", law, [
                    clamped(requantize(law, a, multiplier=m), zy, low, high)
                    for a, m in zip(sums, f)], y)
            for top in (127, 64):
                x = np.array([[RNG.randrange(low, high + 1) for _ in range(24)]], kind)
                w = np.array([[RNG.randrange(-top, top + 1) for _ in range(WIDTH)]
                              for _ in range(24)], np.int8)
                sums = ((x.astype(int) - zx) @ w.astype(int)).ravel()
                ys = f32(np.abs(sums * (ws.astype(float) * float(xs))).max() / 120)
                c = dict(xs=xs, xz=kind(zx), w=w, ws=ws, wz=zeros, ys=ys, yz=kind(zy))
                y = run(onnx_model("QLinearMatMul", ["x", *c], c, (1, 24), (1, WIDTH),
                                   kind.__name__), x)
                count.add(who, f"QLinearMatMul {kind.__name__} ({top})", ORT, [
                    clamped(requantize(ORT, int(a), multiplier=frac(f32(f32(xs * v) / ys))), zy,
                            low, high) for a, v in zip(sums, ws)], y)


def lite(count, rounds):
    runtimes = lite_runtimes()
    steps = dict(strideH=1, strideW=1, padding=1)
    conv = dict(steps, dilationHFactor=1, dilationWFactor=1)
    one, shape = np.ones(WIDTH, np.int8), (1, 1, 1, WIDTH)
    for t in range(rounds):
        xs, ws, ys = scales(t % 4)
        zx, zy = RNG.randrange(LOW, HIGH + 1), RNG.randrange(LOW, HIGH + 1)
        x = np.full((1, 1, 1, 1), zx, np.int8)
        for op in ("CONV_2D", "DEPTHWISE_CONV_2D", "FULLY_CONNECTED"):
            dense = op == "FULLY_CONNECTED"
            w = ws[:1] if dense else ws
            # the product of the scales: in binary32 for a dense layer, in binary64 for the others
            factors = [(float(f32(xs * v)) if dense else float(xs) * float(v)) / float(ys)
                       for v in w] * (WIDTH if dense else 1)
            if max(factors) >= 1:
                continue
            sums = [total(f) for f in factors]
            axis = 3 if op == "DEPTHWISE_CONV_2D" else 0
            form = {"CONV_2D": (WIDTH, 1, 1, 1), "DEPTHWISE_CONV_2D": shape}.get(op, (WIDTH, 1))
            options = {"CONV_2D": ("Conv2DOptions", conv), "DEPTHWISE_CONV_2D":
                       ("DepthwiseConv2DOptions", dict(conv, depthMultiplier=WIDTH))
                       }.get(op, ("FullyConnectedOptions", {}))
            model = lite_model(op, 4 if dense else 3, options, [
                ((1, 1) if dense else x.shape, "INT8", None, xs, zx, 0),
                (form, "INT8", one, w, 0, axis),
                ((WIDTH,), "INT32", np.array(sums, np.int32), xs * w, 0, 0),
                ((1, WIDTH) if dense else shape, "INT8", None, ys, zy, 0)])
            ours = {law: [clamped(fixed(law, a, f), zy) for a, f in zip(sums, factors)]
                    for law in (SINGLE, DOUBLE)}
            single = [frac(f32(f32(xs * v) / ys)) for v in w] * (WIDTH if dense else 1)
            ours[XNN] = [clamped(requantize(XNN, a, multiplier=m), zy)
                         for a, m in zip(sums, single)]
            ours["(two roundings, ties up)"] = [clamped(ties_up(a, f), zy)
                                                for a, f in zip(sums, factors)]
            for who, run in runtimes:
                y = run(model, [x.reshape(1, 1) if dense else x])
                for law, e in ours.items():
                    count.add(who, op, law, e, y)
    for t in range(max(1, rounds // 10)):
        addition(count, runtimes, t)
        for h, w in ((2, 2), (3, 3), (7, 7), (5, 3)):
            x = np.array([RNG.randrange(-128, 128) if k % 2 else RNG.randrange(-3, 4)
                          for k in range(h * w * WIDTH)], np.int8).reshape(1, h, w, WIDTH)
            model = lite_model("AVERAGE_POOL_2D", 2, (
                "Pool2DOptions", dict(steps, filterHeight=h, filterWidth=w)),
                [(x.shape, "INT8", None, .05, 3, 0), (shape, "INT8", None, .05, 3, 0)])
            e = [requantize(AVERAGE, int(v), divisor=h * w) for v in x.astype(int).sum((1, 2))[0]]
            for who, run in runtimes:
                count.add(who, "AVERAGE_POOL_2D", AVERAGE, e, run(model, [x]))


def addition(count, runtimes, t):
    """``ADD`` on every pair of 8-bit inputs."""
    a, b = (v.astype(np.int8).reshape(1, -1) for v in np.meshgrid(*[np.arange(-128, 128)] * 2))
    s = [f32(v) for v in ((.5, .25, .5) if t == 0 else (RNG.uniform(.003, .1) for _ in range(3)))]
    s[2] = max(s[2], f32((s[0] + s[1]) / 3))
    z = [RNG.randrange(LOW, HIGH + 1) for _ in range(3)]
    model = lite_model("ADD", 2, ("AddOptions", {}),
                       [(a.shape, "INT8", None, s[i], z[i], 0) for i in range(3)])
    twice = 2 * max(float(s[0]), float(s[1]))
    for law in (SINGLE, DOUBLE):
        p, q = ({v: fixed(law, (v - z[i]) << ADD_SHIFT, float(s[i]) / twice)
                 for v in range(-128, 128)} for i in (0, 1))
        out = {v: clamped(fixed(law, v, twice / ((1 << ADD_SHIFT) * float(s[2]))), z[2])
               for v in {p[int(i)] + q[int(j)] for i, j in zip(a[0], b[0])}}
        e = [out[p[int(i)] + q[int(j)]] for i, j in zip(a[0], b[0])]
        for who, run in runtimes:
            count.add(who, "ADD", law, e, run(model, [a, b]))


def main() -> int:
    ap = argparse.ArgumentParser(description="Compare the requantisation laws with runtimes.")
    ap.add_argument("--rounds", type=int, default=60, help="rounds of 256 outputs")
    rounds = ap.parse_args().rounds
    count = Count()
    for name, part in (("onnxruntime", onnxruntime), ("tensorflow", lite)):
        try:
            __import__(name)
        except ImportError:
            print(f"compare_runtimes: {name} is not installed, skipped")
            continue
        part(count, rounds)
    count.show()
    return 0


if __name__ == "__main__":
    sys.exit(main())
