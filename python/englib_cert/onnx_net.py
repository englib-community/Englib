"""Networks read from ONNX files, as the nodes of ``net-graph-bounds`` and ``net-graph-slopes``.

The reader decodes the ONNX protobuf itself (no ``onnx`` package needed). It takes inference
graphs of one input with a batch of one, in the layout NCHW, made of:
- ``Gemm``, ``MatMul`` (weights as initializers), ``Conv`` (no groups or dilation, symmetric
  padding), ``BatchNormalization`` (folded, see below);
- ``Relu``, ``LeakyRelu``, ``Sigmoid``, ``Tanh``, ``Softmax`` (over the last axis of a vector);
- ``Add`` of two tensors (a residual connection) or of a constant, ``Sub`` and ``Mul`` by a
  constant, ``MaxPool`` (no padding);
- ``Flatten``, ``Reshape`` to a vector, ``Identity`` and ``Dropout`` (nothing to do).

Weights stored in float32, float64, float16 or bfloat16 become exact fractions: the certificate
is about the network the file holds. ``BatchNormalization`` is the exception: its factor
``scale / sqrt(var + epsilon)`` is computed in binary64 and then made exact, so the certificate
is about the folded network, within a relative 2⁻⁵³ of each factor. Anything else is refused,
with its name.
"""

from __future__ import annotations

import math
import struct
from fractions import Fraction
from pathlib import Path

__all__ = ["onnx_nodes"]


# ---------------------------------------------------------------------------------------------
# protobuf wire format
# ---------------------------------------------------------------------------------------------

def _varint(b: bytes, i: int) -> tuple[int, int]:
    shift = result = 0
    while True:
        if i >= len(b):
            raise ValueError("ONNX: truncated varint")
        c = b[i]
        i += 1
        result |= (c & 0x7F) << shift
        if c < 0x80:
            return result, i
        shift += 7


def _fields(b: bytes) -> list[tuple[int, int, object]]:
    """The fields of a message: ``(number, wire type, value)``; a value is an ``int`` for
    varints and fixed widths, ``bytes`` for length-delimited fields."""
    out, i = [], 0
    while i < len(b):
        key, i = _varint(b, i)
        num, wt = key >> 3, key & 7
        if wt == 0:
            v, i = _varint(b, i)
        elif wt == 1:
            v, i = int.from_bytes(b[i:i + 8], "little"), i + 8
        elif wt == 2:
            n, i = _varint(b, i)
            v, i = b[i:i + n], i + n
        elif wt == 5:
            v, i = int.from_bytes(b[i:i + 4], "little"), i + 4
        else:
            raise ValueError(f"ONNX: unsupported protobuf wire type {wt}")
        out.append((num, wt, v))
    return out


def _signed(v: int) -> int:
    return v - (1 << 64) if v >= 1 << 63 else v


def _ints(fs, num) -> list[int]:
    """A repeated int64 field, packed or not."""
    out = []
    for n, wt, v in fs:
        if n != num:
            continue
        if wt == 2:
            i = 0
            while i < len(v):
                x, i = _varint(v, i)
                out.append(_signed(x))
        else:
            out.append(_signed(v))
    return out


def _str(fs, num) -> str:
    for n, _, v in fs:
        if n == num:
            return v.decode()
    return ""


def _strs(fs, num) -> list[str]:
    return [v.decode() for n, _, v in fs if n == num]


def _f32(bits: int) -> Fraction:
    x = struct.unpack("<f", bits.to_bytes(4, "little"))[0]
    if not math.isfinite(x):
        raise ValueError("ONNX: a weight is infinite or NaN")
    return Fraction(x)


# ---------------------------------------------------------------------------------------------
# tensors and attributes
# ---------------------------------------------------------------------------------------------

_FLOAT, _INT64, _FLOAT16, _DOUBLE, _BFLOAT16 = 1, 7, 10, 11, 16


def _as_f32(x: float) -> Fraction:
    return Fraction(struct.unpack("<f", struct.pack("<f", x))[0])


#: The defaults of the ONNX operators (float32 attributes): LeakyRelu's ``alpha`` 0.01 and
#: BatchNormalization's ``epsilon`` 1e-5, as float32 values.
_F32_DEFAULT_ALPHA = _as_f32(0.01)
_F32_DEFAULT_EPSILON = _as_f32(1e-5)


def _tensor(b: bytes) -> tuple[str, list[int], list]:
    """A TensorProto: its name, dims and flat values (``Fraction`` or ``int``)."""
    fs = _fields(b)
    name = _str(fs, 8)
    dims = _ints(fs, 1)
    dtype = next((v for n, _, v in fs if n == 2), _FLOAT)
    if any(n == 14 and v == 1 for n, _, v in fs):
        raise ValueError(f"ONNX: tensor {name!r} is stored in an external file")
    raw = b"".join(v for n, _, v in fs if n == 9)
    count = math.prod(dims) if dims else 1
    if dtype == _FLOAT:
        if raw:
            vals = [_f32(int.from_bytes(raw[k:k + 4], "little")) for k in range(0, len(raw), 4)]
        else:
            vals = []
            for n, wt, v in fs:
                if n == 4:
                    if wt == 2:
                        vals += [_f32(int.from_bytes(v[k:k + 4], "little"))
                                 for k in range(0, len(v), 4)]
                    else:
                        vals.append(_f32(v))
    elif dtype == _DOUBLE:
        if raw:
            data = raw
        else:
            data = b"".join(v if wt == 2 else v.to_bytes(8, "little")
                            for n, wt, v in fs if n == 10)
        vals = [Fraction(struct.unpack("<d", data[k:k + 8])[0]) for k in range(0, len(data), 8)]
    elif dtype in (_FLOAT16, _BFLOAT16):
        if raw:
            words = [int.from_bytes(raw[k:k + 2], "little") for k in range(0, len(raw), 2)]
        else:
            words = _ints(fs, 5)
        if dtype == _FLOAT16:
            vals = [Fraction(struct.unpack("<e", (w & 0xFFFF).to_bytes(2, "little"))[0])
                    for w in words]
        else:
            vals = [_f32((w & 0xFFFF) << 16) for w in words]
    elif dtype == _INT64:
        if raw:
            vals = [_signed(int.from_bytes(raw[k:k + 8], "little"))
                    for k in range(0, len(raw), 8)]
        else:
            vals = _ints(fs, 7)
    else:
        raise ValueError(f"ONNX: tensor {name!r} has an unsupported data type {dtype}")
    if len(vals) != count:
        raise ValueError(f"ONNX: tensor {name!r} has {len(vals)} values for dims {dims}")
    return name, dims, vals


def _attrs(fs) -> dict:
    out = {}
    for n, _, v in fs:
        if n != 5:
            continue
        a = _fields(v)
        name = _str(a, 1)
        kind = next((x for m, _, x in a if m == 20), 0)
        if kind == 1:
            out[name] = _f32(next(x for m, _, x in a if m == 2))
        elif kind == 2:
            out[name] = _signed(next(x for m, _, x in a if m == 3))
        elif kind == 3:
            out[name] = next(x for m, _, x in a if m == 4).decode()
        elif kind == 7:
            out[name] = _ints(a, 8)
        elif kind == 4:
            out[name] = _tensor(next(x for m, _, x in a if m == 5))
        else:
            out[name] = None
    return out


def _input_shape(b: bytes) -> list[int]:
    """The dims of a ValueInfoProto (a symbolic dim read as 1: the batch)."""
    t = next((v for n, _, v in _fields(b) if n == 2), b"")
    tt = next((v for n, _, v in _fields(t) if n == 1), b"")
    shape = next((v for n, _, v in _fields(tt) if n == 2), b"")
    dims = []
    for n, _, d in _fields(shape):
        if n == 1:
            fs = _fields(d)
            dims.append(next((_signed(v) for m, _, v in fs if m == 1), 1))
    return dims


# ---------------------------------------------------------------------------------------------
# the graph
# ---------------------------------------------------------------------------------------------

def _transpose(W):
    return [list(r) for r in zip(*W)]


def _shape_size(s) -> int:
    return math.prod(s)


def onnx_nodes(model) -> tuple[list[dict], list[int]]:
    """The nodes of ``net-graph-bounds`` for an ONNX model (a path or its bytes), and the shape
    of its input without the batch (``[C, H, W]`` or ``[n]``). Raises ``ValueError`` on what it
    does not take, with the operation's name."""
    data = model if isinstance(model, (bytes, bytearray)) else Path(model).read_bytes()
    graph = next((v for n, _, v in _fields(bytes(data)) if n == 7), None)
    if graph is None:
        raise ValueError("ONNX: no graph")
    gf = _fields(graph)
    consts: dict[str, tuple[list[int], list]] = {}
    for n, _, v in gf:
        if n == 5:
            name, dims, vals = _tensor(v)
            consts[name] = (dims, vals)
    inputs = [v for n, _, v in gf if n == 11 and _str(_fields(v), 1) not in consts]
    if len(inputs) != 1:
        raise ValueError(f"ONNX: one input expected, got {len(inputs)}")
    in_name = _str(_fields(inputs[0]), 1)
    in_shape = _input_shape(inputs[0])[1:] or [1]
    where = {in_name: 0}            # tensor name -> node index
    shape = {in_name: in_shape}     # tensor name -> shape without the batch
    nodes: list[dict] = []

    def emit(node: dict, out: str, out_shape: list[int]):
        nodes.append(node)
        where[out] = len(nodes)
        shape[out] = out_shape

    def src(name: str, op: str) -> int:
        if name not in where:
            raise ValueError(f"ONNX {op}: input {name!r} is not computed before it")
        return where[name]

    def const(name: str, op: str):
        if name not in consts:
            raise ValueError(f"ONNX {op}: {name!r} must be a constant (an initializer)")
        return consts[name]

    for n, _, v in gf:
        if n != 1:
            continue
        nf = _fields(v)
        op = _str(nf, 4)
        ins, outs = _strs(nf, 1), _strs(nf, 2)
        at = _attrs(nf)
        out = outs[0]
        if op == "Constant":
            name, dims, vals = at["value"]
            consts[out] = (dims, vals)
            continue
        x = ins[0]
        if op in ("Identity", "Dropout", "Flatten", "Reshape"):
            if op == "Reshape" and len(shape[x]) > 1:
                target = const(ins[1], op)[1]
                if not (len(target) == 2 or len(target) == 1):
                    raise ValueError("ONNX Reshape: only to a vector")
            where[out] = src(x, op)
            shape[out] = shape[x] if op in ("Identity", "Dropout") else [_shape_size(shape[x])]
            continue
        if op in ("Relu", "Sigmoid", "Tanh"):
            emit({"op": {"Relu": "relu", "Sigmoid": "sigmoid", "Tanh": "tanh"}[op],
                  "input": src(x, op)}, out, shape[x])
        elif op == "LeakyRelu":
            emit({"op": "leakyRelu", "input": src(x, op),
                  "slope": at.get("alpha", _F32_DEFAULT_ALPHA)}, out, shape[x])
        elif op == "Softmax":
            if len(shape[x]) != 1:
                raise ValueError("ONNX Softmax: only over a vector")
            emit({"op": "softmax", "input": src(x, op)}, out, shape[x])
        elif op in ("Gemm", "MatMul"):
            dims, B = const(ins[1], op)
            k, m = dims
            Bm = [B[r * m:(r + 1) * m] for r in range(k)]
            if op == "Gemm" and at.get("transA", 0):
                raise ValueError("ONNX Gemm: transA is not taken")
            W = Bm if op == "Gemm" and at.get("transB", 0) else _transpose(Bm)
            alpha = Fraction(at.get("alpha", 1)) if op == "Gemm" else Fraction(1)
            beta = Fraction(at.get("beta", 1)) if op == "Gemm" else Fraction(1)
            W = [[alpha * w for w in row] for row in W]
            bias = [Fraction(0)] * len(W)
            if op == "Gemm" and len(ins) > 2 and ins[2]:
                c = const(ins[2], op)[1]
                bias = [beta * (c[i] if len(c) > 1 else c[0]) for i in range(len(W))]
            if len(W[0]) != _shape_size(shape[x]):
                raise ValueError(f"ONNX {op}: {len(W[0])} inputs for a tensor of shape "
                                 f"{shape[x]}")
            emit({"op": "dense", "input": src(x, op), "weights": W, "bias": bias}, out,
                 [len(W)])
        elif op == "Conv":
            C, H, Wd = shape[x]
            dims, K = const(ins[1], op)
            O, Ci, kh, kw = dims
            if at.get("group", 1) != 1 or any(d != 1 for d in at.get("dilations", [1, 1])):
                raise ValueError("ONNX Conv: groups and dilations are not taken")
            if Ci != C:
                raise ValueError(f"ONNX Conv: {Ci} input channels for {C}")
            if at.get("auto_pad", "NOTSET") not in ("NOTSET", ""):
                raise ValueError("ONNX Conv: auto_pad is not taken; give pads")
            p = at.get("pads", [0, 0, 0, 0])
            if p[0] != p[2] or p[1] != p[3]:
                raise ValueError("ONNX Conv: only symmetric padding")
            sh, sw = at.get("strides", [1, 1])
            kernel = [[[K[((o * Ci + c) * kh + i) * kw:((o * Ci + c) * kh + i + 1) * kw]
                        for i in range(kh)] for c in range(Ci)] for o in range(O)]
            bias = const(ins[2], op)[1] if len(ins) > 2 and ins[2] else [Fraction(0)] * O
            oh, ow = (H + 2 * p[0] - kh) // sh + 1, (Wd + 2 * p[1] - kw) // sw + 1
            emit({"op": "conv2d", "input": src(x, op), "channels": C, "height": H,
                  "width": Wd, "kernel": kernel, "bias": bias, "stride": [sh, sw],
                  "padding": [p[0], p[1]]}, out, [O, oh, ow])
        elif op == "BatchNormalization":
            C = shape[x][0]
            g, b, mu, var = (const(i, op)[1] for i in ins[1:5])
            eps = float(at.get("epsilon", _F32_DEFAULT_EPSILON))
            f = [Fraction(float(gi) / math.sqrt(float(vi) + eps)) for gi, vi in zip(g, var)]
            emit({"op": "scale", "input": src(x, op), "channels": C, "scale": f,
                  "shift": [bi - fi * mi for bi, fi, mi in zip(b, f, mu)]}, out, shape[x])
        elif op in ("Add", "Sub", "Mul"):
            a, b = ins
            if a in where and b in where and op == "Add":
                if shape[a] != shape[b]:
                    raise ValueError(f"ONNX Add: shapes {shape[a]} and {shape[b]}")
                emit({"op": "add", "inputs": [src(a, op), src(b, op)]}, out, shape[a])
                continue
            if a not in where:
                if op == "Sub":
                    raise ValueError("ONNX Sub: a constant minus a tensor is not taken")
                a, b = b, a
            dims, c = const(b, op)
            size = _shape_size(shape[a])
            chans = shape[a][0] if len(shape[a]) == 3 and len(c) == shape[a][0] else None
            if len(c) == 1:
                vals, C = c, 1
            elif chans is not None:
                vals, C = c, chans
            elif len(c) == size:
                vals, C = c, size
            else:
                raise ValueError(f"ONNX {op}: a constant of {len(c)} values for {shape[a]}")
            one, zero = [Fraction(1)] * len(vals), [Fraction(0)] * len(vals)
            sc, sf = (vals, zero) if op == "Mul" else (one, vals if op == "Add"
                                                       else [-v for v in vals])
            emit({"op": "scale", "input": src(a, op), "channels": C, "scale": sc,
                  "shift": sf}, out, shape[a])
        elif op == "MaxPool":
            C, H, Wd = shape[x]
            kh, kw = at["kernel_shape"]
            sh, sw = at.get("strides", [1, 1])
            if any(at.get("pads", [0, 0, 0, 0])) or at.get("ceil_mode", 0):
                raise ValueError("ONNX MaxPool: padding and ceil_mode are not taken")
            emit({"op": "maxpool2d", "input": src(x, op), "channels": C, "height": H,
                  "width": Wd, "size": [kh, kw], "stride": [sh, sw]},
                 out, [C, (H - kh) // sh + 1, (Wd - kw) // sw + 1])
        else:
            raise ValueError(f"ONNX: operation {op} is not taken")
    outs = [_str(_fields(v), 1) for n, _, v in gf if n == 12]
    if len(outs) != 1 or outs[0] not in where:
        raise ValueError("ONNX: one computed output expected")
    if where[outs[0]] != len(nodes):
        raise ValueError("ONNX: the output must be the last operation")
    return nodes, in_shape
