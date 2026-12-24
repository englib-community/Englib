"""Arrays in binary files beside a certificate (``Englib.Cert.Arrays``).

Wherever a certificate gives an array of numbers, it may give instead
``{"file": "weights.npy", "sha256": "..."}``: a NumPy ``.npy`` file beside the certificate (or
raw little-endian data, with ``"dtype"`` and ``"shape"``), bound by its SHA-256. The checker
reads every value exactly (a binary floating-point number is a fraction ``n/2^k``) and checks the
certificate as if it held the array. NumPy is not needed: ``array_file`` writes ``.npy`` files
itself, and ``resolve`` reads them the way the checker does.
"""

from __future__ import annotations

import hashlib
import json
import struct
from fractions import Fraction
from pathlib import Path

__all__ = ["DTYPES", "array_file", "read_array", "resolve"]

# name: (NumPy descr, struct format, size in bytes)
DTYPES = {
    "float16": ("<f2", "<e", 2), "float32": ("<f4", "<f", 4), "float64": ("<f8", "<d", 8),
    "int8": ("|i1", "<b", 1), "int16": ("<i2", "<h", 2), "int32": ("<i4", "<i", 4),
    "int64": ("<i8", "<q", 8), "uint8": ("|u1", "<B", 1), "uint16": ("<u2", "<H", 2),
    "uint32": ("<u4", "<I", 4), "uint64": ("<u8", "<Q", 8),
}
_DESCR = {v[0].lstrip("<|>"): k for k, v in DTYPES.items()}


def _shape(values) -> list[int]:
    shape = []
    v = values
    while isinstance(v, (list, tuple)):
        shape.append(len(v))
        v = v[0] if v else None
    return shape


def _flat(values):
    if isinstance(values, (list, tuple)):
        for v in values:
            yield from _flat(v)
    else:
        yield values


def array_file(directory, name: str, values, dtype: str = "float64") -> dict:
    """Write ``values`` (a number or nested lists of numbers, rectangular) as the NumPy file
    ``directory/name`` of type ``dtype`` and return the reference to put in a certificate.
    Floats are stored as the given Python floats (no rounding when ``dtype`` is ``float64``);
    a value that the type cannot hold exactly raises ``ValueError``."""
    descr, fmt, _ = DTYPES[dtype]
    shape = _shape(values)
    data = bytearray()
    for v in _flat(values):
        if dtype.startswith("float"):
            b = struct.pack(fmt, float(v))
            if dtype != "float64" and Fraction(struct.unpack(fmt, b)[0]) != Fraction(v):
                raise ValueError(f"{v} is not exactly a {dtype}")
        else:
            if Fraction(v).denominator != 1:
                raise ValueError(f"{v} is not an integer")
            b = struct.pack(fmt, int(v))
        data += b
    dims = ", ".join(str(n) for n in shape) + ("," if len(shape) == 1 else "")
    header = f"{{'descr': '{descr}', 'fortran_order': False, 'shape': ({dims}), }}"
    pad = 64 - (10 + len(header) + 1) % 64
    header = header + " " * (pad % 64) + "\n"
    blob = b"\x93NUMPY\x01\x00" + struct.pack("<H", len(header)) + header.encode() + bytes(data)
    path = Path(directory) / name
    path.write_bytes(blob)
    return {"file": name, "sha256": hashlib.sha256(blob).hexdigest()}


def _value(dtype: str, raw: bytes):
    _, fmt, _ = DTYPES[dtype]
    x = struct.unpack(fmt, raw)[0]
    if dtype.startswith("float"):
        if x != x or x in (float("inf"), float("-inf")):
            raise ValueError("an infinity or a NaN")
        q = Fraction(x)
        return q.numerator if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
    return x


def read_array(directory, ref: dict):
    """The array a reference stands for, each value exact (an integer, or ``"n/d"``), after
    checking the file's SHA-256, as the checker reads it."""
    name = ref["file"]
    blob = (Path(directory) / name).read_bytes()
    if hashlib.sha256(blob).hexdigest() != ref["sha256"].lower():
        raise ValueError(f"{name}: SHA-256 differs")
    if name.endswith(".npy"):
        hlen, start = ((struct.unpack("<H", blob[8:10])[0], 10) if blob[6] == 1
                       else (struct.unpack("<I", blob[8:12])[0], 12))
        header = blob[start:start + hlen].decode()
        descr = header.split("'descr':")[1].split("'")[1]
        if descr[0] == ">":
            raise ValueError("big-endian .npy files are read by the checker, not here")
        dtype = _DESCR[descr.lstrip("<|")]
        fortran = "True" in header.split("'fortran_order':")[1].split(",")[0]
        dims = header.split("'shape':")[1].split("(")[1].split(")")[0]
        shape = [int(d) for d in dims.split(",") if d.strip()]
        data = blob[start + hlen:]
    else:
        dtype, shape, data, fortran = ref["dtype"], list(ref["shape"]), blob, False
    size = DTYPES[dtype][2]
    n = 1
    for d in shape:
        n *= d
    if len(data) != n * size:
        raise ValueError(f"{name}: {len(data)} bytes of data, the shape needs {n * size}")
    strides = []
    for a in range(len(shape)):
        s = 1
        for d in (shape[:a] if fortran else shape[a + 1:]):
            s *= d
        strides.append(s)

    def go(axis, base):
        if axis == len(shape):
            return _value(dtype, data[base * size:(base + 1) * size])
        return [go(axis + 1, base + i * strides[axis]) for i in range(shape[axis])]

    return go(0, 0)


def resolve(cert, directory):
    """``cert`` (a dict) with every file reference replaced by its array."""
    if isinstance(cert, dict):
        if "file" in cert and "sha256" in cert:
            return read_array(directory, cert)
        return {k: resolve(v, directory) for k, v in cert.items()}
    if isinstance(cert, list):
        return [resolve(v, directory) for v in cert]
    return cert


if __name__ == "__main__":  # pragma: no cover
    import sys

    p = Path(sys.argv[1])
    print(json.dumps(resolve(json.loads(p.read_text()), p.parent))[:2000])
