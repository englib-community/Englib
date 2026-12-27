"""A network that Englib can both run and prove things about.

``network`` reads a model once and keeps its numbers. A call runs these numbers in the network's
number format, one rounding for each operation, as the proofs describe it. So the program that runs
is the one that is proved. The model that was given is watched: when it changes, for example because
it is trained again, the next call raises ``StaleProof``.
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import re
import threading
from fractions import Fraction
from pathlib import Path

from englib_cert.neural_net import FORMATS, _expand, _rows

from ._numbers import array_rounder, exact, rounder, text
from ._results import StaleProof

#: From this many products on, numpy runs the network, if it is installed.
NUMPY_FROM = 400

#: Accuracy assumed of the elementary functions, in unit roundoffs of the format. They are computed
#: in binary64 by the functions of `math` and then rounded: for a narrower format, 1 for the
#: rounding and far less than 1 for the function; for binary64 itself, errors of a few units in the
#: last place.
SMOOTH_ACCURACY, SMOOTH_ACCURACY_BINARY64 = 2, 8
#: The functions of a ``library`` in the certificates, by the operations that use them.
SMOOTH = {"sigmoid": "sigmoid", "tanh": "tanh", "softmax": "exp", "exp": "exp", "sin": "sin",
          "cos": "cos"}

#: The calls of networks inside a guarded function: a stack of lists, one stack for each thread.
calls = threading.local()


class Output:
    """The outputs of a network: ``y.name``, ``y["name"]``, ``y[0]``, or iterate. They cannot be
    changed. ``largest`` is the name (or the number) of the greatest one, the answer of a
    classifier. With a single output, ``float(y)`` is its value."""

    __slots__ = ("_values", "_names")

    def __init__(self, values: tuple, names: tuple | None) -> None:
        object.__setattr__(self, "_values", values)
        object.__setattr__(self, "_names", names)

    def __setattr__(self, *_):
        raise AttributeError("the output of a network cannot be changed")
    __delattr__ = __setattr__

    def __getattr__(self, name):
        if name.startswith("_") or not self._names or name not in self._names:
            raise AttributeError(f"there is no output {name!r}"
                                 + (f": the outputs are {', '.join(self._names)}" if self._names
                                    else ": use y[0], or name the outputs in englib.network"))
        return self._values[self._names.index(name)]

    def __getitem__(self, k):
        if isinstance(k, str):
            if not self._names or k not in self._names:
                raise KeyError(k)
            k = self._names.index(k)
        return self._values[k]

    def __len__(self) -> int:
        return len(self._values)

    def __iter__(self):
        return iter(self._values)

    def __float__(self) -> float:
        if len(self._values) != 1:
            raise TypeError(f"there are {len(self._values)} outputs: choose one")
        return self._values[0]

    @property
    def largest(self):
        k = max(range(len(self._values)), key=self._values.__getitem__)
        return self._names[k] if self._names else k

    def __array__(self, dtype=None, copy=None):
        import numpy as np
        return np.array(self._values, dtype=dtype)

    def __repr__(self) -> str:
        names = self._names or [str(k) for k in range(len(self._values))]
        return "Output(" + ", ".join(f"{n}={v:.6g}" for n, v in zip(names, self._values)) + ")"


class Traced:
    """What a network gives while Englib reads the function around it."""

    def __init__(self, net: "Network", inputs: list) -> None:
        self.__dict__.update(net=net, inputs=inputs)

    def _changed(self, *_, **__):
        raise ValueError("the function works on the network's output after the network. Only the "
                         "network itself is proved, so the function must return its output as it "
                         "is: `return monitor(flow, vibration)`. Work on the output outside of the "
                         "decorated function")
    __getattr__ = __getitem__ = __iter__ = __len__ = __bool__ = __float__ = __setattr__ = _changed
    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __truediv__ = __neg__ = _changed
    __lt__ = __le__ = __gt__ = __ge__ = __array__ = _changed


def digest(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def canonical(v):
    """A JSON value with each number, and each text that is one, as the text of a fraction in lowest
    terms, for ``canonical_text``."""
    if isinstance(v, dict):
        return {k: canonical(x) for k, x in v.items()}
    if isinstance(v, (list, tuple)):
        return [canonical(x) for x in v]
    if isinstance(v, bool) or v is None:
        return v
    if isinstance(v, str):
        number = re.fullmatch(r"[-+]?[0-9.]+([eE][-+]?[0-9]+|/[0-9]+)?", v)
        return text(Fraction(v)) if number else v
    return text(v if isinstance(v, Fraction) else Fraction(v))


def canonical_text(v) -> str:
    """The canonical JSON text: sorted keys, no spaces, UTF-8, numbers as in ``canonical``."""
    return json.dumps(canonical(v), sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _pairs(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("a field appears twice")
    return d


def _no_constant(name):
    raise ValueError(f"{name} is not a number")


def exact_json(data: bytes):
    """JSON with exact numbers. Refuses NaN, infinities and repeated fields."""
    return json.loads(data.decode("utf-8"), parse_float=Fraction, parse_constant=_no_constant,
                      object_pairs_hook=_pairs)


def as_written(v):
    """A piece of a certificate as a reader of its JSON finds it: there a float stands for the
    decimal that is written, not for the double."""
    return exact_json(json.dumps(v).encode())


def network_text(nodes, more: dict) -> str:
    """The canonical text of a network: its operations, or an object with them and ``more``."""
    return canonical_text({"nodes": nodes, **more} if more else nodes)


def as_nodes(layers) -> list[dict]:
    """The nodes of plain layers with a ReLU between each two."""
    nodes = []
    for i, (W, b) in enumerate(layers):
        nodes += [{"op": "relu"}] * (i > 0) + [{"op": "dense", "weights": W, "bias": b}]
    return nodes


class Network:
    """A network with its number format and the names of its inputs and outputs. Made by
    ``englib.network``. Call it with one number for each input, by position or by name, or with one
    vector; it gives an ``Output``."""

    def __init__(self, nodes, n, inputs, outputs, fmt, library, source, integers=None, file=None):
        put = self.__dict__.__setitem__
        put("format", fmt)
        put("nodes", nodes)
        put("n_inputs", n)
        put("_round", rounder(fmt))
        put("integers", integers)
        put("_kept_integers", _copy(integers))
        put("file", file)
        put("_ops", _checked_ops(nodes, n))
        size = _sizes(self._ops, n)[-1]
        put("n_outputs", size)
        put("inputs", inputs if isinstance(inputs, str) else _names(inputs, n, "inputs"))
        put("outputs", _names(outputs, size, "outputs"))
        put("_source", source)
        put("_kept", None if source is None else _copy(source()))
        put("_plain", source is not None and _plain(source()))
        put("_run", None)
        put("_prints", {})
        smooth = {SMOOTH[op[0]] for op in self._ops if op[0] in SMOOTH}
        c = SMOOTH_ACCURACY_BINARY64 if fmt == "binary64" else SMOOTH_ACCURACY
        put("library", {**{k: c for k in smooth}, **(library or {})} if smooth else None)
        put("layers", _plain_layers(nodes))

    def __setattr__(self, name, _):
        raise AttributeError("a network cannot be changed: make a new one with englib.network")
    __delattr__ = __setattr__

    def __repr__(self) -> str:
        return (f"<englib.network: {self.n_inputs} inputs, {self.n_outputs} outputs, "
                f"{len(self.nodes)} operations, {self.arithmetic}>")

    @property
    def arithmetic(self) -> str:
        """The arithmetic in which it runs: a number format, or ``"integers"``."""
        return "integers" if self.integers is not None else self.format

    def fingerprint(self, library: bool = False) -> str:
        """The SHA-256 of the canonical text of its operations and weights; with ``library``, also
        of the accuracy that is assumed of the smooth functions, if there are any."""
        library = library and self.library is not None
        if library not in self._prints:
            more = {}
            if self.integers is not None:
                more["integers"] = as_written(integer_fields(self))
            if library:
                more["library"] = {
                    k: v if isinstance(v, bool) else text(Fraction(v))
                    for k, v in self.library.items() if v is not None}
            self._prints[library] = digest(network_text(self.nodes, more))
        return self._prints[library]

    # -- running it ----------------------------------------------------------------------------

    def read_inputs(self, args, kwargs) -> list:
        """The arguments of a call, in the order of the inputs."""
        if isinstance(self.inputs, tuple) and kwargs:
            values = dict(zip(self.inputs, args))
            if len(args) > self.n_inputs or set(kwargs) & set(values) or \
                    set(kwargs) | set(values) != set(self.inputs):
                raise TypeError(f"the network takes the inputs {', '.join(self.inputs)}, each once")
            values.update(kwargs)
            return [values[n] for n in self.inputs]
        if kwargs:
            if args or list(kwargs) != [self.inputs]:
                raise TypeError("the network takes one vector")
            args = tuple(kwargs.values())
        if len(args) == 1 and (self.n_inputs > 1 or hasattr(args[0], "__len__")):
            x = args[0]
            shape = getattr(x, "shape", None)
            if shape is not None:
                if math.prod(shape) != self.n_inputs or (len(shape) > 1 and shape[0] == 0):
                    raise TypeError(f"the network takes {self.n_inputs} numbers, not an array of "
                                    f"shape {tuple(shape)} (one item at a time, without a batch)")
                x = x.reshape(-1)
            args = tuple(x.tolist() if hasattr(x, "tolist") else x)
        if len(args) != self.n_inputs:
            raise TypeError(f"the network takes {self.n_inputs} numbers, not {len(args)}")
        return list(args)

    def rounded(self, x) -> float:
        """A number as the network reads it: rounded to its format. Raises ``ValueError`` for NaN,
        infinities and what does not fit, ``TypeError`` for what is not a number."""
        if type(x) is not float:
            x = float(exact(x))
        y = self._round(x)
        if not math.isfinite(y):
            raise ValueError(f"{x!r} is not a finite number of {self.format}")
        return y

    def __call__(self, *args, **kwargs):
        if getattr(calls, "tracing", False):
            return self._trace(args, kwargs)
        self.unchanged()
        rounded = self.rounded
        try:
            x = [rounded(a) for a in self.read_inputs(args, kwargs)]
        except OverflowError as e:
            raise ValueError(f"an input does not fit: {e}") from e
        y = Output(self.run(x), self.outputs)
        for made in getattr(calls, "stack", ()):
            made.append((self, x, y))
        return y

    def _trace(self, args, kwargs):
        """What the function around the network gives it, while Englib reads that function."""
        if len(args) == 1 and isinstance(args[0], (list, tuple)):
            args = tuple(args[0])
        elif len(args) == 1 and getattr(args[0], "shape", ()) != ():
            args = tuple(args[0].reshape(-1).tolist())
        if len(args) + len(kwargs) == 1:
            return Traced(self, [*args, *kwargs.values()])
        return Traced(self, self.read_inputs(args, kwargs))

    def run(self, x: list) -> tuple:
        """The outputs, as floats, for inputs that are numbers of the format."""
        if self.integers is not None:
            from englib_cert import dequantized_eval
            q = self.integers
            return tuple(float(v) for v in dequantized_eval(
                q["layers"], q["output_scales"][-1], [Fraction(v) for v in x], q["input_scale"],
                q["input_min"], q["input_max"], q["rounding"], q.get("input_zero")))
        if self._run is None:
            self.__dict__["_run"] = _program(self._ops, self.n_inputs, self.format)
        return self._run(x)

    def unchanged(self) -> None:
        """Raise ``StaleProof`` if the model from which this network was read has changed."""
        if self.integers != self._kept_integers:
            raise StaleProof("the integers of the network have changed since englib.network read "
                             "it: read it again with englib.network, and prove again")
        if self._source is None or (self._plain and self._source() == self._kept):
            return
        if not _same(self._source(), self._kept):
            raise StaleProof("the model has changed since englib.network read it (it was trained, "
                             "or its weights were edited): read it again with englib.network, and "
                             "prove again")


# ---------------------------------------------------------------------------------------------
# Reading a model
# ---------------------------------------------------------------------------------------------

def network(model, inputs=None, outputs=None, *, format=None, integers=None,
            library=None) -> Network:
    """A network that Englib can run and prove things about.

    ``model``: a list of layers ``(weights, bias)`` with a ReLU between each two; a list of
    operations (the nodes of the ``net-graph`` checks); the path of an ONNX file; or a PyTorch
    ``Sequential`` in evaluation mode.

    ``inputs`` and ``outputs`` are lists of names. ``inputs`` may also be one name, for a network
    that reads a vector such as an image; without it the name is ``x``.

    ``format``: the number format in which the network runs: ``"binary64"`` (the numbers of Python),
    ``"binary32"``, ``"binary16"`` or ``"bfloat16"``. By default, that of the model's own weights,
    and ``"binary32"`` for an ONNX file.
    The weights are rounded to it. ``integers``: the integer version of the network, as for
    ``relu_deployed_certificate``; this version then runs, and ``model`` is the original.

    The network is run by Englib, not by the library it comes from: each product and each sum is
    rounded once, as in the proofs. ``library``: the accuracy of the smooth functions (tanh,
    softmax, …) that proofs assume, as for ``net_graph_deployed_certificate``."""
    source, file, own = None, None, "binary64"
    if isinstance(model, Network):
        nodes, n, file, own = model.nodes, model.n_inputs, model.file, model.format
        source = model._source
        if model.integers is not None and integers is None:
            if format is not None:
                raise ValueError("this network runs in integers: give the original with format")
            integers = model.integers
        if library is None and format in (None, model.format):
            library = model.library
        inputs = model.inputs if inputs is None else inputs
        outputs = model.outputs if outputs is None else outputs
    elif isinstance(model, (str, bytes, Path)):
        from englib_cert import onnx_nodes
        data = model if isinstance(model, bytes) else Path(model).read_bytes()
        nodes, shape = onnx_nodes(data)
        n, own = math.prod(shape), "binary32"
        file = (None if isinstance(model, bytes) else Path(model).name,
                hashlib.sha256(data).hexdigest())
    elif hasattr(model, "state_dict") and hasattr(model, "modules"):
        from ._torch import nodes_of
        nodes, n, own, source = nodes_of(model)
    else:
        if isinstance(model, (list, tuple)):
            def source(given=model, more=integers):
                return [given, more] if more is not None else given
        model = list(model)
        if not model:
            raise ValueError("the network has no layer")
        if all(isinstance(o, dict) for o in model):
            nodes = [dict(o) for o in model]
            n = _first_size(nodes, inputs)
        else:
            layers = [_layer(i, o) for i, o in enumerate(model)]
            nodes, n = as_nodes(layers), len(layers[0][0][0])
        own = _own_format(model)
    fmt = format or own
    if fmt not in FORMATS:
        raise ValueError(f"format {fmt!r}: use one of {', '.join(FORMATS)}")
    if integers is not None:
        if format is not None:
            raise ValueError("give format or integers, not both")
        integers, fmt = _copy(dict(integers)), "binary64"      # the inputs are read as they are
    nodes = _rounded_nodes(nodes, rounder(fmt))
    return Network(nodes, n, inputs or "x", outputs, fmt, library, source, integers, file)


def _layer(i, layer):
    try:
        W, b = layer
        W, b = _list(W), _list(b)
        ok = W and b and all(len(row) == len(W[0]) > 0 for row in W) and len(W) == len(b)
    except (TypeError, ValueError, IndexError):
        ok = False
    if not ok:
        raise ValueError(f"layer {i}: a pair (weights, bias) is expected, with one row of weights "
                         "and one bias for each neuron")
    return W, b


def _list(a):
    return a.tolist() if hasattr(a, "tolist") else list(a)


def _own_format(model) -> str:
    """The format of the arrays in ``model``; that of Python for plain numbers."""
    found = set()

    def look(v):
        if hasattr(v, "dtype"):
            found.add({"float16": "binary16", "float32": "binary32"}.get(str(v.dtype), "binary64"))
        elif isinstance(v, dict):
            for x in v.values():
                look(x)
        elif isinstance(v, (list, tuple)):
            for x in v[:2] if v and not isinstance(v[0], (dict, list, tuple)) else v:
                look(x)
    look(model)
    return found.pop() if len(found) == 1 else "binary64"


def _first_size(nodes, inputs) -> int:
    o = nodes[0]
    try:
        if o["op"] == "dense":
            return len(_list(o["weights"])[0])
        if o["op"] in ("conv2d", "maxpool2d"):
            return o["channels"] * o["height"] * o["width"]
    except (KeyError, IndexError, TypeError) as e:
        raise ValueError(f"the first operation is not one that Englib reads: "
                         f"{type(e).__name__} {e}") \
            from e
    if isinstance(inputs, (list, tuple)):
        return len(inputs)
    raise ValueError("the first operation does not say how many inputs there are: name the inputs, "
                     "inputs=[...]")


#: The fields of an operation that hold weights (the others are sizes and indices).
_WEIGHTS = ("weights", "bias", "kernel", "scale", "shift", "slope", "rows")


def _rounded_nodes(nodes, rnd):
    """The operations with their weights as floats of the format, in tuples that cannot change."""
    def number(v):
        y = rnd(v if type(v) is float else float(Fraction(v) if isinstance(v, str) else exact(v)))
        if not math.isfinite(y):
            raise ValueError(f"the weight {v!r} is not a finite number of the format")
        return y

    def weights(v):
        v = v.tolist() if hasattr(v, "tolist") else v
        return tuple(weights(x) for x in v) if isinstance(v, (list, tuple)) else number(v)

    def plain(v):
        v = v.tolist() if hasattr(v, "tolist") else v
        return tuple(plain(x) for x in v) if isinstance(v, (list, tuple)) else v

    out = []
    for o in nodes:
        new = {}
        for k, v in o.items():
            if k == "rows" and o["op"] == "sparse":
                new[k] = tuple(tuple((int(j), number(w)) for j, w in _list(row))
                               for row in _list(v))
            else:
                new[k] = weights(v) if k in _WEIGHTS else plain(v)
        out.append(_Node(new))
    return tuple(out)


class _Node(dict):
    """An operation that cannot be changed."""

    def _no(self, *_, **__):
        raise TypeError("a network cannot be changed: make a new one with englib.network")
    __setitem__ = __delitem__ = update = pop = popitem = clear = setdefault = __ior__ = _no


def _checked_ops(nodes, n):
    try:
        for k, o in enumerate(nodes):
            src = o.get("input", k)
            if not 0 <= src <= k or any(not 0 <= i <= k for i in o.get("inputs", ())):
                raise ValueError(f"operation {k} reads one that does not come before it")
        ops = _expand(nodes, n)
        sizes = _sizes(ops, n)
        for k, (o, op) in enumerate(zip(nodes, ops)):
            m = sizes[op[1]]
            if o["op"] == "dense" and any(len(row) != m for row in o["weights"]):
                raise ValueError(f"operation {k}: each row needs {m} weights")
            if op[0] == "affine" and (len(op[2]) != len(op[3]) or any(
                    not 0 <= j < m for row in op[2] for j, _ in row)):
                raise ValueError(f"operation {k}: it does not fit the {m} numbers that it reads")
            if o["op"] in ("conv2d", "maxpool2d") and \
                    o["channels"] * o["height"] * o["width"] != m:
                raise ValueError(f"operation {k}: its sizes do not give {m} numbers")
        return ops
    except (KeyError, IndexError, TypeError) as e:
        raise ValueError(f"this is not a network that Englib reads: {type(e).__name__} {e}") from e


def _sizes(ops, n) -> list[int]:
    sizes = [n]
    for op in ops:
        sizes.append(len(op[2]) if op[0] in ("affine", "max") else sizes[op[1]])
    return sizes


def _names(names, size, what):
    if names is None:
        return None
    if isinstance(names, str):
        names = [names]
    names = tuple(names)
    bad = [n for n in names if not isinstance(n, str) or n.startswith("_") or "\n" in n
           or n in ("largest", "wins")]
    if len(names) != size or len(set(names)) != size or bad:
        raise ValueError(f"{what}: {size} different names are expected"
                         + (f"; {bad[0]!r} cannot be one" if bad else f", not {len(names)}"))
    return names


def _plain_layers(nodes):
    """The layers of a chain of dense operations with a ReLU between each two, else None."""
    ok = len(nodes) % 2 == 1 and all(
        o["op"] == ("relu" if k % 2 else "dense") and o.get("input", k) == k
        for k, o in enumerate(nodes))
    return [(o["weights"], o["bias"]) for o in nodes[::2]] if ok else None


def _copy(source):
    if source is None or isinstance(source, (int, float, str, bytes, Fraction)):
        return source
    if hasattr(source, "detach"):                   # a tensor
        return source.detach().clone()
    if isinstance(source, dict):
        return {k: _copy(v) for k, v in source.items()}
    if isinstance(source, (list, tuple)):
        if source and all(type(v) in (int, float, str, Fraction) for v in source):
            return tuple(source) if isinstance(source, tuple) else list(source)
        made = [_copy(v) for v in source]
        return tuple(made) if isinstance(source, tuple) else made
    return copy.deepcopy(source)


def _plain(source) -> bool:
    """Whether a model is made of lists and numbers only, which Python compares by itself."""
    if isinstance(source, dict):
        return all(map(_plain, source.values()))
    if isinstance(source, (list, tuple)):
        return all(map(_plain, source))
    return isinstance(source, (int, float, str, Fraction))


def _same(a, b) -> bool:
    if hasattr(a, "shape"):
        if tuple(a.shape) != tuple(b.shape) or a.dtype != b.dtype:
            return False
        if hasattr(a, "detach"):
            return bool((a.detach() == b).all())
        import numpy as np
        return np.array_equal(a, b)
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(_same(v, b[k]) for k, v in a.items())
    if isinstance(a, (list, tuple)):
        if len(a) != len(b):
            return False
        if a and type(a[0]) in (int, float, str, Fraction):
            return list(a) == list(b)
        return all(map(_same, a, b))
    return a == b


def integer_fields(net: Network) -> dict:
    """The fields of the integer version, as ``relu-deployed`` writes them."""
    from englib_cert import quantized_net_gap_certificate
    q = {k: v for k, v in net.integers.items() if v is not None}
    zero = [0] * net.n_inputs
    whole = quantized_net_gap_certificate(reference=net.layers, input_low=zero, input_high=zero,
                                          gap=[0] * net.n_outputs, **q)
    return {k: v for k, v in whole.items()
            if k not in ("kind", "reference", "inputLow", "inputHigh", "splits", "gap")}


# ---------------------------------------------------------------------------------------------
# Running a network in a format
# ---------------------------------------------------------------------------------------------

def _program(ops, n, fmt):
    """A function from a list of floats to a tuple of floats that runs ``ops`` in the format
    ``fmt``. Every product, sum and quotient is rounded once; sums are added in pairs."""
    size = sum(len(row) for op in ops if op[0] == "affine" for row in op[2])
    if size >= NUMPY_FROM:
        try:
            return _numpy_program(ops, fmt)
        except ImportError:
            pass
    # A small network becomes one Python function with a line for each number: ten times faster than
    # a loop over the weights.
    rnd = rounder(fmt)
    r = "{}" if fmt == "binary64" else "r({})"

    def total(terms):
        while len(terms) > 1:
            pairs = [r.format(f"{p} + {q}") if r != "{}" else f"({p} + {q})"
                     for p, q in zip(terms[::2], terms[1::2])]
            terms = pairs + terms[2 * len(pairs):]
        return terms[0]

    sizes = _sizes(ops, n)
    lines = ["def run(x):", "    " + "".join(f"v0_{j}, " for j in range(n)) + "= x"]
    for i, op in enumerate(ops, 1):
        kind, src = op[0], op[1]
        out = [f"v{i}_{j}" for j in range(sizes[i])]
        if kind == "affine":
            made = [total([r.format(f"{float(w)!r} * v{src}_{j}") for j, w in row]
                          + [repr(float(b))])
                    for row, b in zip(op[2], op[3])]
        elif kind == "relu":
            made = [f"0.0 if v{src}_{j} <= 0 else v{src}_{j}" for j in range(sizes[i])]
        elif kind == "max":
            made = ["max(" + ", ".join(f"v{src}_{j}" for j in g) + ",)" for g in op[2]]
        elif kind in ("add", "mul"):
            sign = "+" if kind == "add" else "*"
            made = [r.format(f"v{src}_{j} {sign} v{op[2]}_{j}") for j in range(sizes[i])]
        else:
            lines.append(f"    {', '.join(out)}, = f(ops[{i - 1}], ["
                         + ", ".join(f"v{src}_{j}" for j in range(sizes[src])) + "], r)")
            continue
        lines += [f"    {v} = {e}" for v, e in zip(out, made)]
    lines.append("    return (" + ", ".join(f"v{len(ops)}_{j}" for j in range(sizes[-1])) + ",)")
    names = {"r": rnd, "f": _function, "ops": ops, "max": _greatest}
    exec(compile("\n".join(lines), "<englib network>", "exec"), names)     # only our own numbers
    return names["run"]


def _greatest(*v) -> float:
    return math.nan if any(a != a for a in v) else max(v)


def _exp(x: float) -> float:
    return math.exp(x) if x < 709 else math.inf


def _function(op, v, rnd):
    """The operations that act on each number alone, and the softmax, on lists of floats."""
    kind = op[0]
    if kind == "relu":
        return [a if a > 0 or a != a else 0.0 for a in v]
    if kind == "leaky":
        s = float(op[2])
        return [a if a >= 0 or a != a else rnd(s * a) for a in v]
    if kind == "sigmoid":
        return [rnd(1 / (1 + _exp(-a)) if a >= 0 else _exp(a) / (1 + _exp(a))) for a in v]
    if kind == "tanh":
        return [rnd(math.tanh(a)) for a in v]
    if kind == "square":
        return [rnd(a * a) for a in v]
    if kind == "recip":
        return [rnd(1 / a) if a else math.inf for a in v]
    if kind == "exp":
        return [rnd(_exp(a)) for a in v]
    if kind in ("sin", "cos"):
        f = getattr(math, kind)
        return [rnd(f(a)) if math.isfinite(a) else math.nan for a in v]
    if kind != "softmax":
        raise ValueError(f"operation {kind!r}: Englib cannot run it")
    out = []
    for r in _rows(op, v):
        m = max(r)
        e = [rnd(_exp(rnd(a - m))) for a in r]
        s = e[0]
        for t in e[1:]:
            s = rnd(s + t)
        out += [rnd(t / s) for t in e]
    return out


def _numpy_program(ops, fmt):
    import numpy as np
    dtype, fix = array_rounder(fmt)
    rnd = rounder(fmt)
    rd = fix or (lambda a: a)
    steps = []
    for op in ops:
        if op[0] == "affine":
            width = max(map(len, op[2]), default=0)
            at = np.zeros((len(op[2]), width), dtype=np.intp)
            w = np.zeros((len(op[2]), width), dtype=dtype)
            for i, row in enumerate(op[2]):
                if row:
                    at[i, :len(row)] = [j for j, _ in row]
                    w[i, :len(row)] = [float(c) for _, c in row]
            steps.append(("affine", op[1], at, w, np.array([float(b) for b in op[3]], dtype=dtype)))
        elif op[0] == "max":
            width = max(map(len, op[2]))
            full = [list(g) + [g[0]] * (width - len(g)) for g in op[2]]
            steps.append(("max", op[1], np.array(full, dtype=np.intp)))
        else:
            steps.append(op)

    def run(x):
        with np.errstate(all="ignore"):
            vals = [np.array(x, dtype=dtype)]
            for op in steps:
                kind = op[0]
                if kind == "affine":
                    v = vals[op[1]]
                    t = rd(op[3] * v[op[2]])
                    while t.shape[1] > 1:               # sums in pairs, each rounded once
                        m = t.shape[1] // 2
                        s = rd(t[:, :m] + t[:, m:2 * m])
                        if t.shape[1] % 2:
                            s[:, 0] = rd(s[:, 0] + t[:, -1])
                        t = s
                    y = rd(t[:, 0] + op[4]) if t.shape[1] else op[4]
                elif kind == "max":
                    y = vals[op[1]][op[2]].max(axis=1)
                elif kind == "add":
                    y = rd(vals[op[1]] + vals[op[2]])
                elif kind == "mul":
                    y = rd(vals[op[1]] * vals[op[2]])
                elif kind == "relu":
                    y = np.maximum(vals[op[1]], 0)
                else:
                    y = np.array(_function(op, vals[op[1]].tolist(), rnd), dtype=dtype)
                vals.append(y)
            return tuple(vals[-1].tolist())
    return run
