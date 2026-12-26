"""Producer of ``tree-ensemble-proof`` certificates: what a decision tree, a random forest or a
gradient-boosted ensemble does for every input of a box (linear claims, one output always above
another, trends), with readers of the model files of XGBoost and LightGBM.

Pure Python. The readers follow the public formats and source code of XGBoost 3.5.0 (JSON model,
``doc/tutorials/saving_model.rst``, ``src/predictor/predict_fn.h``) and LightGBM 4.7.0 (text model,
``src/io/tree.cpp``, ``include/LightGBM/tree.h``); neither library is needed.
"""

from __future__ import annotations

import heapq
import json
import math
import struct
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from ._common import fraction_text
from .neural_net import _up

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "TreeCounterexample",
    "TreeEnsemble",
    "read_lightgbm",
    "read_xgboost",
    "tree_ensemble_bound",
    "tree_ensemble_eval",
    "tree_ensemble_proof_certificate",
]

#: Formats of the sums: precision and greatest exponent (IEEE 754-2019, table 3.5).
FORMATS = {"binary16": (11, 15), "binary32": (24, 127), "binary64": (53, 1023)}

#: LightGBM reads an input from -z to z as 0, with z this ``float`` (``kZeroThreshold`` in
#: ``include/LightGBM/meta.h``, used by the prediction functions of ``src/c_api.cpp``).
LIGHTGBM_ZERO = Fraction(struct.unpack("<f", struct.pack("<f", 1e-35))[0])

#: Accuracy assumed of ``log`` in XGBoost's base margin, in units of 2^-24 of its result.
LOG_ULPS = 4

#: The checker keeps its sums below 2 to this power when it may choose the unit (``smallBits``).
SMALL_BITS = 62


@dataclass
class TreeEnsemble:
    """An ensemble of trees with exact numbers.

    A tree is a leaf, a number, or a test ``(input, threshold, missing_left, left, right)``: the
    input goes left when it is ``<`` the threshold, or ``<=`` as ``comparison`` says; a missing
    value goes left if ``missing_left``. ``trees`` lists pairs ``(output, tree)``. Output ``c`` is
    ``(base[c] + Σ leaves) / divisor``."""

    n_inputs: int
    trees: list
    base: list
    comparison: str = "<"
    divisor: int = 1
    #: How far each base value of the program may be from ``base`` (``None``: it is exact).
    base_error: list | None = None
    #: The format in which the program adds, or ``None`` for exact arithmetic.
    format: str | None = None
    #: The format to which the program rounds the inputs first, or ``None``.
    input_format: str | None = None
    name: str | None = None
    feature_names: list = field(default_factory=list)


class TreeCounterexample(ValueError):
    """What ``tree_ensemble_proof_certificate`` was asked to prove is false. ``input`` lies in the
    box and breaks it in exact arithmetic (``None`` for a missing value); for a trend, ``raised``
    is the same input with one value raised, and the pair breaks it."""

    def __init__(self, x: list, message: str, raised: list | None = None):
        self.input = x
        self.raised = raised
        super().__init__(message)


# --- readers -----------------------------------------------------------------------------------

def _frac(a) -> Fraction:
    """An exact fraction from any number (NumPy's too) or string."""
    return Fraction(a) if isinstance(a, (int, float, str, Fraction)) else Fraction(float(a))


def _f32(text) -> Fraction:
    """The ``float`` nearest to a decimal of a model file."""
    return Fraction(struct.unpack("<f", struct.pack("<f", float(text)))[0])


def _threshold(t: float, strict: bool, emax: int, p: int) -> Fraction:
    """A threshold as a fraction. An infinite one, which every number is below or above, becomes a
    number that does the same for every finite input of the format."""
    if not math.isinf(t):
        return Fraction(t)
    edge = Fraction(2) ** (emax + 1)  # beyond the numbers of the format
    last = edge - Fraction(2) ** (emax + 1 - p)  # its largest number
    if t > 0:
        return edge if strict else last
    return -last if strict else -edge


def _load(source) -> str:
    """The text of a model: a path, or the text itself."""
    if isinstance(source, Path) or (isinstance(source, str) and "\n" not in source
                                    and not source.lstrip().startswith("{")):
        return Path(source).read_text(encoding="utf-8")
    return source


#: How XGBoost turns ``base_score`` into the margin to which the trees add
#: (``doc/tutorials/intercept.rst``: the link function of the objective).
XGBOOST_LINKS = {
    **dict.fromkeys(["reg:squarederror", "reg:absoluteerror", "reg:pseudohubererror",
                     "reg:quantileerror", "multi:softmax", "multi:softprob", "rank:ndcg",
                     "rank:pairwise", "rank:map", "reg:squaredlogerror", "binary:hinge"],
                    "identity"),
    **dict.fromkeys(["binary:logistic", "reg:logistic"], "logit"),
    **dict.fromkeys(["count:poisson", "reg:gamma", "reg:tweedie"], "log")}


def _margin(p: Fraction, link: str) -> tuple[Fraction, Fraction]:
    """The base margin and a bound on the error of its computation in ``float``: each operation
    rounded to nearest and a logarithm within ``LOG_ULPS`` units (an assumption)."""
    if link == "identity":
        return p, Fraction(0)
    u = 2.0 ** -24
    q = float(p)
    if link == "log":
        if q <= 0:
            raise ValueError("base_score must be above 0 for this objective")
        m = math.log(q)
        e = LOG_ULPS * u * abs(m)
    else:
        if not 0 < q < 1:
            raise ValueError("base_score must be between 0 and 1 for this objective")
        if p == Fraction(1, 2):
            return Fraction(0), Fraction(0)
        a, b = math.log(q), math.log1p(-q)
        m = a - b
        # log(p / (1 - p)), -log(1/p - 1) and log(p) - log(1 - p) are all covered
        e = LOG_ULPS * u * (abs(a) + abs(b)) + 4 * u / (1 - q) + 4 * u / q * (1 - q) + 4 * u
    return Fraction(m), Fraction(math.ceil((e + 1e-14) * 2 ** 40), 2 ** 40)


def read_xgboost(source, *, rounds: int | None = None, base_margin=None) -> TreeEnsemble:
    """The ensemble of an XGBoost model saved as JSON (``booster.save_model("model.json")``); a
    path, the text, or the loaded dictionary.

    The outputs are the *margins* (``predict(..., output_margin=True)``): the sums of the leaves,
    before the sigmoid, softmax or exponential of the objective. XGBoost reads each input as
    ``float`` (binary32), goes left when it is ``<`` the threshold, sends a missing value to the
    default side, and adds the leaves in binary32.

    ``rounds`` keeps the first boosting rounds only (a model stopped early predicts with
    ``best_iteration + 1`` rounds in some interfaces). ``base_margin`` replaces the base value of
    every output (a number or a list), needed for an objective whose link is not known here.

    Refused: categorical splits, trees with vector leaves, trees with weights (dropout, the
    ``dart`` booster) and the ``gblinear`` booster."""
    doc = source if isinstance(source, dict) else json.loads(_load(source))
    learner = doc["learner"]
    gb = learner["gradient_booster"]
    if gb.get("name") != "gbtree":
        raise ValueError(f"only the gbtree booster is read, not {gb.get('name')!r}")
    model = gb["model"]
    if any(float(w) != 1 for w in model.get("weight_drop") or []):
        raise ValueError("trees with weights (dart, dropout) are not supported")
    par = learner["learner_model_param"]
    n_out = max(int(par.get("num_class", 0)), int(par.get("num_target", 1)), 1)
    raw = model["trees"]
    info = model["tree_info"]
    if rounds is not None:
        ptr = model.get("iteration_indptr")
        if not ptr:
            raise ValueError("rounds: this file has no iteration_indptr")
        if not 0 < rounds < len(ptr):
            raise ValueError(f"rounds: from 1 to {len(ptr) - 1}")
        raw = raw[:ptr[rounds]]
        info = info[:ptr[rounds]]
    trees = []
    for i, (t, c) in enumerate(zip(raw, info)):
        if int(t.get("tree_param", {}).get("size_leaf_vector", 1) or 1) > 1:
            raise ValueError(f"tree {i}: vector leaves (multi_output_tree) are not supported")
        if any(t.get("split_type", [])) or t.get("categories_nodes"):
            raise ValueError(f"tree {i}: categorical splits are not supported")
        left, right = t["left_children"], t["right_children"]
        cond, idx, dflt = t["split_conditions"], t["split_indices"], t["default_left"]

        def leaf(n, left=left):
            return left[n] == -1

        def value(n, cond=cond):
            return _f32(cond[n])

        def test(n, idx=idx, cond=cond, dflt=dflt, left=left, right=right):
            thr = struct.unpack("<f", struct.pack("<f", float(cond[n])))[0]
            return (int(idx[n]), _threshold(thr, True, 127, 24), bool(dflt[n]), left[n],
                    right[n])

        trees.append((int(c), _build(0, leaf, value, test)))
    objective = learner.get("objective", {}).get("name")
    if base_margin is not None:
        vals = base_margin if isinstance(base_margin, (list, tuple)) else [base_margin] * n_out
        base, err = [_frac(v) for v in vals], [Fraction(0)] * n_out
        if len(base) != n_out:
            raise ValueError(f"base_margin: {n_out} outputs")
    else:
        link = XGBOOST_LINKS.get(objective)
        if link is None:
            raise ValueError(f"the link of the objective {objective!r} is not known: give "
                             "base_margin, the value that the program starts from")
        scores = [_f32(s) for s in str(par["base_score"]).strip("[] ").split(",")]
        if len(scores) == 1:
            scores = scores * n_out
        if len(scores) != n_out:
            raise ValueError(f"base_score has {len(scores)} values for {n_out} outputs")
        base, err = map(list, zip(*(_margin(s, link) for s in scores)))
    return TreeEnsemble(n_inputs=int(par["num_feature"]), trees=trees, base=base, comparison="<",
                        base_error=err if any(err) else None, format="binary32",
                        input_format="binary32", feature_names=list(learner.get("feature_names")
                                                                    or []))


def _build(root, is_leaf, value, test):
    """A nested tree from arrays, without recursion."""
    done: dict = {}
    stack = [root]
    while stack:
        n = stack[-1]
        if is_leaf(n):
            done[n] = value(n)
            stack.pop()
            continue
        j, t, ml, a, b = test(n)
        if a in done and b in done:
            done[n] = (j, t, ml, done.pop(a), done.pop(b))
            stack.pop()
        else:
            stack += [b, a]
            if len(stack) > 10 ** 7:
                raise ValueError("a tree with a cycle")
    return done[root]


def read_lightgbm(source, *, rounds: int | None = None) -> TreeEnsemble:
    """The ensemble of a LightGBM model saved as text (``booster.save_model("model.txt")``); a path
    or the text.

    The outputs are the *raw scores* (``predict(..., raw_score=True)``), before the link function of
    the objective. LightGBM reads each input as ``double``, goes left when it is ``<=`` the
    threshold, and adds the leaves in binary64. For a random forest (``average_output``), the
    outputs are the averages: that sum divided by the number of rounds, as ``predict`` does before
    the link function (``raw_score=True`` gives the sum itself). ``rounds`` keeps the first rounds
    only.

    Its prediction functions read a number within 1e-35 of 0 as 0; a threshold in that range is
    moved to its end, so that these numbers go where 0 goes. A missing value follows
    ``missing_type``: with ``NaN``, it goes to the default side; with ``None``, it is read as 0;
    with ``Zero``, 0 goes to the default side too, and the model is refused if that is not where
    the threshold sends 0.
    Refused: categorical splits and linear trees."""
    head: dict = {}
    blocks: list = []
    cur = head
    for line in _load(source).splitlines():
        line = line.strip()
        if line.startswith("Tree="):
            cur = {}
            blocks.append(cur)
        elif line == "end of trees":
            break
        elif "=" in line:
            k, v = line.split("=", 1)
            cur[k] = v
        elif line:
            cur[line] = ""
    if head.get("version", "v4") not in ("v3", "v4"):
        raise ValueError(f"version {head['version']!r}: v3 and v4 are read")
    per = int(head.get("num_tree_per_iteration", 1))
    if rounds is not None:
        if not 0 < rounds <= len(blocks) // per:
            raise ValueError(f"rounds: from 1 to {len(blocks) // per}")
        blocks = blocks[:rounds * per]
    trees = []
    for i, b in enumerate(blocks):
        if int(b.get("num_cat", 0)):
            raise ValueError(f"tree {i}: categorical splits are not supported")
        if int(b.get("is_linear", 0)):
            raise ValueError(f"tree {i}: linear trees are not supported")
        leaf = [Fraction(float(v)) for v in b["leaf_value"].split()]
        if int(b["num_leaves"]) == 1:
            trees.append((i % per, leaf[0]))
            continue
        feat = [int(v) for v in b["split_feature"].split()]
        thr = [_threshold(float(v), False, 1023, 53) for v in b["threshold"].split()]
        # numbers that LightGBM reads as 0 go where 0 goes
        thr = [LIGHTGBM_ZERO if 0 <= t < LIGHTGBM_ZERO else
               Fraction(math.nextafter(float(-LIGHTGBM_ZERO), -math.inf))
               if -LIGHTGBM_ZERO <= t < 0 else t for t in thr]
        kind = [int(v) for v in b["decision_type"].split()]
        left = [int(v) for v in b["left_child"].split()]
        right = [int(v) for v in b["right_child"].split()]

        def side(n, thr=thr, kind=kind, i=i):
            """Where a missing value goes: bits of ``decision_type`` (``tree.h``)."""
            dflt, missing = bool(kind[n] & 2), (kind[n] >> 2) & 3
            zero = 0 <= thr[n]
            if missing == 2:
                return dflt
            if missing == 1 and dflt != zero:
                raise ValueError(f"tree {i}: zero is sent to the side where numbers near it do not "
                                 "go (zero_as_missing); this is not supported")
            return zero

        trees.append((i % per, _build(0, lambda n: n < 0, lambda n, leaf=leaf: leaf[~n],
                      lambda n, feat=feat, thr=thr, left=left, right=right, side=side: (
                          feat[n], thr[n], side(n), left[n], right[n]))))
    return TreeEnsemble(n_inputs=int(head["max_feature_idx"]) + 1, trees=trees,
                        base=[Fraction(0)] * per, comparison="<=",
                        divisor=len(blocks) // per if "average_output" in head else 1,
                        format="binary64", feature_names=head.get("feature_names", "").split())


# --- evaluation --------------------------------------------------------------------------------

def tree_ensemble_eval(model: TreeEnsemble, x: Sequence) -> list[Fraction]:
    """The outputs on the input ``x`` in exact arithmetic (``None`` or NaN: a missing value). The
    inputs are compared exactly as given: round them first if the program does."""
    v = [None if a is None or a != a else _frac(a) for a in x]
    if len(v) != model.n_inputs:
        raise ValueError(f"{model.n_inputs} inputs are expected, got {len(v)}")
    strict = model.comparison == "<"
    out = [Fraction(b) for b in model.base]
    for c, t in model.trees:
        while isinstance(t, tuple):
            j, thr, ml, a, b = t
            y = v[j]
            t = a if (ml if y is None else y < thr if strict else y <= thr) else b
        out[c] += Fraction(t)
    return [y / model.divisor for y in out]


# --- the box and the trees as the checker sees them ----------------------------------------------
#
# A test node is (top, inputs, input, cut, missing_left, left, right): the largest leaf below it,
# the inputs tested below it (a bit mask), the test. A leaf is (value, 0). Leaves are integers, in
# a unit chosen as the checker does. A domain is (first place, last place, may be missing).

def _node(j, k, ml, a, b):
    return (a[0] if a[0] > b[0] else b[0], a[1] | b[1] | 1 << j, j, k, ml, a, b)


def _sides(d, k, ml):
    """Whether some place of ``d`` goes left, and right."""
    lo, hi, miss = d
    return (lo <= hi and lo <= k) or (miss and ml), (lo <= hi and k < hi) or (miss and not ml)


def _left(d, k, ml):
    return d[0], min(d[1], k), d[2] and ml


def _right(d, k, ml):
    return max(d[0], k + 1), d[1], d[2] and not ml


def _cut(t, j, d):
    """The tree when input ``j`` lies in ``d``."""
    if not t[1] >> j & 1:
        return t
    _, _, i, k, ml, a, b = t
    if i == j:
        lt, rt = _sides(d, k, ml)
        if not rt:
            return _cut(a, j, d)
        if not lt:
            return _cut(b, j, d)
    x, y = _cut(a, j, d), _cut(b, j, d)
    return t if x is a and y is b else _node(i, k, ml, x, y)


def _set(B, j, d):
    return B[:j] + (d,) + B[j + 1:]


class _Box:
    """The model with its cuts, restricted to a box of inputs."""

    def __init__(self, model, low, high, may, always):
        n = model.n_inputs
        if len(low) != n or len(high) != n:
            raise ValueError(f"input_low, input_high: {n} values are expected")
        if model.comparison not in ("<", "<="):
            raise ValueError("comparison: '<' or '<='")
        self.model = model
        self.strict = model.comparison == "<"
        self.may, self.always = sorted(set(may)), sorted(set(always))
        if any(not 0 <= j < n for j in self.may + self.always) or set(may) & set(always):
            raise ValueError("may_be_missing, always_missing: distinct inputs of the model")
        self.low = [self._end(a, False) for a in low]
        self.high = [self._end(a, True) for a in high]
        for j, (a, b) in enumerate(zip(self.low, self.high)):
            if a is not None and b is not None and b < a:
                raise ValueError(f"input {j}: the upper end is below the lower one")
        cuts: list = [set() for _ in range(n)]
        for _, t in model.trees:
            stack = [t]
            while stack:
                s = stack.pop()
                if isinstance(s, tuple):
                    cuts[s[0]].add(Fraction(s[1]))
                    stack += s[3:]
        self.cuts = [sorted(c) for c in cuts]
        self.index = [{q: k for k, q in enumerate(c)} for c in self.cuts]
        self.doms = tuple(self._dom(j) for j in range(n))
        self.trees = [(c, self._prune(t, self.doms)) for c, t in model.trees]
        self.n_out = len(model.base)
        self.errs = self._errors()

    def _end(self, a, up):
        """An end of the box; rounded outwards if the program rounds the inputs."""
        if a is None or (not isinstance(a, (str, Fraction)) and math.isinf(a)):
            return None
        q = _frac(a)
        if self.model.input_format is None:
            return q
        p, emax = FORMATS[self.model.input_format]
        if q == 0:
            return q
        e = abs(q.numerator).bit_length() - q.denominator.bit_length()
        if abs(q) < Fraction(2) ** e:
            e -= 1  # now 2^e <= |q| < 2^(e + 1)
        unit = Fraction(2) ** (max(e, 1 - emax) - p + 1)
        r = (math.ceil(q / unit) if up else math.floor(q / unit)) * unit
        if abs(r) >= Fraction(2) ** (emax + 1):
            raise ValueError(f"an end of the box is too large for {self.model.input_format}")
        return r

    def rank(self, j, q):
        """How many cuts the value ``q`` of input ``j`` has passed."""
        return sum(not (q < c if self.strict else q <= c) for c in self.cuts[j])

    def _dom(self, j):
        if j in self.always:
            return 1, 0, True
        lo, hi = self.low[j], self.high[j]
        return (0 if lo is None else self.rank(j, lo),
                len(self.cuts[j]) if hi is None else self.rank(j, hi), j in self.may)

    def _prune(self, t, B):
        """A tree over places with exact leaves, without the branches outside the box."""
        if not isinstance(t, tuple):
            return Fraction(t)
        j, thr, ml, a, b = t
        k = self.index[j][Fraction(thr)]
        d = B[j]
        lt, rt = _sides(d, k, ml)
        if lt and not rt:
            return self._prune(a, B)
        if rt and not lt:
            return self._prune(b, B)
        return (j, k, ml, self._prune(a, _set(B, j, _left(d, k, ml))),
                self._prune(b, _set(B, j, _right(d, k, ml))))

    def _errors(self):
        """The checker's bounds on the errors of the outputs as run (``outErr``)."""
        m = self.model
        errs = [Fraction(0)] * self.n_out if m.base_error is None else \
            [Fraction(e) for e in m.base_error]
        if m.format is None:
            return [e / m.divisor for e in errs]
        p, emax = FORMATS[m.format]
        u, eta = Fraction(1, 2 ** p), Fraction(1, 2 ** (p + emax - 1))
        big = (2 - Fraction(2, 2 ** p)) * 2 ** emax
        pos, neg, cnt = [0] * self.n_out, [0] * self.n_out, [0] * self.n_out
        for c, t in self.trees:
            vals = _leaves(t)
            pos[c] += max(max(vals), 0)
            neg[c] += max(-min(vals), 0)
            cnt[c] += 1
        out = []
        for c in range(self.n_out):
            b, e, n = Fraction(m.base[c]), errs[c], cnt[c]
            M = max(max(b, 0) + pos[c], max(-b, 0) + neg[c]) + e
            if n * u >= 1:
                raise ValueError("too many trees for the precision of the sums")
            P = _up(1 / (1 - n * u))
            if P * (M + n * eta) > big:
                raise ValueError("a sum may overflow")
            E = (P - 1) * M + n * P * eta
            out.append(e + E if m.divisor == 1 else
                       (e + E) / m.divisor + (u * ((M + E) / m.divisor) + eta))
        return out

    def weigh(self, w):
        """The trees with their weights in ``Σ w c · output c``."""
        return [(w[c] / self.model.divisor, t) for c, t in self.trees if w[c]]

    def offset(self, w):
        """The part of ``Σ w c · output c`` that comes from the base values."""
        return sum((a * Fraction(b) for a, b in zip(w, self.model.base)),
                   Fraction(0)) / self.model.divisor

    def slack(self, w):
        return sum((abs(a) * e for a, e in zip(w, self.errs)), Fraction(0))

    def point(self, B):
        """An input of the box whose places lie in ``B`` (the first place of each input)."""
        x: list = []
        for j, (lo, hi, _) in enumerate(B):
            if lo > hi:
                x.append(None)
                continue
            c = self.cuts[j]
            if self.strict:
                q = c[lo - 1] if lo else self.low[j]
                if q is None:
                    q = c[0] - 1 if c else Fraction(0)
                    if self.high[j] is not None:
                        q = min(q, self.high[j])
                elif self.low[j] is not None:
                    q = max(q, self.low[j])
            else:
                q = c[lo] if lo < len(c) else self.high[j]
                if q is None:
                    q = max(c[-1] + 1 if c else Fraction(0),
                            self.low[j] if self.low[j] is not None else Fraction(0))
                elif self.high[j] is not None:
                    q = min(q, self.high[j])
            x.append(q)
        return x


def _leaves(t):
    out, stack = [], [t]
    while stack:
        s = stack.pop()
        if isinstance(s, tuple):
            stack += s[3:]
        else:
            out.append(s)
    return out


def _unit(ts, exact):
    """The checker's unit for the leaves (``unitFor``)."""
    D, T = 1, 1
    for w, t in ts:
        vals = _leaves(t)
        for v in vals:
            D = math.lcm(D, (w * v).denominator)
        T += math.ceil(abs(w) * max(abs(v) for v in vals))
    if exact or D * 2 * T < 2 ** SMALL_BITS:
        return D
    return 2 ** max(SMALL_BITS - (2 * T).bit_length(), 0)


def _scaled(t, w, S):
    """A tree with its leaves in units of ``1 / S``, rounded up."""
    if isinstance(t, tuple):
        return _node(t[0], t[1], t[2], _scaled(t[3], w, S), _scaled(t[4], w, S))
    return math.ceil(w * t * S), 0


def _greedy(ts, B):
    """A box of places inside ``B`` reached by going, tree after tree, to the larger side; and the
    sum of the leaves there."""
    B = list(B)
    s = 0
    for t in ts:
        while t[1]:
            _, _, j, k, ml, a, b = t
            lt, rt = _sides(B[j], k, ml)
            if lt and (not rt or a[0] >= b[0]):
                B[j] = _left(B[j], k, ml)
                t = a
            else:
                B[j] = _right(B[j], k, ml)
                t = b
        s += t[0]
    # settle inputs that may still be missing: keep the numbers if there are some
    return [(lo, hi, m and lo > hi) for lo, hi, m in B], s


#: How much more the smaller of the two gains of a split counts than the larger one.
SPLIT_BALANCE = 3


def _choose(ts, B):
    """The test at the root of some tree whose two sides lower the bound the most."""
    gains: dict = {}
    for t in ts:
        top, _, j, k, ml, a, b = t
        g = gains.setdefault((j, k, ml and B[j][2]), [0, 0])
        g[0] += top - a[0]
        g[1] += top - b[0]
    return max(gains, key=lambda c: SPLIT_BALANCE * min(gains[c]) + max(gains[c]))


def _restrict(ts, acc, j, d):
    """The trees when input ``j`` lies in ``d``, the leaves added to ``acc``, and the new bound."""
    out = []
    top = 0
    for t in ts:
        t = _cut(t, j, d)
        if t[1]:
            out.append(t)
            top += t[0]
        else:
            acc += t[0]
    return out, acc, acc + top


class _Broken(Exception):
    """A box of places where the sum exceeds the bound."""

    def __init__(self, B):
        self.B = B


def _split_proof(ts, B, b, max_leaves):
    """A tree of splits, in preorder, that proves ``Σ ts ≤ b`` in ``B``. Raises ``_Broken`` if a
    place that breaks it is found."""
    ts0 = [t for t in ts if t[1]]
    acc0 = sum(t[0] for t in ts if not t[1])
    stack = [(ts0, acc0, acc0 + sum(t[0] for t in ts0), B)]
    out: list = []
    leaves = 0
    while stack:
        ts, acc, top, B = stack.pop()
        if top <= b:
            out.append(0)
            leaves += 1
            continue
        P, s = _greedy(ts, B)
        if acc + s > b:
            raise _Broken(P)
        if leaves + len(stack) >= max_leaves:
            raise ValueError(f"no proof found with {max_leaves} cases: take a smaller box, a "
                             "looser bound or a larger max_leaves")
        j, k, ml = _choose(ts, B)
        out.append([j, k, 1] if ml else [j, k])
        dl, dr = _left(B[j], k, ml), _right(B[j], k, ml)
        stack.append((*_restrict(ts, acc, j, dr), _set(B, j, dr)))
        stack.append((*_restrict(ts, acc, j, dl), _set(B, j, dl)))
    return out


# --- trends ------------------------------------------------------------------------------------

def _fix(t, j, m):
    """The tree with input ``j`` a number at the place ``m``."""
    if not isinstance(t, tuple):
        return t
    i, k, ml, a, b = t
    if i == j:
        return _fix(a if m <= k else b, j, m)
    return i, k, ml, _fix(a, j, m), _fix(b, j, m)


def _minus(a, b, B):
    """``a - b`` in the box ``B``, as one tree."""
    if isinstance(a, tuple):
        j, k, ml, x, y = a
        lt, rt = _sides(B[j], k, ml)
        if lt and not rt:
            return _minus(x, b, B)
        if rt and not lt:
            return _minus(y, b, B)
        return (j, k, ml, _minus(x, b, _set(B, j, _left(B[j], k, ml))),
                _minus(y, b, _set(B, j, _right(B[j], k, ml))))
    if isinstance(b, tuple):
        j, k, ml, x, y = b
        lt, rt = _sides(B[j], k, ml)
        if lt and not rt:
            return _minus(a, x, B)
        if rt and not lt:
            return _minus(a, y, B)
        return (j, k, ml, _minus(a, x, _set(B, j, _left(B[j], k, ml))),
                _minus(a, y, _set(B, j, _right(B[j], k, ml))))
    return a - b


def _diff(t, B, j, m):
    """The change of the tree when input ``j`` goes back over the cut ``m``; ``None`` if none."""
    if not isinstance(t, tuple):
        return None
    i, k, ml, a, b = t
    if i == j:
        if m != k:
            return _diff(a if m < k else b, B, j, m)
        return _minus(_fix(a, j, m), _fix(b, j, m + 1), B)
    x, y = _diff(a, B, j, m), _diff(b, B, j, m)
    if x is None and y is None:
        return None
    zero = Fraction(0)
    return i, k, ml, zero if x is None else x, zero if y is None else y


def _tests_of(t, j):
    out, stack = set(), [t]
    while stack:
        s = stack.pop()
        if isinstance(s, tuple):
            if s[0] == j:
                out.add(s[1])
            stack += s[3:]
    return out


def _trend(box, w, j, each, max_leaves):
    """The proofs of the steps of a trend: ``True`` if each tree alone follows it (unless ``each``
    is false), else a list of ``{"cut", "proof"}``."""
    ts = box.weigh(w)
    by_cut: dict = {}
    for w_, t in ts:
        for m in _tests_of(t, j):
            by_cut.setdefault(m, []).append((w_, t))
    B = box.doms
    lo, hi, _ = B[j]
    steps = []
    alone = True
    for m in range(lo, hi):
        ds = [(w_, d) for w_, d in ((w_, _diff(t, B, j, m)) for w_, t in by_cut.get(m, []))
              if d is not None]
        alone = alone and all(w_ * v <= 0 for w_, d in ds for v in _leaves(d))
        steps.append((m, ds))
    if alone and each is not False:
        return True
    if each:
        raise ValueError(f"a tree alone does not follow the trend in input {j} (the sum may still: "
                         "leave each_tree out)")
    proofs = []
    for m, ds in steps:
        S = _unit(ds, True)
        try:
            p = _split_proof([_scaled(d, w_, S) for w_, d in ds], B, 0, max_leaves)
        except _Broken as e:
            P = list(e.B)
            P[j] = (m, m, False)
            x = box.point(P)
            P[j] = (m + 1, m + 1, False)
            y = box.point(P)
            y = [b if i == j else a for i, (a, b) in enumerate(zip(x, y))]
            raise TreeCounterexample(
                x, f"the trend is false: raising input {j} from {float(x[j])} to {float(y[j])}, "
                   f"the other inputs at {_show(x)}, moves the output the wrong way", y) from None
        if p != [0]:
            proofs.append({"cut": m, "proof": p})
    return proofs


# --- the certificate -----------------------------------------------------------------------------

def _show(x):
    return [None if a is None else float(a) for a in x]


def _weights(box, d, sign=1):
    if d.get("objective") is not None:
        w = [_frac(a) for a in d["objective"]]
        if len(w) != box.n_out:
            raise ValueError(f"objective: {box.n_out} weights are expected")
    else:
        c = d.get("output", 0)
        if not 0 <= c < box.n_out:
            raise ValueError(f"output: from 0 to {box.n_out - 1}")
        w = [Fraction(int(i == c)) for i in range(box.n_out)]
    return [sign * a for a in w]


def _floor_units(beta, S, strict):
    return math.ceil(beta * S) - 1 if strict else math.floor(beta * S)


def _prove_claim(box, w, bound, strict, max_leaves, what):
    ts = box.weigh(w)
    S = _unit(ts, False)
    room = bound - box.offset(w) - box.slack(w)
    trees = [_scaled(t, a, S) for a, t in ts]
    try:
        return _split_proof(trees, box.doms, _floor_units(room, S, strict), max_leaves)
    except _Broken as e:
        x = box.point(e.B)
        v = sum((a * y for a, y in zip(w, tree_ensemble_eval(box.model, x))), Fraction(0))
        if v > bound or (strict and v == bound):
            raise TreeCounterexample(x, f"{what} is false: the input {_show(x)} gives {float(v)}, "
                                        f"not {'<' if strict else '<='} {float(bound)}") from None
        raise ValueError(f"{what}: the input {_show(x)} gives {float(v)}, too close to "
                         f"{float(bound)} for the rounding of the program "
                         f"(up to {float(box.slack(w)):.3g})") from None


def tree_ensemble_bound(model: TreeEnsemble, input_low: Sequence, input_high: Sequence, *,
                        objective: Sequence | None = None, output: int = 0, gap=0,
                        may_be_missing: Sequence[int] = (), always_missing: Sequence[int] = (),
                        max_leaves: int = 20000) -> tuple[Fraction, Fraction, list]:
    """The largest value of ``objective · output`` (or of one ``output``) over a box, within
    ``gap``: ``(bound, value, x)``, where no input of the box exceeds ``bound`` (rounding of the
    program included, so a certificate can be made for it) and the input ``x`` reaches ``value`` in
    exact arithmetic. The search stops after ``max_leaves`` cases; the bound is then true but the
    gap larger. For the smallest value, negate the objective."""
    box = _Box(model, input_low, input_high, may_be_missing, always_missing)
    w = _weights(box, {"objective": objective, "output": output})
    ts = box.weigh(w)
    S = _unit(ts, False)
    trees = [_scaled(t, a, S) for a, t in ts]
    acc = sum(t[0] for t in trees if not t[1])
    trees = [t for t in trees if t[1]]
    g = math.floor(_frac(gap) * S)
    heap = [(-acc - sum(t[0] for t in trees), 0, trees, acc, box.doms)]
    best, at = None, None
    n = 0
    while True:
        top, _, ts, acc, B = heap[0]
        P, s = _greedy(ts, B)
        if best is None or acc + s > best:
            best, at = acc + s, P
        if -top <= best + g or n >= max_leaves:
            break
        heapq.heappop(heap)
        j, k, ml = _choose(ts, B)
        for d in (_left(B[j], k, ml), _right(B[j], k, ml)):
            new, a, t = _restrict(ts, acc, j, d)
            n += 1
            heapq.heappush(heap, (-t, n, new, a, _set(B, j, d)))
    x = box.point(at)
    v = sum((a * y for a, y in zip(w, tree_ensemble_eval(model, x))), Fraction(0))
    return Fraction(max(-heap[0][0], best), S) + box.offset(w) + box.slack(w), v, x


def _tree_json(t, index):
    out, stack = [], [t]
    while stack:
        s = stack.pop()
        if isinstance(s, tuple):
            j, thr, ml, a, b = s
            k = index[j][Fraction(thr)]
            out.append([j, k, 1] if ml else [j, k])
            stack += [b, a]
        else:
            out.append(fraction_text(Fraction(s)))
    return out


def tree_ensemble_proof_certificate(model: TreeEnsemble, input_low: Sequence, input_high: Sequence,
                                    *, claims: Sequence[dict] = (), trends: Sequence[dict] = (),
                                    may_be_missing: Sequence[int] = (),
                                    always_missing: Sequence[int] = (), max_leaves: int = 20000,
                                    name: str | None = None) -> dict:
    """A ``tree-ensemble-proof`` certificate: what ``model`` does for every input of a box.

    ``input_low`` and ``input_high`` are the ends of the box, ``None`` for no bound. If the model
    has an ``input_format`` (XGBoost), they are rounded outwards to numbers of it.

    ``claims`` lists dictionaries:

    - ``{"objective": [...], "bound": b}`` or ``{"output": c, "bound": b}``: the weighted outputs
      are at most ``b`` (below it with ``"strict": True``);
    - ``{"above": (a, b), "margin": m}``: output ``a`` exceeds output ``b`` by more than ``m``
      (0 by default);
    - ``{"wins": a, "margin": m}``: output ``a`` exceeds every other output.

    ``trends`` lists ``{"input": j, "direction": "up"}`` (or ``"down"``), with ``output`` or
    ``objective``: raising input ``j`` never lowers (raises) it. By default the proof is made tree
    by tree if that is possible (the trend then survives rounding), else for the sum; ``"each_tree":
    True`` or ``False`` imposes one or the other. ``tolerance`` is the room for rounding of the
    second, by default as little as the checker accepts.

    Raises ``TreeCounterexample`` with an input that breaks a claim or a trend when one is found,
    and ``ValueError`` when a proof needs more than ``max_leaves`` cases, or when a claim is too
    close to failing for the rounding of the program."""
    box = _Box(model, input_low, input_high, may_be_missing, always_missing)

    def ends(v):
        return [None if a is None else fraction_text(a) for a in v]

    cert: dict = {"kind": "tree-ensemble-proof"}
    if name or model.name:
        cert["name"] = name or model.name
    cert["comparison"] = model.comparison
    cert["cuts"] = [[fraction_text(q) for q in c] for c in box.cuts]
    cert["base"] = [fraction_text(Fraction(b)) for b in model.base]
    if model.base_error is not None:
        cert["baseError"] = [fraction_text(Fraction(b)) for b in model.base_error]
    if model.divisor != 1:
        cert["divisor"] = model.divisor
    cert["trees"] = [{**({"output": c} if c else {}), "nodes": _tree_json(t, box.index)}
                     for c, t in model.trees]
    cert["inputLow"], cert["inputHigh"] = ends(box.low), ends(box.high)
    if box.may:
        cert["mayBeMissing"] = box.may
    if box.always:
        cert["alwaysMissing"] = box.always
    if model.input_format:
        cert["inputFormat"] = model.input_format
    if model.format:
        cert["format"] = model.format

    todo = []
    for c in claims:
        extra = set(c) - {"objective", "output", "bound", "strict", "above", "wins", "margin"}
        if extra or sum(k in c for k in ("bound", "above", "wins")) != 1:
            raise ValueError(f"a claim gives bound, above or wins: {c}")
        if "wins" in c:
            todo += [{"above": (c["wins"], b), "margin": c.get("margin", 0)}
                     for b in range(box.n_out) if b != c["wins"]]
        else:
            todo.append(c)
    out = []
    for i, c in enumerate(todo):
        if "above" in c:
            a, b = c["above"]
            if a == b or not (0 <= a < box.n_out and 0 <= b < box.n_out):
                raise ValueError("above: two different outputs")
            m = _frac(c.get("margin", 0))
            w = [Fraction((d == b) - (d == a)) for d in range(box.n_out)]
            p = _prove_claim(box, w, -m, True, max_leaves, f"claim {i}, output {a} above {b},")
            o: dict = {"above": [a, b], **({"margin": fraction_text(m)} if m else {})}
        else:
            w, bound = _weights(box, c), _frac(c["bound"])
            strict = bool(c.get("strict", False))
            p = _prove_claim(box, w, bound, strict, max_leaves, f"claim {i}")
            o = {"objective": [fraction_text(a) for a in w], "bound": fraction_text(bound),
                 **({"strict": True} if strict else {})}
        out.append({**o, **({} if p == [0] else {"proof": p})})
    if out:
        cert["claims"] = out
    out = []
    for c in trends:
        extra = set(c) - {"input", "direction", "output", "objective", "each_tree", "tolerance"}
        if extra or c.get("direction") not in ("up", "down"):
            raise ValueError(f"a trend gives input and direction ('up' or 'down'): {c}")
        j = c["input"]
        if not 0 <= j < model.n_inputs or j in box.always:
            raise ValueError(f"no trend in input {j}")
        w = _weights(box, c, 1 if c["direction"] == "up" else -1)
        o = {"input": j, "direction": c["direction"]}
        if c.get("objective") is not None:
            o["objective"] = [fraction_text(_frac(a)) for a in c["objective"]]
        elif c.get("output"):
            o["output"] = c["output"]
        r = _trend(box, w, j, c.get("each_tree"), max_leaves)
        if r is True:
            o["eachTree"] = True
        else:
            need = 2 * box.slack(w)
            tol = c.get("tolerance")
            if tol is None:
                tol = Fraction(math.ceil(need * 10 ** 12), 10 ** 12)
            tol = _frac(tol)
            if tol < need:
                raise ValueError(f"tolerance: at least {float(need):.3g} for the rounding")
            if tol:
                o["tolerance"] = fraction_text(tol)
            if r:
                o["proofs"] = r
        out.append(o)
    if out:
        cert["trends"] = out
    if not claims and not trends:
        raise ValueError("give at least one claim or trend")
    return cert
