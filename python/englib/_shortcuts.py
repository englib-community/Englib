"""The common questions about a model, one call each. Each gives a ``Proof`` or raises."""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction
from pathlib import Path

import englib_cert as _ec
from englib_cert.vnnlib import VnnlibCounterexample

from ._claims import Linear, Symbols
from ._network import Network, network
from ._numbers import exact, show, written
from ._proved import CASES, NetworkProblem, around, ends
from ._reading import Inputs, Range
from ._results import BAD_NEWS, NotProven, Proof, StaleProof, refused, submit
from ._stored import Domain, StoredProof, read

#: Into how many parts each input is cut in turn, for `close_to`, by the number of inputs.
GAP_CUTS = {1: (1, 8, 64), 2: (1, 4, 12), 3: (1, 2, 5)}
#: The greatest number of boxes into which `trend` cuts the ranges, and of points that a shortcut
#: tries.
MAX_BOXES, TRIES = 256, 200


def _refused(what, error, counterexample=None, output=None) -> Proof:
    return refused(what, error, counterexample=counterexample, output=output)


def _net(net) -> Network:
    net = net if isinstance(net, Network) else network(net)
    net.unchanged()
    return net


def _domain(net: Network, ranges: dict, domain) -> Domain:
    ranges = {**ranges, **(domain or {})}
    names = list(net.inputs) if not isinstance(net.inputs, str) else \
        [net.inputs] if net.n_inputs == 1 else [f"{net.inputs}[{j}]" for j in range(net.n_inputs)]
    if isinstance(net.inputs, str) and net.n_inputs > 1 and set(ranges) == {net.inputs}:
        a, b = ranges[net.inputs]
        ranges = dict(zip(names, zip(*(v if hasattr(v, "__len__") else [v] * net.n_inputs
                                       for v in (a, b)))))
    if set(ranges) != set(names):
        raise ValueError(f"give a range for each input: {', '.join(names)}")
    pairs = [ends(*(ranges[n] if isinstance(ranges[n], (tuple, list, Range)) else (ranges[n],) * 2),
                  net.rounded) for n in names]
    return Domain(names, [a for a, _ in pairs], [b for _, b in pairs])


def _points(dom: Domain):
    """Corners, then random points."""
    rng = random.Random(0)
    yield from itertools.islice(itertools.product(*zip(dom.low, dom.high)), TRIES)
    for _ in range(TRIES):
        yield [a + (b - a) * Fraction(rng.randrange(1025), 1024) for a, b in zip(dom.low, dom.high)]


def require(*certificates, verdict: str | None = None, base=None, strict: bool = True) -> Proof:
    """Check certificates of any kind (dictionaries, or paths of files) and raise unless all are
    accepted. ``base``: the folder of the files that they name.

    Some certificates prove bad news, such as ``ALARM``: the certificate is right, and something is
    wrong with what it is about. They raise too, unless ``verdict`` says that this is expected. With
    ``verdict``, any other verdict raises."""
    if not certificates:
        raise TypeError("require: give at least one certificate")
    certs = []
    for c in certificates:
        if not isinstance(c, dict):
            if not Path(c).is_file():
                raise FileNotFoundError(f"there is no certificate {c}")
            c = str(c)
        certs.append(c)
    what = ", ".join(dict.fromkeys(str(c.get("name") or c.get("kind", "certificate"))
                                   if isinstance(c, dict) else Path(c).name for c in certs))

    def then(proof, answers):
        bad = [r.verdict for r in answers if r.ok and (
            r.verdict != verdict if verdict is not None else r.verdict in BAD_NEWS)]
        if proof.ok and bad:
            proof.ok = False
            proof.error = f"the certificate is right, and its verdict is {bad[0]!r}: " + (
                f"{proof.summary} (if this is what you expect, write verdict={bad[0]!r})"
                if verdict is None else f"{verdict!r} was expected")
    return submit(Proof(what, certs, base=base, then=then), strict)


def load(path, subject: str | None = None) -> StoredProof:
    """A stored proof, as a guard for a function that runs elsewhere:

        inside = englib.load("englib_proofs/pump.answer.json")
        inside(flow=0.5, vibration=0.2)     # raises OutsideProof when outside the proved ranges

    The file must agree with its certificates; the checker is not run again (``englib.require`` does
    that for the certificates). It does not know which function you guard: that is up to you. With
    ``subject``, the SHA-256 that your program expects in the file, another one raises
    ``StaleProof``."""
    stored = read(path)
    if subject is not None and subject != stored.data["subject"]:
        raise StaleProof(f"the stored proof {path} is not the one that was expected: its subject "
                         f"is {stored.data['subject']}")
    return StoredProof(stored)


def same_class(net, point, radius, *, low=None, high=None, arithmetic: str | None = None,
               cases: int = CASES, strict: bool = True) -> Proof:
    """Prove that a classifier gives the same answer for every input within ``radius`` of ``point``
    in each entry (cut to ``low`` and ``high``). The proof's ``value`` is this answer."""
    net = _net(net)
    x = [exact(v) for v in net.read_inputs((point,), {})] if net.n_inputs > 1 else [exact(point)]
    y = net(*x) if net.n_inputs == 1 else net([float(v) for v in x])
    k = max(range(len(y)), key=lambda i: y[i])
    winner = net.outputs[k] if net.outputs else k
    problem = NetworkProblem(net, ["x"], Inputs(["x"], {"x": around(x, radius, low, high)}),
                             lambda out: out.wins(k), arithmetic, cases)
    what = f"the answer stays {winner!r} within {show(written(radius))} of the point, in " \
           + ("exact arithmetic" if problem.arithmetic == "real" else problem.arithmetic)
    return _search(problem, what, winner, strict)


def _search(problem, what, value, strict) -> Proof:
    try:
        certs = problem.search(what)
    except NotProven as e:
        e.proof.value = value
        return submit(e.proof, strict)
    return submit(Proof(what, certs, value=value, evidence=problem.evidence()), strict)


def close_to(net, other, by=None, *, domain: dict | None = None, strict: bool = True,
             **ranges) -> Proof:
    """Prove that two versions of a network give nearly the same outputs, for every input in the
    ranges: each output differs by at most ``by`` (one number, or one for each output). Without
    ``by``, the differences are only bounded. The proof's ``value`` lists the bounds, one for each
    output.

    ``net`` is taken in exact arithmetic. ``other`` is a network of the same shape, for example
    pruned, also in exact arithmetic; or a number format such as ``"binary16"``: the network with
    its weights and its operations rounded to it; or a network with ``integers``. For networks of
    plain layers."""
    net = _net(net)
    if isinstance(other, str):
        other, run, words = network(net, format=other), other, f"the network run in {other}"
    else:
        other = _net(other)
        run = "integers" if other.integers is not None else None
        words = "the integer version" if run else "the other network"
    if not net.layers or not other.layers:
        raise ValueError("close_to is for networks of plain layers with ReLU")
    dom = _domain(net, ranges, domain)
    n, m = net.n_inputs, net.n_outputs
    limit = None if by is None else [written(v) for v in
                                     (by if isinstance(by, (list, tuple)) else [by] * m)]
    if limit is not None and len(limit) != m:
        raise ValueError(f"by: {m} numbers are expected, one for each output")
    box = {"input_low": dom.low, "input_high": dom.high}
    span = "a bound" if limit is None else ", ".join(map(show, limit))
    what = f"{words} stays within {span} of the network, for {dom.words()}"

    def bounds(k):
        """Certificates of the differences, with each input cut into ``k`` parts, and their sums."""
        cut = {"splits": [k] * n}
        certs = []
        if run != "integers" and (run is None or net.layers != other.layers):
            certs.append(_ec.relu_equivalence_certificate(layers=net.layers, layers2=other.layers,
                                                          **box, **cut))
        if run == "integers":
            certs.append(_ec.quantized_net_gap_certificate(reference=net.layers, **box, **cut,
                                                           **other.integers))
        elif run:
            certs.append(_ec.relu_float_gap_certificate(layers=other.layers, **box, **cut, fmt=run))
        return certs, [sum(_ec.read_fraction(c["gap"][i]) for c in certs) for i in range(m)]

    def farther():
        """An input where the two differ by more than ``by``: it, and the two outputs."""
        for x in _points(dom):
            if run == "integers" and [other.rounded(v) for v in x] != x:
                continue
            x = x if run is None else [Fraction(other.rounded(v)) for v in x]
            y = _ec.relu_eval(net.layers, x)
            z = _ec.relu_eval(other.layers, x) if run is None else \
                [Fraction(v) for v in other.run([float(v) for v in x])]
            if any(abs(a - b) > d for a, b, d in zip(y, z, limit)):
                return x, y, z
        return None

    certs, gaps, error, far = [], None, "", None
    for k in GAP_CUTS.get(n, (1,)):
        if limit is None and k == 1 and n in GAP_CUTS:
            continue
        try:
            certs, gaps = bounds(k)
        except ValueError as e:
            error = str(e)
            continue
        if limit is None or all(g <= d for g, d in zip(gaps, limit)):
            break
        far = far or farther()
        if far:
            break
    if gaps is None:
        return submit(_refused(what, error), strict)
    value = [float(g) for g in gaps]
    if far:
        x, y, z = far
        return submit(_refused(
            what, "at " + ", ".join(f"{nm} = {show(v)}" for nm, v in zip(dom.names, x))
            + f" they give {', '.join(map(show, y))} and {', '.join(map(show, z))}",
            dict(zip(dom.names, map(float, x))), [float(v) for v in z]), strict)
    if limit is not None and any(g > d for g, d in zip(gaps, limit)):
        p = _refused(what, f"the greatest difference that can be shown is "
                           f"{', '.join(map(show, gaps))}, more than {span}; no input with a "
                           "larger difference was found")
        p.value = value
        return submit(p, strict)

    def then(proof, _):
        if proof.ok:
            proof.summary = f"each output differs by at most " \
                            f"{', '.join(map(show, gaps))}"
    return submit(Proof(what, certs, value=value, then=then), strict)


def trend(net, input: str, direction: str, *, of=None, domain: dict | None = None,
          strict: bool = True, **ranges) -> Proof:
    """Prove a trend: when ``input`` rises and the other inputs stay as they are, an output never
    falls (``direction="rises"``) or never rises (``"falls"``), everywhere in the ranges.

    ``of`` names the quantity: ``of=lambda y: y.normal - y.alarm``. It can be left out when there is
    one output. The proof is for the network in exact arithmetic. The ranges are cut into boxes
    until the trend is shown in each. ``value`` is the number of boxes."""
    if direction not in ("rises", "falls"):
        raise ValueError("direction: \"rises\" or \"falls\"")
    net = _net(net)
    if net.integers is not None:
        raise ValueError("trend is for a network without integers")
    dom = _domain(net, ranges, domain)
    if input not in dom.names:
        raise ValueError(f"there is no input {input!r}: the inputs are {', '.join(dom.names)}")
    j, n = dom.names.index(input), net.n_inputs
    y = Symbols(net.outputs or tuple(f"y[{k}]" for k in range(net.n_outputs)))
    q = of(y) if of else y
    if isinstance(q, Symbols):
        if len(q) != 1:
            raise ValueError("say which output: of=lambda y: y.name")
        q = q[0]
    if not isinstance(q, Linear) or not q.out or q.inp:
        raise TypeError("of: a weighted sum of the outputs is expected, such as lambda y: y.a - "
                        "y.b")
    row = [q.out.get(k, 0) for k in range(net.n_outputs)]
    nodes = [*net.nodes, {"op": "dense", "weights": [row], "bias": [q.const]}]
    sign = 1 if direction == "rises" else -1
    never = "falls" if sign > 0 else "rises"
    what = f"{q} never {never} when {input} rises, for {dom.words()}"

    def at(x):
        lo, hi = _ec.graph_bounds(nodes, x, x)
        return lo[0], hi[0]

    def wrong():
        """Two inputs that break the trend, for certain."""
        if dom.low[j] == dom.high[j]:
            return None
        for x in itertools.islice(_points(dom), 2 * TRIES):
            t = sorted({x[j], (x[j] + dom.high[j]) / 2, x[j] + (dom.high[j] - x[j]) / 16})
            for a, b in zip(t, t[1:]):
                p, r = [*x[:j], a, *x[j + 1:]], [*x[:j], b, *x[j + 1:]]
                (l1, u1), (l2, u2) = at(p), at(r)
                if (l1 > u2) if sign > 0 else (l2 > u1):
                    return p, r, u1, u2
        return None

    cuts = [1] * n

    def boxes(cuts):
        sides = [[(a + (b - a) * Fraction(i, k), a + (b - a) * Fraction(i + 1, k))
                  for i in range(k)] for a, b, k in zip(dom.low, dom.high, cuts)]
        return [([s[0] for s in c], [s[1] for s in c]) for c in itertools.product(*sides)]

    def worst(cuts):
        """The least slope in the wanted direction over the boxes, and how many have a wrong one."""
        found = []
        for lo, hi in boxes(cuts):
            a, b = _ec.graph_slopes(nodes, lo, hi)
            found.append(a[0][j] if sign > 0 else -b[0][j])
        return sum(s < 0 for s in found), -min(found)

    try:
        score, pair = worst(cuts), None
        if score[0]:
            pair = wrong()
        while score[0] and not pair:
            options = [[*cuts[:i], 2 * cuts[i], *cuts[i + 1:]] for i in range(n)
                       if dom.low[i] < dom.high[i]]
            if not options or 2 * math.prod(cuts) > MAX_BOXES:
                break
            score, cuts = min((worst(c), c) for c in options)
    except (ValueError, OverflowError) as e:
        return submit(_refused(what, f"no proof was found: {e}"), strict)
    if pair:
        p, r, a, b = pair
        fixed = ", ".join(f"{nm} = {show(v)}" for i, (nm, v) in enumerate(zip(dom.names, p))
                          if i != j)
        return submit(_refused(
            what, f"from {input} = {show(p[j])} to {show(r[j])}{' at ' + fixed if fixed else ''} "
                  f"it goes from {show(a)} to {show(b)}",
            {nm: (float(u), float(v)) if u != v else float(u) for nm, u, v in zip(dom.names, p, r)},
            (float(a), float(b))), strict)
    if score[0]:
        return submit(_refused(what, f"not shown with {math.prod(cuts)} boxes, and no "
                                     "counterexample was found: try smaller ranges"), strict)
    certs = [_ec.net_graph_slopes_certificate(
        nodes=nodes, input_low=lo, input_high=hi,
        monotone=[{"output": 0, "input": j,
                   "direction": "increasing" if sign > 0 else "decreasing"}])
        for lo, hi in boxes(cuts)]

    def then(proof, _):
        if proof.ok:
            proof.summary = f"shown in each of {len(certs)} boxes that cover the ranges" \
                if len(certs) > 1 else "shown on the whole ranges at once"
    return submit(Proof(what, certs, value=len(certs), then=then), strict)


def error_rate(wrong, truth=None, *, below=None, confidence=0.95, strict: bool = True) -> Proof:
    """An upper limit of how often a model is wrong, from test data, at a confidence.

    ``wrong``: for each test item, whether the answer was wrong (True or 1); or give the answers of
    the model, and the right ones as ``truth``. ``below``: the limit to prove; without it, the best
    one that the data show. The proof's ``value`` is the limit.

    The items must be a fair sample of the data in service, not used for training. Englib cannot
    check this: the report lists it."""
    if not hasattr(wrong, "__iter__") or isinstance(wrong, (str, bytes)):
        raise TypeError("wrong: a list or a column with True or False for each test item is "
                        f"expected, not {wrong!r}")
    wrong = list(wrong.tolist() if hasattr(wrong, "tolist") else wrong)
    if truth is not None:
        truth = list(truth.tolist() if hasattr(truth, "tolist") else truth)
        if len(truth) != len(wrong):
            raise ValueError(f"{len(wrong)} answers, but {len(truth)} right ones")
        wrong = [a != b for a, b in zip(wrong, truth)]
    if not wrong:
        raise ValueError("there are no test items")
    for v in wrong:
        if isinstance(v, (list, str)) or v not in (0, 1):
            raise ValueError(f"wrong: True or False is expected for each item, not {v!r}; with the "
                             "answers of the model, give the right ones as truth")
    c = written(confidence)
    if not 0 < c < 1:
        raise ValueError("confidence: a number between 0 and 1, such as 0.95")
    limit = None if below is None else written(below)
    cert = _ec.error_rate_bound_certificate(risk=1 - c, outcomes=wrong)
    best = _ec.read_fraction(cert["bound"])
    seen = f"{sum(map(bool, wrong))} errors in {len(wrong)} items"
    claimed = best if limit is None else limit
    what = f"the error rate is at most {show(claimed * 100)} %, at confidence " \
           f"{show(c * 100)} % ({seen})"
    if limit is not None:
        if limit < best:
            p = _refused(what, f"{seen} show at most {show(best * 100)} %: fewer errors, or more "
                               "items, are needed")
            p.value = float(best)
            return submit(p, strict)
        cert = _ec.error_rate_bound_certificate(risk=1 - c, outcomes=wrong, bound=limit)
    return submit(Proof(what, [cert], value=float(claimed)), strict)


def few_tests(tests, *, slopes: dict, low=None, high=None, max_error=None, uncertainty=None,
              domain: dict | None = None, strict: bool = True, **ranges) -> Proof:
    """Prove a claim about reality from a few tests, and from how fast it can change between them.

        englib.few_tests([{"flow": 4, "measured": 2.55, "predicted": 2.93}, …],
                         flow=(2, 10), slopes={"flow": 0.25}, uncertainty=0.2, max_error=1.2)

    ``tests``: for each test, its inputs by name, ``measured``, and ``predicted`` when the claim is
    about a model. The claim: the quantity stays between ``low`` and ``high``, or the error of the
    model is at most ``max_error``, everywhere in the ranges. ``uncertainty``: that of each measured
    value (a test may have its own).

    ``slopes`` is **what you assume about reality**, for each input: the greatest change for one
    unit of the input, up or down; or a pair ``(least, greatest)``, with None for no limit: ``(0,
    None)`` never falls. With ``max_error``, it is the error that changes so. No test can prove it.

    When the tests are too few, ``NotProven`` has ``next_test``: the inputs where a test helps
    most."""
    ranges = {**ranges, **(domain or {})}
    if set(slopes) != set(ranges) or not ranges:
        raise ValueError("slopes: say for each input how fast the quantity can change with it: "
                         f"{', '.join(ranges) or 'no input has a range'}")
    inputs = []
    for name, (a, b) in ranges.items():
        s = slopes[name]
        if isinstance(s, (tuple, list)):
            least, most = s
        else:
            least, most = -written(s), written(s)
            if most < 0:
                raise ValueError(f"slopes: {name}: one number is the greatest change, up or down; "
                                 "for a direction give a pair (least, greatest)")
        inputs.append({"name": name, "units": "", "low": written(a), "high": written(b), **{
            k: written(v) for k, v in (("minSlope", least), ("maxSlope", most)) if v is not None}})
    data = []
    known = {*ranges, "measured", "predicted", "uncertainty"}
    for i, t in enumerate(tests):
        t = {"uncertainty": uncertainty, **t}
        needed = {*ranges, "measured", "uncertainty"}
        if max_error is not None:
            needed.add("predicted")
        missing = sorted(k for k in needed if t.get(k) is None)
        if missing or not set(t) <= known:
            raise ValueError(f"tests[{i}]: " + (f"{missing[0]} is missing" if missing else
                                                f"{sorted(set(t) - known)[0]!r} is not known"))
        data.append({"at": [written(t[n]) for n in ranges], **{
            k: written(t[k]) for k in ("measured", "predicted", "uncertainty")
            if k in needed}})
    claim = {k: written(v) for k, v in (("low", low), ("high", high), ("max_error", max_error))
             if v is not None}
    if not claim:
        raise ValueError("give low, high or max_error")
    if max_error is not None:
        words = f"the error of the model is at most {show(claim['max_error'])}"
    else:
        words = "the quantity is " + " and ".join(
            f"at {w} {show(claim[k])}" for k, w in (("low", "least"), ("high", "most"))
            if k in claim)
    span = ", ".join(f"{n} from {show(written(a))} to {show(written(b))}"
                     for n, (a, b) in ranges.items())
    what = f"{words}, for {span}, from {len(data)} test{'s' * (len(data) != 1)}"
    try:
        cert = _ec.few_tests_certificate(inputs, data, **claim)
    except _ec.FewTestsNotShown as e:
        point = {n: float(v) for n, v in zip(ranges, e.point)}
        shown = ", ".join(f"{k} = {show(v)}" for k, v in point.items())
        p = _refused(what, f"the tests do not show it. The next test that helps most: {shown}")
        p.failure.next_test = point
        return submit(p, strict)
    except _ec.FewTestsContradiction as e:
        return submit(_refused(what, f"the tests contradict the slopes that you assume: "
                                     f"{e}"), strict)
    return submit(Proof(what, [cert]), strict)


def vnnlib(networks, property, *, cases: int = CASES, strict: bool = True) -> Proof:
    """Prove a property written in VNN-LIB: no input meets the text, which describes what must not
    happen. ``Disproved`` has the input that meets it.

    ``networks``: the path of an ONNX file, or a dictionary of them by the names in the property;
    the checker then reads the files itself, and ``property`` is the path of a file. Or a network of
    plain layers from ``englib.network``; ``property`` is then a path or the text itself. The
    network is taken in exact arithmetic."""
    if isinstance(networks, Network):
        net = _net(networks)
        if not net.layers or net.integers is not None:
            raise ValueError("a network in memory needs plain layers with ReLU: give the ONNX file")
        text = str(property)
        if "(" not in text:
            text = Path(property).read_text()
        what, base = "the VNN-LIB property holds", None

        def make():
            return _ec.vnnlib_proof_certificate(text, net.layers, max_leaves=cases)
    else:
        files = networks.values() if isinstance(networks, dict) else [networks]
        paths = [Path(p).resolve() for p in (*files, property)]
        for p in paths:
            if not p.is_file():
                raise FileNotFoundError(f"there is no file {p}")
        base = paths[-1].parent
        while not all(p.is_relative_to(base) for p in paths):
            base = base.parent
        given = dict(zip(networks, paths)) if isinstance(networks, dict) else paths[0]
        what = f"{paths[-1].name} holds for {', '.join(p.name for p in paths[:-1])}"

        def make():
            return _ec.onnx_vnnlib_proof_certificate(given, paths[-1], folder=base,
                                                     max_leaves=cases)
    try:
        cert = make()
    except (VnnlibCounterexample, _ec.OnnxVnnlibCounterexample) as e:
        x, y = [float(v) for v in e.input], [float(v) for v in e.output]
        return submit(_refused(
            what, f"the input {[show(v) for v in x[:6]]} gives {[show(v) for v in y[:6]]}, which "
                  "the property excludes", {f"X_{i}": v for i, v in enumerate(x)}, y), strict)
    except ValueError as e:
        return submit(_refused(what, f"no proof was found, and no counterexample: {e}"), strict)
    return submit(Proof(what, [cert], base=base), strict)
