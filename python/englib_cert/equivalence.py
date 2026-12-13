"""``logic-equivalence`` certificates: two netlists do the same, proved by a SAT solver.

The producer builds the *miter* of the two netlists (a formula that has a solution exactly when
some input makes the outputs differ), runs a SAT solver that writes an LRAT proof (CaDiCaL, which
comes with every Lean toolchain), and puts the proof in the certificate. The Lean checker builds
the same formula itself and checks the proof with Lean's verified LRAT checker: the solver is
never trusted.

If the netlists differ, there is no proof: ``logic_equivalence_certificate`` raises
``NotEquivalent`` with an input where they differ.

The formula must be built exactly as in ``Englib/Electronics/Equivalence.lean`` (same variables,
same clauses, same order), since the proof refers to clauses by number.
"""

from __future__ import annotations

import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "NotEquivalent",
    "StepFails",
    "logic_equivalence_certificate",
    "logic_miter",
]


class NotEquivalent(Exception):
    """The two netlists differ: ``inputs`` and ``state`` give an example."""

    def __init__(self, inputs, state, message):
        super().__init__(message)
        self.inputs, self.state = inputs, state


def _eval(op, a):
    """A gate's output, as in ``Netlist.Op.eval``."""
    g = lambda i: a[i] if i < len(a) else False
    return {"and": lambda: all(a), "or": lambda: any(a), "nand": lambda: not all(a),
            "nor": lambda: not any(a), "xor": lambda: sum(a) % 2 == 1,
            "xnor": lambda: sum(a) % 2 == 0, "not": lambda: not g(0), "buf": lambda: g(0),
            "mux": lambda: g(1) if g(2) else g(0), "zero": lambda: False,
            "one": lambda: True}[op]()


class StepFails(Exception):
    """k-induction did not close at this depth: the step proof was not found. The circuits may
    still agree after reset (states never reached can cause this); try a larger depth."""


def _number(net):
    """A netlist numbered as ``readNetlist`` does: returns (base, gates as (op, inputs), ffD,
    outs, names). Gates are sorted by depth, then by their listed order."""
    inputs, gates = net["inputs"], net["gates"]
    ffs = net.get("flipFlops", [])
    gate_of = {g["output"]: k for k, g in enumerate(gates)}
    readers = [[] for _ in gates]
    waiting = [0] * len(gates)
    for k, g in enumerate(gates):
        for s in g["inputs"]:
            if s in gate_of:
                readers[gate_of[s]].append(k)
                waiting[k] += 1
    depth = [1] * len(gates)
    queue = [k for k in range(len(gates)) if waiting[k] == 0]
    for k in queue:                                   # grows while it is read
        for r in readers[k]:
            depth[r] = max(depth[r], depth[k] + 1)
            waiting[r] -= 1
            if waiting[r] == 0:
                queue.append(r)
    if len(queue) < len(gates):
        raise ValueError("combinational loop among " +
                         str([gates[k]["id"] for k in range(len(gates)) if waiting[k]]))
    order = sorted(range(len(gates)), key=lambda k: (depth[k], k))
    known = list(inputs) + [f["q"] for f in ffs]
    num = {s: i for i, s in enumerate(known)}
    for k in order:
        num[gates[k]["output"]] = len(known)
        known.append(gates[k]["output"])
    idx = lambda s: num.get(s, len(known))
    gs = [(gates[k]["type"], [idx(s) for s in gates[k]["inputs"]]) for k in order]
    return (len(inputs) + len(ffs), gs, [idx(f["d"]) for f in ffs],
            [idx(s) for s in net["outputs"]], known)


def _gate_clauses(op, xs, y):
    """As ``Netlist.gateClauses``: k + 1 clauses for AND, NAND, OR, NOR; else one per row of
    the table (first input slowest)."""
    if op in ("and", "nand"):
        p = op == "and"
        return [[(x, False) for x in xs] + [(y, p)]] + [[(y, not p), (x, True)] for x in xs]
    if op in ("or", "nor"):
        p = op == "or"
        return [[(y, not p)] + [(x, True) for x in xs]] + [[(x, False), (y, p)] for x in xs]
    out = []
    for a in itertools.product((False, True), repeat=len(xs)):
        out.append([(x, not b) for x, b in zip(xs, a)] + [(y, _eval(op, list(a)))])
    return out


def _table(op, xs, y):
    """As ``Netlist.tableClauses``: one clause per row (first input slowest)."""
    return [[(x, not b) for x, b in zip(xs, a)] + [(y, _eval(op, list(a)))]
            for a in itertools.product((False, True), repeat=len(xs))]


def _chain(op, y, acc, rest, f):
    """As ``Netlist.chain``: 2-input XORs through helper variables f, f + 1, ..."""
    out = []
    while len(rest) > 1:
        out += _table("xor", [acc, rest[0]], f)
        acc, rest, f = f, rest[1:], f + 1
    return out + _table(op, [acc] + rest, y)


def _enc_gates(trips, f):
    """As ``Netlist.encGates``: (clauses, first free variable after the helpers)."""
    out = []
    for op, xs, y in trips:
        if op in ("xor", "xnor") and len(xs) >= 3:
            out += _chain(op, y, xs[0], xs[1:], f)
            f += len(xs) - 2
        else:
            out += _gate_clauses(op, xs, y)
    return out, f


def miter(left, right):
    """The miter of two netlists (``right`` already aligned), as in ``Netlist.miter``: (clauses, number of variables,
    names). A clause is a list of (variable, polarity), variables from 0."""
    return miter_numbered(_number(left), _number(right))


def miter_numbered(numl, numr):
    """``miter`` for netlists already numbered as Lean numbers them: each a tuple (base, gates
    as (op, inputs), ffD, outs, names)."""
    bl, gl, fl, ol, nl = numl
    br, gr, fr, orr, nr = numr
    size_l = bl + len(gl)
    rvar = lambda i: i if i < br else size_l + (i - br)
    pairs = list(zip(ol + fl, orr + fr))
    top = size_l + len(gr)
    trips = [(op, ins, bl + k) for k, (op, ins) in enumerate(gl)]
    trips += [(op, [rvar(i) for i in ins], rvar(br + k)) for k, (op, ins) in enumerate(gr)]
    clauses, nvars = _enc_gates(trips, top + len(pairs))
    for k, (a, b) in enumerate(pairs):
        clauses += _table("xor", [a, rvar(b)], top + k)
    clauses.append([(top + k, True) for k in range(len(pairs))])
    return clauses, nvars, (bl, nl)


def align(left, right):
    """The right netlist with its inputs, outputs and flip-flops in the left one's order, as
    ``Cert.alignNetlist`` does: inputs by name (they must have the same names); outputs by
    name if both have the same output names, else in their order; flip-flops by ``id`` if both
    have the same ids, else in their order."""
    if sorted(left["inputs"]) != sorted(right["inputs"]) or \
            len(set(left["inputs"])) != len(left["inputs"]):
        raise ValueError("the two netlists must have the same inputs (by name)")
    right = dict(right)
    right["inputs"] = list(left["inputs"])
    if sorted(left["outputs"]) == sorted(right["outputs"]):
        right["outputs"] = list(left["outputs"])
    lf, rf = left.get("flipFlops", []), right.get("flipFlops", [])
    lid, rid = [f["id"] for f in lf], [f["id"] for f in rf]
    if rf and sorted(lid) == sorted(rid) and len(set(rid)) == len(rid):
        by = {f["id"]: f for f in rf}
        right["flipFlops"] = [by[i] for i in lid]
    return right


def _nv(net, a, g, t, i):
    """As ``Circuit.nv``: the variable of net ``i`` at step ``t``."""
    base, gates, ffd, _, _, n_in = net
    if i < n_in:
        return t * n_in + i
    if i < base:
        if t == 0:
            return a + (i - n_in)
        return _nv(net, a, g, t - 1, ffd[i - n_in])
    return g + t * len(gates) + (i - base)


def unroll(left, right, n, reset=None, assume=(), goal=(), inv=()):
    """The formula for ``n`` clock steps, as ``Netlist.unrollCNF``: (clauses, number of
    variables). ``reset``: (left bits, right bits) or None. ``inv``: invariant clauses, each a
    list of (side, net number, value), side False for left."""
    nets = []
    for net in (left, right):
        b, gs, fd, outs, names = _number(net)
        nets.append((b, gs, fd, outs, names, len(net["inputs"])))
    L, R = nets
    n_in = L[5]
    a_l, a_r = n * n_in, n * n_in + len(left.get("flipFlops", []))
    g_l = a_r + len(right.get("flipFlops", []))
    g_r = g_l + n * len(L[1])
    top = g_r + n * len(R[1])
    out_pairs = lambda t: [(_nv(L, a_l, g_l, t, x), _nv(R, a_r, g_r, t, y))
                           for x, y in zip(L[3], R[3])]
    gp = [p for t in goal for p in out_pairs(t)]
    inv_var = lambda t, l: (_nv(R, a_r, g_r, t, l[1]) if l[0] else _nv(L, a_l, g_l, t, l[1]))
    inv_lits = lambda t, c: [(inv_var(t, l), l[2]) for l in c]
    bl = [inv_lits(t, c) for t in goal for c in inv]
    bbase = top + len(gp)
    trips = []
    for net, a, g in ((L, a_l, g_l), (R, a_r, g_r)):
        for t in range(n):
            for k, (op, ins) in enumerate(net[1]):
                trips.append((op, [_nv(net, a, g, t, i) for i in ins],
                              _nv(net, a, g, t, net[0] + k)))
    clauses, nvars = _enc_gates(trips, bbase + len(bl))
    if reset is not None:
        clauses += [[(a_l + j, b)] for j, b in enumerate(reset[0])]
        clauses += [[(a_r + j, b)] for j, b in enumerate(reset[1])]
    for t in assume:
        for x, y in out_pairs(t):
            clauses += [[(x, False), (y, True)], [(x, True), (y, False)]]
    for t in assume:
        clauses += [inv_lits(t, c) for c in inv]
    for q, (x, y) in enumerate(gp):
        clauses += _table("xor", [x, y], top + q)
    for r, lits in enumerate(bl):
        clauses += [[(bbase + r, False), (v, not b)] for v, b in lits]
    clauses.append([(top + q, True) for q in range(len(gp))] +
                   [(bbase + r, True) for r in range(len(bl))])
    return clauses, nvars, inv_var


def _solve(clauses, nvars, solver):
    """Run the solver: ("unsat", proof text) or ("sat", set of true variables, from 0)."""
    with tempfile.TemporaryDirectory() as tmp:
        cnf, lrat = Path(tmp) / "f.cnf", Path(tmp) / "f.lrat"
        with cnf.open("w") as fh:
            fh.write(f"p cnf {nvars} {len(clauses)}\n")
            for c in clauses:
                fh.write(" ".join(str(v + 1 if p else -(v + 1)) for v, p in c) + " 0\n")
        run = subprocess.run([solver, "--lrat", "--binary=false", "-q", str(cnf), str(lrat)],
                             capture_output=True, text=True)
        if run.returncode == 10:
            model = set()
            for line in run.stdout.splitlines():
                if line.startswith("v"):
                    model.update(int(t) - 1 for t in line.split()[1:] if int(t) > 0)
            return "sat", model
        if run.returncode != 20:
            raise RuntimeError(f"the solver failed: {run.stderr or run.stdout}")
        return "unsat", lrat.read_text()


def _init_bits(net, what):
    bits = []
    for f in net.get("flipFlops", []):
        if f.get("init") not in (0, 1):
            raise ValueError(f"{what}, flip-flop {f['id']}: give its value after reset (init)")
        bits.append(f["init"] == 1)
    return bits


def find_cadical():
    """The CaDiCaL solver: on the PATH, else the one that comes with the Lean toolchain."""
    found = shutil.which("cadical")
    if found:
        return found
    lean = shutil.which("lean")
    if lean:
        prefix = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True)
        cand = Path(prefix.stdout.strip()) / "bin" / "cadical"
        if cand.exists():
            return str(cand)
    raise FileNotFoundError("CaDiCaL not found: install it, or Lean (elan), which brings it")


def logic_equivalence_certificate(left, right, *, depth=None, max_depth=8, solver=None,
                                  source=None, invariant=None) -> dict:
    """A ``logic-equivalence`` certificate for two netlists, given as the ``inputs``,
    ``outputs``, ``gates`` and ``flipFlops`` of ``logic-schematic`` certificates (extra keys are
    dropped). Inputs are matched by name; outputs and flip-flops by name when both use the
    same names, else in order (see ``align``).

    With ``depth`` (a number k, or ``"auto"`` to try 1, 2, … up to ``max_depth``), the claim is
    the one after reset: started from the ``init`` of their flip-flops, the two give the same
    outputs at every clock step. Raises ``NotEquivalent`` (with an input sequence) if they
    differ within k steps, ``StepFails`` if k-induction does not close.

    ``invariant``: a dict of options for ``find_invariant`` (``{}`` for the defaults), to
    strengthen k-induction with an invariant when states that are never reached break the
    step. The invariant is written into the certificate and proved by the checker. Runs the SAT solver; raises ``NotEquivalent`` with an example input if the two
    differ."""
    keys = ("inputs", "outputs", "gates", "flipFlops")
    left = {k: left[k] for k in keys if k in left}
    right = {k: right[k] for k in keys if k in right}
    right = align(left, right)
    if depth is not None:
        return _sequential(left, right, depth, max_depth, solver or find_cadical(), source,
                           invariant)
    clauses, nvars, (base, names) = miter(left, right)
    solver = solver or find_cadical()
    with tempfile.TemporaryDirectory() as tmp:
        cnf, lrat = Path(tmp) / "miter.cnf", Path(tmp) / "miter.lrat"
        with cnf.open("w") as fh:
            fh.write(f"p cnf {nvars} {len(clauses)}\n")
            for c in clauses:
                fh.write(" ".join(str(v + 1 if p else -(v + 1)) for v, p in c) + " 0\n")
        run = subprocess.run([solver, "--lrat", "--binary=false", "-q", str(cnf), str(lrat)],
                             capture_output=True, text=True)
        if run.returncode == 10:                         # satisfiable: they differ
            model = set()
            for line in run.stdout.splitlines():
                if line.startswith("v"):
                    model.update(int(t) for t in line.split()[1:] if int(t) > 0)
            bits = [(i + 1) in model for i in range(base)]
            n_in = len(left["inputs"])
            ins = dict(zip(left["inputs"], bits[:n_in]))
            st = bits[n_in:]
            raise NotEquivalent(ins, st, f"the netlists differ, for example for the inputs "
                                f"{ins}" + (f" and the state {st}" if st else ""))
        if run.returncode != 20:
            raise RuntimeError(f"the solver failed: {run.stderr or run.stdout}")
        proof = lrat.read_text()
    cert = {"kind": "logic-equivalence"}
    if source is not None:
        cert["source"] = source
    cert.update(left=left, right=right, proof=proof)
    return cert


def _sequential(left, right, depth, max_depth, solver, source, invariant=None):
    reset = (_init_bits(left, "left"), _init_bits(right, "right"))
    n_in = len(left["inputs"])
    ks = range(1, max_depth + 1) if depth == "auto" else [depth]
    if invariant is not None:
        return _with_invariant(left, right, ks[0], reset, solver, source, invariant)
    for k in ks:
        res, base = _solve(*unroll(left, right, k, reset, (), range(k))[:2], solver)
        if res == "sat":
            steps = [{nm: (t * n_in + i) in base for i, nm in enumerate(left["inputs"])}
                     for t in range(k)]
            raise NotEquivalent(steps, reset, "the outputs differ after reset, for example "
                                f"with the inputs {steps} (one dict per clock step)")
        res, step = _solve(*unroll(left, right, k + 1, None, range(k), [k])[:2], solver)
        if res == "unsat":
            cert = {"kind": "logic-equivalence"}
            if source is not None:
                cert["source"] = source
            cert.update(left=left, right=right, proof=base, depth=k, stepProof=step)
            return cert
    raise StepFails(f"k-induction did not close up to depth {ks[-1]}: the outputs agree for "
                    f"{ks[-1]} steps after reset, but states never reached may break the step")


# ---------------------------------------------------------------------------------------------
# Invariants (producer side, untrusted: the checker proves whatever is found)


def _simulate(num, state, x):
    """Net values of a numbered netlist for inputs ``x`` and state ``state``: (values, next
    state)."""
    base, gates, ffd = num[0], num[1], num[2]
    vals = list(x) + list(state) + [False] * len(gates)
    for k, (op, ins) in enumerate(gates):
        vals[base + k] = _eval(op, [vals[i] for i in ins])
    return vals, [vals[i] for i in ffd]


def find_invariant(left, right, k, reset, *, solver, runs=16, steps=64, width=2, seed=0,
                   max_rounds=200):
    """Look for an invariant that makes k-induction work, by the Houdini method.

    1. Simulate both netlists from reset with random inputs (``runs`` runs of ``steps`` steps).
    2. Candidates that held in every state seen: constant nets; nets equal or opposite to
       another net (signal correspondence); clauses of up to ``width`` flip-flop outputs.
    3. Ask the solver for the base and the step with these candidates; drop the candidates
       that a counterexample breaks; repeat until both are proved.

    Returns the invariant (list of clauses of (side, net number, value)), or None if the outputs
    themselves break. These are heuristics: the checker proves the result."""
    import random
    nums = (_number(left), _number(right))
    n_in = len(left["inputs"])
    rng = random.Random(seed)
    masks = ({}, {})
    bit = 0
    for _ in range(runs):
        st = [list(reset[0]), list(reset[1])]
        for _ in range(steps):
            x = [rng.random() < 0.5 for _ in range(n_in)]
            for side in (0, 1):
                vals, st[side] = _simulate(nums[side], st[side], x)
                for i, v in enumerate(vals):
                    if i >= n_in and v:
                        masks[side][i] = masks[side].get(i, 0) | (1 << bit)
            bit += 1
    full = (1 << bit) - 1
    cands = []
    groups = {}
    for side in (0, 1):
        size = nums[side][0] + len(nums[side][1])
        for i in range(n_in, size):
            m = masks[side].get(i, 0)
            key, pol = (m, True) if not m & 1 else (full ^ m, False)
            groups.setdefault(key, []).append((side == 1, i, pol))
    for key, members in groups.items():
        if key == 0:                                   # constant nets
            cands += [[(sd, i, not pol)] for sd, i, pol in members]
            continue
        (sa, a, pa) = members[0]
        for (sb, b, pb) in members[1:]:
            same = pa == pb
            cands += [[(sa, a, False), (sb, b, same)], [(sa, a, True), (sb, b, not same)]]
    if width >= 2:
        lits = []
        for side in (0, 1):
            nff = len(nums[side][2])
            for j in range(nff):
                i = n_in + j
                m = masks[side].get(i, 0)
                lits += [((side == 1, i, True), m), ((side == 1, i, False), full ^ m)]
        for w in range(2, width + 1):
            for combo in itertools.combinations(range(len(lits)), w):
                nets = {(lits[c][0][0], lits[c][0][1]) for c in combo}
                if len(nets) < w:
                    continue
                m = 0
                for c in combo:
                    m |= lits[c][1]
                if m == full:
                    cands.append([lits[c][0] for c in combo])

    def broken(model, inv_var, t, cands):
        return [c for c in cands if not any((inv_var(t, l) in model) == l[2] for l in c)]

    for _ in range(max_rounds):
        clauses, nv, inv_var = unroll(left, right, k, reset, (), range(k), cands)
        res, model = _solve(clauses, nv, solver)
        if res == "sat":
            bad = [c for t in range(k) for c in broken(model, inv_var, t, cands)]
            if not bad:
                return None
            cands = [c for c in cands if c not in bad]
            continue
        clauses, nv, inv_var = unroll(left, right, k + 1, None, range(k), [k], cands)
        res, model = _solve(clauses, nv, solver)
        if res == "unsat":
            return cands
        bad = broken(model, inv_var, k, cands)
        if not bad:
            return None
        cands = [c for c in cands if c not in bad]
    return None


def _with_invariant(left, right, k, reset, solver, source, options):
    """k-induction with an invariant found by ``find_invariant``."""
    inv = find_invariant(left, right, k, reset, solver=solver, **options)
    if inv is None:
        res, base = _solve(*unroll(left, right, k, reset, (), range(k))[:2], solver)
        if res == "sat":
            raise NotEquivalent(None, reset, "the outputs differ within "
                                f"{k} clock steps after reset")
        raise StepFails("no invariant found that makes the step work")
    base = _solve(*unroll(left, right, k, reset, (), range(k), inv)[:2], solver)[1]
    step = _solve(*unroll(left, right, k + 1, None, range(k), [k], inv)[:2], solver)[1]
    names = (_number(left)[4], _number(right)[4])
    inv_json = [[{"side": "right" if sd else "left", "net": names[int(sd)][i],
                  "value": int(v)} for sd, i, v in c] for c in inv]
    cert = {"kind": "logic-equivalence"}
    if source is not None:
        cert["source"] = source
    cert.update(left=left, right=right, proof=base, depth=k, stepProof=step, invariant=inv_json)
    return cert


#: The miter of two circuits, under the name the package exports.
logic_miter = miter
