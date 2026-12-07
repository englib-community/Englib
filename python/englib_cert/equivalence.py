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


def _number(net):
    """A netlist numbered as ``readNetlist`` does: returns (base, gates as (op, inputs), ffD,
    outs, names). Gates are taken in rounds, each round in listed order."""
    inputs, gates = net["inputs"], net["gates"]
    ffs = net.get("flipFlops", [])
    known = list(inputs) + [f["q"] for f in ffs]
    num = {s: i for i, s in enumerate(known)}
    order, left = [], list(range(len(gates)))
    while left:
        ready = [k for k in left if all(s in num for s in gates[k]["inputs"])]
        if not ready:
            raise ValueError("combinational loop among " + str([gates[k]["id"] for k in left]))
        for k in ready:
            order.append(k)
            num[gates[k]["output"]] = len(known)
            known.append(gates[k]["output"])
        left = [k for k in left if gates[k]["output"] not in num]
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


def miter(left, right):
    """The miter of two netlists (``right`` already aligned), as in ``Netlist.miter``: (clauses, number of variables,
    names). A clause is a list of (variable, polarity), variables from 0."""
    bl, gl, fl, ol, nl = _number(left)
    br, gr, fr, orr, nr = _number(right)
    size_l = bl + len(gl)
    rvar = lambda i: i if i < br else size_l + (i - br)
    pairs = list(zip(ol + fl, orr + fr))
    top = size_l + len(gr)
    clauses = []
    for k, (op, ins) in enumerate(gl):
        clauses += _gate_clauses(op, ins, bl + k)
    for k, (op, ins) in enumerate(gr):
        clauses += _gate_clauses(op, [rvar(i) for i in ins], rvar(br + k))
    for k, (a, b) in enumerate(pairs):
        clauses += _gate_clauses("xor", [a, rvar(b)], top + k)
    clauses.append([(top + k, True) for k in range(len(pairs))])
    return clauses, top + len(pairs), (bl, nl)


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


def logic_equivalence_certificate(left, right, *, solver=None, source=None) -> dict:
    """A ``logic-equivalence`` certificate for two netlists, given as the ``inputs``,
    ``outputs``, ``gates`` and ``flipFlops`` of ``logic-schematic`` certificates (extra keys are
    dropped). Inputs are matched by name; outputs and flip-flops by name when both use the
    same names, else in order (see ``align``). Runs the SAT solver; raises ``NotEquivalent`` with an example input if the two
    differ."""
    keys = ("inputs", "outputs", "gates", "flipFlops")
    left = {k: left[k] for k in keys if k in left}
    right = {k: right[k] for k in keys if k in right}
    clauses, nvars, (base, names) = miter(left, align(left, right))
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
