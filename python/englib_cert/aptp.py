"""Proofs of other verifiers in the APTP format, turned into ``vnnlib-proof`` certificates.

A verifier that answers ``unsat`` can say how it divided the problem: into the cases of some
neurons (active or inactive), or into smaller boxes of inputs. The *activation pattern tree proof*
(APTP; H. Duong and T. Nguyen, "Generating and Checking DNN Verification Proofs", NeurIPS 2025,
https://roars.dev/pubs/duong2025generating.pdf) is a text format for that, with the syntax of
VNN-LIB::

    (declare-const X_0 Real)
    (declare-const Y_0 Real)
    (declare-const Y_1 Real)
    (declare-pwl N_1 ReLU)
    (declare-pwl N_2 ReLU)
    (assert (>= X_0 -1.0))
    (assert (<= X_0 1.0))
    (assert (<= Y_0 Y_1))
    (assert (or
        (and (< N_1 0))
        (and (>= N_1 0) (< N_2 0))
        (and (>= N_1 0) (>= N_2 0))))

The first assertions repeat the property, one conjunction of conditions on the outputs per file;
the last one lists the leaves of the tree. ``N_i`` is the value before its ReLU of neuron ``i``,
numbered from 1, layer after layer. In a proof by input splitting, each leaf is a box of inputs.

**What such a file does not say** is why a leaf has no counterexample: it holds no bounds and no
multipliers. ``vnnlib_proof_from_aptp`` therefore uses it only to choose the splits, and finds
the multipliers itself, by a linear program at each node. When a leaf is too large for that (the
verifier knew tighter bounds, or left cases to a mixed-integer solver), it is split further.

Nothing in the file is trusted. The property and the network of the certificate are the ones given
beside it, and the Lean checker checks that the cases cover every input: a proof with a missing
leaf or for another network costs time, and never gives a wrong answer.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping, Sequence

from .vnnlib import (_NUMBER, _VARIABLE, VnnlibCase, _dnf, _fail, _sexprs, parse_vnnlib,
                     vnnlib_cases, vnnlib_proof_certificate)

__all__ = [
    "AptpProof",
    "parse_aptp",
    "aptp_regions",
    "vnnlib_proof_from_aptp",
]

_NEURON = re.compile(r"N_([1-9]\d*)\Z")

#: By how much, relative to its size (at least 1), a number of the property may differ in the proof:
#: verifiers print it after a conversion to single precision.
_TOLERANCE = Fraction(1, 10 ** 6)

Interval = tuple  # (low, high), None for no bound


@dataclass(frozen=True)
class AptpProof:
    """An APTP file: the box ``inputs`` (one interval per input), the conditions ``outputs`` on the
    outputs (``VnnlibAtom``, all to hold), and the ``leaves``, each a map from variables
    ``("N", i)`` (neuron ``i``, from 1) and ``("X", i)`` to intervals."""

    n_outputs: int
    inputs: tuple[Interval, ...]
    outputs: tuple
    leaves: tuple[Mapping[tuple[str, int], Interval], ...]


def _meet(a: Interval, b: Interval) -> Interval:
    lows = [v for v in (a[0], b[0]) if v is not None]
    highs = [v for v in (a[1], b[1]) if v is not None]
    return max(lows, default=None), min(highs, default=None)


def _bound(e, decl: dict):
    """A comparison of one input or neuron with a number: ``(variable, interval)``."""
    flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}
    if not isinstance(e, list) or len(e) != 4 or any(isinstance(a, list) for a in e[1:]) \
            or e[1] not in flip:
        _fail(e, "a comparison of a variable with a number is expected")
    op, a, b = e[1:]
    if _NUMBER.match(a):
        op, a, b = flip[op], b, a
    if a not in decl or decl[a][0] == "Y" or not _NUMBER.match(b):
        _fail(e, "a comparison of an input or a neuron with a number is expected")
    v = Fraction(str(b))
    if decl[a][0] == "N" and v != 0:
        _fail(e, "a neuron is compared with 0 only")
    return decl[a], ((None, v) if op in ("<", "<=") else (v, None))


def _leaf(e, decl: dict) -> dict:
    parts = e[2:] if isinstance(e, list) and len(e) > 1 and e[1] == "and" else [e]
    out: dict = {}
    for p in parts:
        k, iv = _bound(p, decl)
        out[k] = _meet(out.get(k, (None, None)), iv)
    return out


def _names(e) -> set:
    return {s for a in e[1:] for s in _names(a)} if isinstance(e, list) else {str(e)}


def parse_aptp(text: str) -> AptpProof:
    """The proof written in ``text`` (APTP, the form described in this module). Only ReLU neurons
    are taken. Raises ``ValueError`` with the line for anything else."""
    decl: dict = {}
    asserts = []
    for e in _sexprs(text):
        if not isinstance(e, list) or len(e) < 3 or isinstance(e[1], list):
            _fail(e, "a command is expected")
        cmd = e[1]
        if cmd in ("declare-const", "declare-pwl"):
            names, typ = e[2:-1], e[-1]
            if not names or any(isinstance(a, list) for a in e[2:]):
                _fail(e, f"{cmd} NAME... TYPE is expected")
            pwl = cmd == "declare-pwl"
            if (typ.lower() != "relu") if pwl else (typ != "Real"):
                _fail(e, "only ReLU neurons are taken" if pwl else "only the type Real is taken")
            for name in names:
                m = (_NEURON if pwl else _VARIABLE).match(name)
                if m is None:
                    _fail(e, "names are X_i and Y_j (Real) and, from 1, N_k (ReLU)")
                decl[str(name)] = ("N", int(m.group(1))) if pwl else (m.group(1), int(m.group(2)))
        elif cmd == "assert" and len(e) == 3:
            asserts.append(e[2])
        else:
            _fail(e, "declare-const, declare-pwl or assert with one formula is expected")
    n, m = (1 + max((i for l, i in decl.values() if l == letter), default=-1) for letter in "XY")
    real = {name: v for name, v in decl.items() if v[0] != "N"}
    box: list = [(None, None)] * n
    outputs: list = []
    leaves = None
    for f in asserts:
        kinds = {decl[s][0] for s in _names(f) if s in decl}
        if "Y" in kinds:
            conj = _dnf(f, real, n, m, 1)
            if len(conj) != 1:
                _fail(f, "one conjunction of conditions on the outputs is expected")
            outputs += conj[0]
        elif isinstance(f, list) and len(f) > 2 and f[1] == "or":
            if leaves is not None:
                _fail(f, "a second list of leaves")
            leaves = [_leaf(a, decl) for a in f[2:]]
        else:
            for k, iv in _leaf(f, decl).items():
                if k[0] == "N":
                    leaves = [{**(leaves or [{}])[0], k: iv}]
                else:
                    box[k[1]] = _meet(box[k[1]], iv)
    return AptpProof(m, tuple(box), tuple(outputs), tuple(leaves or ({},)))


def _near(a: Fraction, b: Fraction) -> bool:
    return abs(a - b) <= _TOLERANCE * max(1, abs(b))


def _matches(proof: AptpProof, case: VnnlibCase) -> bool:
    """Whether ``proof`` is about the disjunct ``case``: the same conditions on the outputs, and
    boxes of inputs that overlap."""
    def same(a, b):
        return all(_near(u, v) for u, v in zip((*a.x_coef, *a.y_coef, a.bound),
                                               (*b.x_coef, *b.y_coef, b.bound)))

    if not (all(any(same(a, b) for b in case.atoms) for a in proof.outputs)
            and all(any(same(a, b) for a in proof.outputs) for b in case.atoms)):
        return False
    return all((hi is None or hi >= l) and (lo is None or lo <= u) for (lo, hi), l, u in
               zip(proof.inputs, case.input_low, case.input_high))


def aptp_regions(proof: AptpProof, layers) -> list[dict]:
    """The leaves of ``proof`` as the ``regions`` of ``relu_proof_certificate`` for the network
    ``layers``: neuron ``N_i`` becomes output ``j`` of the affine map of its layer."""
    neurons = [(2 * ell + 1, j) for ell, (_, bias) in enumerate(layers[:-1])
               for j in range(len(bias))]
    out = []
    for leaf in proof.leaves:
        region = {}
        for (letter, i), iv in leaf.items():
            if letter == "N" and i > len(neurons):
                raise ValueError(f"APTP: the neuron N_{i} is not in the network, which has "
                                 f"{len(neurons)} hidden neurons")
            region[neurons[i - 1] if letter == "N" else (0, i)] = iv
        out.append(region)
    return out


def vnnlib_proof_from_aptp(text: str, layers, proofs: Sequence[str], **options) -> dict:
    """A ``vnnlib-proof`` certificate of the VNN-LIB query ``text`` for the dense ReLU network
    ``layers``, with the splits of ``proofs``, the texts of the APTP files that a verifier wrote
    for it (usually one per disjunct).

    Each file is used for the disjuncts with its conditions on the outputs. A disjunct without
    a file (verifiers write none for those they prove without a split) is searched as
    ``vnnlib_proof_certificate`` does, and ``options`` are passed to that function, which says what
    is raised. Raises ``ValueError`` when a file fits no disjunct: it is about another
    property, or states the outputs that are wanted instead of those that are not."""
    cases = vnnlib_cases(parse_vnnlib(text))
    regions: dict[int, list] = {}
    for n, source in enumerate(proofs):
        proof = parse_aptp(source)
        if len(proof.inputs) != len(cases[0].input_low if cases else ()) \
                or proof.n_outputs != len(layers[-1][1]):
            raise ValueError(f"APTP proof {n}: {len(proof.inputs)} inputs and {proof.n_outputs} "
                             "outputs, not those of the property and the network")
        found = [i for i, case in enumerate(cases) if _matches(proof, case)]
        if not found:
            raise ValueError(f"APTP proof {n}: no disjunct of the property has its conditions "
                             "on the outputs")
        for i in found:
            regions.setdefault(i, []).extend(aptp_regions(proof, layers))
    return vnnlib_proof_certificate(text, layers, regions=regions, **options)
