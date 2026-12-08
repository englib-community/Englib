"""``logic-property`` certificates: signals of a circuit that are 1 at every clock step after
reset (assertions), and events that can happen (covers).

A property is proved by comparing the circuit, with the property signals as its outputs, to a
circuit whose outputs are always 1 (k-induction with a SAT solver; Englib checks the solver's
LRAT proofs). A cover is shown by an input sequence, found by the SAT solver and checked by
Englib by simulation.
"""

from __future__ import annotations

__all__ = ["logic_property_certificate", "PropertyFails", "CoverNotFound"]

from .equivalence import (NotEquivalent, StepFails, _init_bits, _number, _simulate, _solve,
                          find_cadical, logic_equivalence_certificate, unroll)

#: Clock steps searched for a cover's input sequence when none is given.
COVER_MAX_STEPS = 32


class PropertyFails(Exception):
    """A property is 0 at some clock step after reset; ``steps`` gives the inputs (one dict
    per step)."""

    def __init__(self, steps, message):
        super().__init__(message)
        self.steps = steps


class CoverNotFound(Exception):
    """No input sequence of up to ``COVER_MAX_STEPS`` steps makes the cover's net 1."""


def _keep(netlist):
    keys = ("inputs", "outputs", "gates", "flipFlops")
    return {k: netlist[k] for k in keys if k in netlist}


def _constant(netlist, m, op):
    """A circuit with the same inputs and ``m`` outputs that are all one gate ``op``."""
    return {"inputs": list(netlist["inputs"]), "outputs": ["_const"] * m,
            "gates": [{"id": "_const", "type": op, "inputs": [], "output": "_const"}]}


def _cover_steps(netlist, net, solver):
    """The shortest input sequence after reset that makes ``net`` 1 (one string per step)."""
    left = dict(netlist, outputs=[net])
    right = _constant(netlist, 1, "zero")
    reset = (_init_bits(left, "netlist"), [])
    n_in = len(netlist["inputs"])
    num = _number(left)
    for k in range(1, COVER_MAX_STEPS + 1):
        res, model = _solve(*unroll(left, right, k, reset, (), range(k))[:2], solver)
        if res != "sat":
            continue
        xs = [[(t * n_in + i) in model for i in range(n_in)] for t in range(k)]
        state, out = reset[0], []
        for x in xs:                       # cut at the first step where the net is 1
            vals, state = _simulate(num, state, x)
            out.append("".join("1" if b else "0" for b in x))
            if vals[num[4].index(net)]:
                return out
    raise CoverNotFound(f"cover {net}: no input sequence of up to {COVER_MAX_STEPS} clock steps "
                        "after reset makes it 1")


def logic_property_certificate(netlist, properties=(), *, covers=(), depth="auto", max_depth=8,
                               invariant=None, solver=None, source=None) -> dict:
    """A ``logic-property`` certificate.

    ``netlist``: the ``inputs``, ``outputs``, ``gates`` and ``flipFlops`` of a
    ``logic-schematic`` certificate; every flip-flop needs ``init`` (its value after reset).
    ``properties``: the nets that must be 1 at every clock step after reset. ``covers``: nets
    that must be able to become 1; each is a net name (the SAT solver finds the inputs) or a
    pair (net, list of input strings). ``depth`` and ``invariant``: as for
    ``logic_equivalence_certificate``.

    Raises ``PropertyFails`` (with the inputs) if a property can be 0, ``StepFails`` if
    k-induction does not close, ``CoverNotFound`` if a cover cannot be reached."""
    netlist = _keep(netlist)
    solver = solver or find_cadical()
    cert = {"kind": "logic-property"}
    if source is not None:
        cert["source"] = source
    cert["netlist"] = netlist
    if properties:
        left = dict(netlist, outputs=list(properties))
        right = _constant(netlist, len(properties), "one")
        try:
            eq = logic_equivalence_certificate(left, right, depth=depth, max_depth=max_depth,
                                               solver=solver, invariant=invariant)
        except NotEquivalent as e:
            raise PropertyFails(e.args[0] if e.args else None,
                                "a property can be 0 after reset: " + str(e)) from e
        cert["properties"] = list(properties)
        cert.update(depth=eq["depth"], proof=eq["proof"], stepProof=eq["stepProof"])
        if "invariant" in eq:
            if any(lit["side"] != "left" for cl in eq["invariant"] for lit in cl):
                raise StepFails("the invariant found uses the constant circuit")
            cert["invariant"] = [[{"net": lit["net"], "value": lit["value"]} for lit in cl]
                                 for cl in eq["invariant"]]
    out = []
    for cv in covers:
        net, steps = (cv, None) if isinstance(cv, str) else cv
        out.append({"net": net, "steps": steps or _cover_steps(netlist, net, solver)})
    if out:
        cert["covers"] = out
    return cert
