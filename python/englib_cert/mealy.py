"""``mealy-equivalence`` certificates: two Mealy machines give the same outputs.

A machine is a dict, as in the certificates::

    {"states": ["locked", "unlocked"], "initial": "locked",
     "transitions": [{"from": "locked", "input": "coin", "to": "unlocked", "output": "unlock"},
                     ...]}

``mealy_machine`` builds one from a table ``{state: {input: (to, output)}}``. A transition not
listed is not allowed.

``mealy_equivalence_certificate`` explores the pairs of states reachable from the pair of
initial states, input by input. If the two machines never disagree, those pairs are the relation
of the certificate (a bisimulation, or for ``claim="conforms"`` a simulation over the inputs the
left machine allows), and the Lean checker verifies one step from each pair. If they disagree,
it raises ``MachinesDiffer`` with the shortest sequence of inputs that shows it. Nothing here is
trusted: the certificate is checked.
"""

from __future__ import annotations

from collections import deque

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "MachinesDiffer",
    "mealy_equivalence_certificate",
    "mealy_machine",
    "mealy_run",
]


class MachinesDiffer(Exception):
    """The two machines differ: ``inputs`` is a shortest sequence of inputs that shows it."""

    def __init__(self, inputs, message):
        super().__init__(message)
        self.inputs = inputs


def mealy_machine(initial: str, table: dict, name: str | None = None) -> dict:
    """A machine from ``{state: {input: (to, output)}}``; the states are those of the table
    and those it moves to, in order of appearance."""
    states: list[str] = []
    for s, row in table.items():
        for st in [s] + [to for to, _ in row.values()]:
            if st not in states:
                states.append(st)
    if initial not in states:
        states.insert(0, initial)
    m = {"states": states, "initial": initial,
         "transitions": [{"from": s, "input": i, "to": to, "output": o}
                         for s, row in table.items() for i, (to, o) in row.items()]}
    if name:
        m["name"] = name
    return m


def _table(m: dict) -> dict:
    t: dict = {}
    for tr in m["transitions"]:
        key = (tr["from"], tr["input"])
        if key in t:
            raise ValueError(f"two transitions from {tr['from']!r} on {tr['input']!r}: the "
                             "machine must be deterministic")
        t[key] = (tr["to"], tr["output"])
    return t


def mealy_run(m: dict, inputs) -> list | None:
    """The outputs of a machine on a sequence of inputs, or ``None`` if one is not allowed."""
    t = _table(m)
    s, out = m["initial"], []
    for i in inputs:
        if (s, i) not in t:
            return None
        s, o = t[(s, i)]
        out.append(o)
    return out


def mealy_equivalence_certificate(left: dict, right: dict, inputs=None, outputs=None,
                                  claim: str = "equivalent", name: str | None = None) -> dict:
    """A ``mealy-equivalence`` certificate that ``left`` and ``right`` give the same outputs on
    every sequence of inputs (``claim="equivalent"``, and both allow the same sequences), or on
    every sequence that ``left`` allows (``claim="conforms"``).

    ``inputs`` and ``outputs`` default to those used by the transitions, in order of appearance.
    Raises ``MachinesDiffer`` with a shortest sequence of inputs if the claim is false. The work
    is linear in the number of pairs of states reached times the number of inputs."""
    if claim not in ("equivalent", "conforms"):
        raise ValueError(f"claim must be 'equivalent' or 'conforms', not {claim!r}")

    def seen_in(key):
        xs: list[str] = []
        for m in (left, right):
            for tr in m["transitions"]:
                if tr[key] not in xs:
                    xs.append(tr[key])
        return xs

    inputs = list(inputs) if inputs is not None else seen_in("input")
    outputs = list(outputs) if outputs is not None else seen_in("output")
    tl, tr = _table(left), _table(right)
    start = (left["initial"], right["initial"])
    back = {start: None}
    queue = deque([start])
    while queue:
        a, b = queue.popleft()
        for i in inputs:
            sl, sr = tl.get((a, i)), tr.get((b, i))
            why = None
            if sl is None and sr is not None and claim == "equivalent":
                why = "only the right machine allows it"
            elif sl is not None and sr is None:
                why = "only the left machine allows it"
            elif sl is not None and sr is not None and sl[1] != sr[1]:
                why = f"the left outputs {sl[1]!r}, the right {sr[1]!r}"
            if why:
                path, cur = [i], (a, b)
                while back[cur] is not None:
                    cur, j = back[cur]
                    path.append(j)
                path.reverse()
                raise MachinesDiffer(path, f"the machines differ: after the inputs {path}, {why}")
            if sl is not None and sr is not None:
                nxt = (sl[0], sr[0])
                if nxt not in back:
                    back[nxt] = ((a, b), i)
                    queue.append(nxt)
    cert = {"kind": "mealy-equivalence", "claim": claim, "inputs": inputs, "outputs": outputs,
            "left": left, "right": right, "relation": [[a, b] for a, b in back]}
    if name:
        cert["name"] = name
    return cert
