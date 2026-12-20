"""``state-machine`` certificates: a machine with integer variables is deterministic, has no
deadlock, and reaches every state.

A machine is a dict, as in the certificates::

    {"states": ["idle", "filling"], "final": [], "initial": "idle",
     "events": ["start", "tick"],
     "variables": [{"name": "level", "low": 0, "high": 100, "initial": 0},
                   {"name": "mode", "values": ["auto", "manual"], "initial": "auto"}],
     "transitions": [{"from": "idle", "event": "start", "to": "filling",
                      "guard": [{"variable": "mode", "low": "auto", "high": "auto"}]},
                     {"from": "filling", "event": "tick", "to": "filling",
                      "guard": [{"variable": "level", "high": 89}],
                      "effect": [{"variable": "level", "const": 10,
                                  "terms": [{"variable": "level", "coefficient": 1}]}]}]}

``state_machine_certificate`` adds the claims and their evidence:

* ``deterministic``: nothing to add (the checker compares the guards of each state and event);
  a machine that is not raises ``NotDeterministic`` with values that enable two transitions;
* ``no-deadlock``: for each state that is not final, a tree that splits the values until each
  piece lies inside the guard of a transition leaving the state; a state where some values
  enable nothing raises ``Deadlock`` with those values;
* ``reachable``: runs to every state, found by a breadth-first search over states and values;
  a state not reached raises ``Unreachable`` (the search stops after ``max_configs``).

With ``strict=False`` nothing is raised: the certificate holds what was found, and the checker
refuses it. Nothing here is trusted: the certificate is checked.
"""

from __future__ import annotations

from collections import deque

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "Deadlock",
    "NotDeterministic",
    "Unreachable",
    "state_machine_certificate",
]


class NotDeterministic(Exception):
    """Two transitions leaving one state on one event can both be enabled: ``values`` does it."""

    def __init__(self, transitions, values, message):
        super().__init__(message)
        self.transitions, self.values = transitions, values


class Deadlock(Exception):
    """In ``state``, the ``values`` enable no transition."""

    def __init__(self, state, values, message):
        super().__init__(message)
        self.state, self.values = state, values


class Unreachable(Exception):
    """No run found reaches the ``states``."""

    def __init__(self, states, message):
        super().__init__(message)
        self.states = states


class _M:
    """The machine with names turned into numbers."""

    def __init__(self, m: dict):
        self.m = m
        self.vars = m.get("variables", [])
        self.vidx = {v["name"]: k for k, v in enumerate(self.vars)}
        self.range = []
        for v in self.vars:
            self.range.append((0, len(v["values"]) - 1) if "values" in v else (v["low"], v["high"]))
        self.init = tuple(self.code(k, v["initial"]) for k, v in enumerate(self.vars))
        self.boxes, self.effects = [], []
        self.leaving: dict = {}
        for i, t in enumerate(m["transitions"]):
            self.leaving.setdefault(t["from"], []).append(i)
        for t in m["transitions"]:
            box = list(self.range)
            for c in t.get("guard", []):
                x = self.vidx[c["variable"]]
                lo, hi = box[x]
                if "low" in c:
                    lo = max(lo, self.code(x, c["low"]))
                if "high" in c:
                    hi = min(hi, self.code(x, c["high"]))
                box[x] = (lo, hi)
            self.boxes.append(box)
            self.effects.append([(self.vidx[a["variable"]], self.code(self.vidx[a["variable"]],
                                                                       a.get("const", 0)),
                                  [(tm["coefficient"], self.vidx[tm["variable"]])
                                   for tm in a.get("terms", [])]) for a in t.get("effect", [])])

    def code(self, x, value):
        v = self.vars[x]
        if isinstance(value, str):
            return v["values"].index(value)
        return int(value)

    def show(self, x, value):
        v = self.vars[x]
        return v["values"][value] if "values" in v and 0 <= value < len(v["values"]) else value

    def text(self, vals):
        return ", ".join(f"{v['name']} = {self.show(k, vals[k])}" for k, v in enumerate(self.vars))

    def enabled(self, t, vals):
        return all(lo <= vals[x] <= hi for x, (lo, hi) in enumerate(self.boxes[t]))

    def apply(self, t, vals):
        out = list(vals)
        for x, k, terms in self.effects[t]:
            out[x] = k + sum(c * vals[y] for c, y in terms)
        return tuple(out)

    def valid(self, vals):
        return all(lo <= vals[x] <= hi for x, (lo, hi) in enumerate(self.range))


def _check_deterministic(M: _M):
    groups: dict = {}
    for i, t in enumerate(M.m["transitions"]):
        groups.setdefault((t["from"], t["event"]), []).append(i)
    for ts in groups.values():
        for a in range(len(ts)):
            for b in range(a):
                i, j = ts[b], ts[a]
                meet = [(max(p[0], q[0], r[0]), min(p[1], q[1], r[1]))
                        for p, q, r in zip(M.boxes[i], M.boxes[j], M.range)]
                if all(lo <= hi for lo, hi in meet):
                    vals = tuple(lo for lo, _ in meet)
                    raise NotDeterministic((i, j), vals, f"transitions {i} and {j} can both be "
                                           f"enabled, for example with {M.text(vals)}")


def _cover(M: _M, s: str, strict: bool):
    ts = M.leaving.get(s, [])

    def build(cell):
        for t in ts:
            if all(b[0] <= c[0] and c[1] <= b[1] for b, c in zip(M.boxes[t], cell)):
                return {"leaf": t}
        meet = [t for t in ts if all(max(b[0], c[0]) <= min(b[1], c[1])
                                     for b, c in zip(M.boxes[t], cell))]
        if not meet:
            vals = tuple(lo for lo, _ in cell)
            if strict:
                raise Deadlock(s, vals, f"deadlock in state {s!r}: no transition is enabled "
                               f"with {M.text(vals)}")
            return {"leaf": ts[0] if ts else 0}
        t = meet[0]
        for x, (b, c) in enumerate(zip(M.boxes[t], cell)):
            if b[0] > c[0]:
                at = b[0] - 1
                break
            if b[1] < c[1]:
                at = b[1]
                break
        lo, hi = cell[x]
        le = list(cell)
        le[x] = (lo, at)
        gt = list(cell)
        gt[x] = (at + 1, hi)
        return {"split": M.vars[x]["name"], "at": M.show(x, at) if "values" in M.vars[x] else at,
                "le": build(le), "gt": build(gt)}

    return build(list(M.range))


def _runs(M: _M, max_configs: int, strict: bool):
    start = (M.m["initial"], M.init)
    back = {start: None}
    first = {M.m["initial"]: start}
    queue = deque([start])
    while queue and len(first) < len(M.m["states"]) and len(back) < max_configs:
        s, vals = queue.popleft()
        for t in M.leaving.get(s, []):
            tr = M.m["transitions"][t]
            if not M.enabled(t, vals):
                continue
            nv = M.apply(t, vals)
            if not M.valid(nv):
                continue
            nxt = (tr["to"], nv)
            if nxt not in back:
                back[nxt] = ((s, vals), t)
                first.setdefault(tr["to"], nxt)
                queue.append(nxt)
    missing = [s for s in M.m["states"] if s not in first]
    if missing and strict:
        raise Unreachable(missing, f"no run found reaches {missing} (searched {len(back)} states "
                          "and values)")
    # the steps needed, parents first
    order: dict = {}
    steps: list = []

    def add(cfg):
        if cfg in order:
            return order[cfg]
        prev = back[cfg]
        parent = None if prev is None else add(prev[0])
        s, vals = cfg
        steps.append({"state": s, "values": [M.show(x, v) for x, v in enumerate(vals)],
                      "parent": parent, "transition": None if prev is None else prev[1]})
        order[cfg] = len(steps) - 1
        return order[cfg]

    for s in M.m["states"]:
        if s in first:
            add(first[s])
    return steps


def state_machine_certificate(machine: dict, claims=("deterministic", "no-deadlock", "reachable"),
                              max_configs: int = 1_000_000, strict: bool = True,
                              name: str | None = None) -> dict:
    """A ``state-machine`` certificate for ``machine`` with the ``claims`` and their evidence.
    Raises ``NotDeterministic``, ``Deadlock`` or ``Unreachable`` when a claim is false (with
    ``strict``, the default)."""
    M = _M(machine)
    cert = {"kind": "state-machine", "claims": list(claims), **machine}
    if "deterministic" in claims and strict:
        _check_deterministic(M)
    if "no-deadlock" in claims:
        final = set(machine.get("final", []))
        cert["noDeadlock"] = [{"state": s, "tree": _cover(M, s, strict)}
                              for s in machine["states"] if s not in final]
    if "reachable" in claims:
        cert["runs"] = _runs(M, max_configs, strict)
    if name:
        cert["name"] = name
    return cert
