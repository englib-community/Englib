"""``assurance-case`` certificates: an argument in the Goal Structuring Notation (GSN Community
Standard, Version 3, SCSC-141C, May 2021) whose links are those the standard permits, where no
goal supports itself, and where every line of the argument ends at evidence that passes.

An argument is a list of elements, as in the certificates::

    [{"id": "G1", "type": "goal", "text": "The controller meets its specification",
      "supportedBy": ["S1"], "inContextOf": ["C1"]},
     {"id": "C1", "type": "context", "text": "Specification TC-1"},
     {"id": "S1", "type": "strategy", "text": "Argument over each property",
      "supportedBy": ["G2"]},
     {"id": "G2", "type": "goal", "text": "The controller never deadlocks",
      "supportedBy": ["Sn1"]},
     {"id": "Sn1", "type": "solution", "text": "Deadlock check",
      "evidence": [{"method": "certificate", "ref": "valid_state_machine_tank.json"}]}]

``assurance_case_certificate`` checks the structure as the Lean checker does (it does not check
the certificates a solution points to) and raises ``ArgumentError`` on a link GSN does not
permit or a circle of SupportedBy links, ``ArgumentGap`` on a goal or strategy supported by
nothing or a solution without passing evidence; with ``strict=False`` it writes the certificate
anyway (for a refusal to show).
"""

from __future__ import annotations

__all__ = [
    "GSN_ELEMENTS",
    "ArgumentError",
    "ArgumentGap",
    "assurance_case_certificate",
]

#: The six core elements of GSN (clause 1:2.1.1).
GSN_ELEMENTS = ("goal", "strategy", "solution", "context", "assumption", "justification")

#: The SupportedBy links GSN permits (Table 1:2-2): goal to goal, strategy or solution, and
#: strategy to goal.
_SUPPORTS = {("goal", "goal"), ("goal", "strategy"), ("goal", "solution"), ("strategy", "goal")}
#: The InContextOf links GSN permits (Table 1:2-2).
_IN_CONTEXT = {(a, b) for a in ("goal", "strategy")
               for b in ("context", "assumption", "justification")}
_METHODS = ("certificate", "test", "analysis", "inspection", "demonstration")


class ArgumentError(ValueError):
    """A link GSN does not permit, an unknown element, or a circle of SupportedBy links."""


class ArgumentGap(ValueError):
    """A goal or strategy supported by nothing, or a solution without passing evidence."""


def _passes(e) -> bool:
    """Whether a solution has passing evidence (certificates count: the checker checks them)."""
    ok = False
    for v in e.get("evidence") or []:
        if v["method"] not in _METHODS:
            raise ArgumentError(f"{e['id']}: {v['method']!r} is not a method of evidence")
        if v.get("status") == "failed":
            raise ArgumentError(f"{e['id']}: its {v['method']} {v['ref']} failed")
        ok |= v["method"] == "certificate" or v.get("status") == "passed"
    return ok


def _check(elements) -> None:
    """The checks of the Lean checker on the structure, raising at the first problem."""
    kind = {}
    for e in elements:
        if e["id"] in kind:
            raise ArgumentError(f"the id {e['id']!r} is used twice")
        if e["type"] not in GSN_ELEMENTS:
            raise ArgumentError(f"{e['id']}: {e['type']!r} is not a GSN element")
        kind[e["id"]] = e["type"]
    for e in elements:
        for key, allowed in (("supportedBy", _SUPPORTS), ("inContextOf", _IN_CONTEXT)):
            for r in e.get(key) or []:
                if r not in kind:
                    raise ArgumentError(f"{e['id']}: there is no element {r!r}")
                if (e["type"], kind[r]) not in allowed:
                    raise ArgumentError(f"{e['id']} {key} {r}: GSN does not permit "
                                        f"{e['type']} to {kind[r]} (Table 1:2-2)")
        if e.get("undeveloped") and e["type"] not in ("goal", "strategy"):
            raise ArgumentError(f"{e['id']}: only a goal or a strategy can be undeveloped")
        if e.get("undeveloped") and e.get("supportedBy"):
            raise ArgumentError(f"{e['id']}: it is marked undeveloped but is supported")
        if e.get("evidence") and e["type"] != "solution":
            raise ArgumentError(f"{e['id']}: only a solution refers to evidence")
    # a circle of SupportedBy links (depth-first, without recursion)
    sup = {e["id"]: list(e.get("supportedBy") or []) for e in elements}
    state = dict.fromkeys(sup, 0)          # 0 new, 1 on the path, 2 done
    for root in sup:
        if state[root]:
            continue
        path, stack = [root], [iter(sup[root])]
        state[root] = 1
        while stack:
            nxt = next(stack[-1], None)
            if nxt is None:
                state[path.pop()] = 2
                stack.pop()
            elif state[nxt] == 1:
                cyc = path[path.index(nxt):] + [nxt]
                raise ArgumentError(" → ".join(cyc) + ": a goal supports itself (clause 1:2.2.2)")
            elif state[nxt] == 0:
                state[nxt] = 1
                path.append(nxt)
                stack.append(iter(sup[nxt]))
    gaps = []
    for e in elements:
        if e["type"] in ("goal", "strategy") and not e.get("supportedBy"):
            why = "undeveloped" if e.get("undeveloped") else "supported by nothing"
            gaps.append(f"{e['id']} ({why})")
        if e["type"] == "solution" and not _passes(e):
            gaps.append(f"{e['id']} (no passing evidence)")
    if gaps:
        raise ArgumentGap("not yet supported by passing evidence: " + "; ".join(gaps))


def assurance_case_certificate(elements, *, name=None, strict=True) -> dict:
    """An ``assurance-case`` certificate. Each element is a dict with ``id``, ``type`` (one of
    ``GSN_ELEMENTS``), ``text`` and, if any, ``supportedBy`` and ``inContextOf`` (lists of
    ids), ``undeveloped`` (a goal or strategy) and, for a solution, ``evidence``: dicts with
    ``method`` (``certificate``, ``test``, ``analysis``, ``inspection``, ``demonstration``),
    ``ref`` (for a certificate, its file, relative to the file the case is written to) and,
    except for certificates, ``status`` (``passed``, ``failed``, ``open``)."""
    keys = ("id", "type", "text", "supportedBy", "inContextOf", "undeveloped", "evidence")
    out = []
    for e in elements:
        d = {k: e[k] for k in keys if e.get(k) is not None}
        for k in ("supportedBy", "inContextOf"):
            if k in d:
                d[k] = list(d[k])
        if "evidence" in d:
            d["evidence"] = [dict(v) for v in d["evidence"]]
        out.append(d)
    if strict:
        _check(out)
    c = {"kind": "assurance-case"}
    if name is not None:
        c["name"] = name
    c["elements"] = out
    return c
