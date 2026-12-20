"""Producers of ``cfg-lr1`` certificates: the LR(1) automaton of a context-free grammar, whose
lack of conflicts proves the grammar unambiguous.

``lr1_automaton`` builds the LALR(1) automaton (states merged by their items without lookaheads,
as Yacc and Bison do) or the canonical LR(1) one; ``lr1_conflicts`` lists its conflicts, and
``cfg_lr1_certificate`` writes the certificate (by default LALR(1), and canonical LR(1) when
LALR(1) has conflicts). The grammar is a dict as in ``englib_cert.grammar``. Nothing here is
trusted: the checker verifies the closure and transitions of every item and builds the parsing
table itself.
"""

from __future__ import annotations

from .grammar import END, _prods, ll1_sets

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "cfg_lr1_certificate",
    "lr1_automaton",
    "lr1_conflicts",
]


def _first_seq(seq, null, first, N):
    """FIRST of a sequence of symbols, and whether it may vanish."""
    out = set()
    for X in seq:
        if X in N:
            out |= first[X]
            if X not in null:
                return out, False
        else:
            out.add(X)
            return out, False
    return out, True


def lr1_automaton(g: dict, lalr: bool = True) -> tuple[list[dict], list[dict]]:
    """The LR(1) automaton of a grammar: a list of states, each a dict ``(production, dot) →
    set of lookaheads`` (``None``: the end of the input), and a list of transitions, each a dict
    ``symbol → state``. State 0 holds the productions of the start symbol with the end as
    lookahead. With ``lalr``, states with the same items up to lookaheads are merged (LALR(1));
    otherwise the automaton is canonical LR(1), which may have many more states."""
    prods = _prods(g)
    N = set(g["nonterminals"])
    null, first, _ = ll1_sets(g)
    of: dict[str, list[int]] = {A: [] for A in N}
    for p, (A, _) in enumerate(prods):
        of[A].append(p)

    def closure(kernel: dict) -> dict:
        state = {k: set(v) for k, v in kernel.items()}
        work = list(state)
        while work:
            p, d = work.pop()
            rhs = prods[p][1]
            if d >= len(rhs) or rhs[d] not in N:
                continue
            f, n = _first_seq(rhs[d + 1:], null, first, N)
            las = f | (state[(p, d)] if n else set())
            for q in of[rhs[d]]:
                cur = state.setdefault((q, 0), set())
                if not las <= cur:
                    cur |= las
                    work.append((q, 0))
        return state

    def key(kernel: dict):
        if lalr:
            return frozenset(kernel)
        return frozenset((k, frozenset(v)) for k, v in kernel.items())

    kernels = [{(p, 0): {END} for p in of[g["start"]]}]
    states = [closure(kernels[0])]
    gotos: list[dict] = [{}]
    index = {key(kernels[0]): 0}
    work = [0]
    while work:
        s = work.pop()
        moves: dict[str, dict] = {}
        for (p, d), las in states[s].items():
            rhs = prods[p][1]
            if d < len(rhs):
                moves.setdefault(rhs[d], {}).setdefault((p, d + 1), set()).update(las)
        for X, kernel in moves.items():
            k = key(kernel)
            t = index.get(k)
            if t is None:
                t = len(states)
                index[k] = t
                kernels.append(kernel)
                states.append(closure(kernel))
                gotos.append({})
                work.append(t)
            elif lalr:
                grew = False
                for item, las in kernel.items():
                    if not las <= kernels[t][item]:
                        kernels[t][item] |= las
                        grew = True
                if grew:
                    states[t] = closure(kernels[t])
                    work.append(t)
            gotos[s][X] = t
    if g["start"] not in gotos[0]:
        # the state that accepts: reached from state 0 by the start symbol, even when no item
        # of state 0 has the start symbol after its dot (then it has no item)
        states.append({})
        gotos.append({})
        gotos[0][g["start"]] = len(states) - 1
    return states, gotos


def _table(g, states, gotos):
    prods = _prods(g)
    N = set(g["nonterminals"])
    table: dict = {}
    conflicts = []
    acc = gotos[0].get(g["start"])
    if acc is not None:
        table[(acc, END)] = ("accept",)
    for s, state in enumerate(states):
        for (p, d), las in sorted(state.items()):
            rhs = prods[p][1]
            if not las:
                continue   # no lookahead: the item never applies (and is not written)
            if d == len(rhs):
                wants = [(la, ("reduce", p)) for la in las]
            elif rhs[d] not in N:
                wants = [(rhs[d], ("shift",))]
            else:
                wants = []
            for la, a in wants:
                old = table.setdefault((s, la), a)
                if old != a:
                    conflicts.append((s, la, old, a))
    return conflicts


def lr1_conflicts(g: dict, lalr: bool = True) -> list[tuple]:
    """The conflicts of the automaton: ``(state, lookahead, action, action)``, an action being
    ``("shift",)``, ``("reduce", production)`` or ``("accept",)``. An ambiguous grammar always
    has some; an unambiguous one may too (it is then not LR(1))."""
    return _table(g, *lr1_automaton(g, lalr))


def cfg_lr1_certificate(g: dict, name: str | None = None, method: str = "auto",
                        strict: bool = True) -> dict:
    """A ``cfg-lr1`` certificate. ``method``: ``"lalr"``, ``"canonical"``, or ``"auto"``
    (LALR(1), or canonical LR(1) if LALR(1) has conflicts). With ``strict``, a grammar whose
    automaton has conflicts raises ``ValueError``; otherwise the certificate is written anyway
    and the checker refuses it, naming the conflicts."""
    if method not in ("auto", "lalr", "canonical"):
        raise ValueError(f"method: {method!r} is not auto, lalr or canonical")
    states, gotos = lr1_automaton(g, lalr=method != "canonical")
    conflicts = _table(g, states, gotos)
    if conflicts and method == "auto":
        states, gotos = lr1_automaton(g, lalr=False)
        conflicts = _table(g, states, gotos)
    if conflicts and strict:
        s, la, a, b = conflicts[0]
        raise ValueError(f"not LR(1): {len(conflicts)} conflicts, the first in state {s} on "
                         f"{'the end' if la is END else repr(la)}: {a} or {b}")
    null, first, _ = ll1_sets(g)
    out_states = []
    for state, moves in zip(states, gotos):
        items = []
        for (p, d), las in sorted(state.items()):
            if not las:
                continue
            item = {"production": p, "dot": d,
                    "lookaheads": sorted(la for la in las if la is not END)}
            if END in las:
                item["end"] = True
            items.append(item)
        out_states.append({"items": items,
                           "goto": [{"symbol": X, "state": t} for X, t in sorted(moves.items())]})
    cert = {"kind": "cfg-lr1", "grammar": g,
            "nullable": [A for A in g["nonterminals"] if A in null],
            "first": [{"symbol": A, "tokens": sorted(first[A])} for A in g["nonterminals"]
                      if first[A]],
            "states": out_states}
    if name is not None:
        cert["name"] = name
    return cert
