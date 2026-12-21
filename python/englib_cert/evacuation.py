"""Producers for ``evacuation``: everyone leaves a building within a number of steps.

The fewest steps come from maximum flows on the time-expanded network (a copy of every space
at every time, joined by the links with their delays; each space split in two to bound what it
holds): everyone can leave within ``T`` steps exactly when the maximum flow from the spaces at
time 0 to the places of safety at time ``T`` carries everyone. The steps are searched by
doubling, then halving. Exact fractions; plain Python.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from typing import Sequence

from ._common import _rat

__all__ = ["evacuation", "evacuation_certificate"]


def _max_flow(m: int, arcs: list, s: int, t: int) -> list[Fraction]:
    """Shortest augmenting paths on ``m`` nodes; ``arcs`` holds ``[u, v, capacity]``. Returns
    the flow on each arc."""
    adj = [[] for _ in range(m)]
    cap, to = [], []
    for u, v, c in arcs:
        adj[u].append(len(to)); to.append(v); cap.append(Fraction(c))
        adj[v].append(len(to)); to.append(u); cap.append(Fraction(0))
    first = list(cap)
    while True:
        par = [-1] * m
        par[s] = -2
        q = deque([s])
        while q and par[t] == -1:
            u = q.popleft()
            for e in adj[u]:
                if cap[e] > 0 and par[to[e]] == -1:
                    par[to[e]] = e
                    q.append(to[e])
        if par[t] == -1:
            return [first[2 * k] - cap[2 * k] for k in range(len(arcs))]
        path, v = [], t
        while v != s:
            e = par[v]
            path.append(e)
            v = to[e ^ 1]
        push = min(cap[e] for e in path)
        for e in path:
            cap[e] -= push
            cap[e ^ 1] += push


def _flows_within(spaces, links, T: int):
    """The flows of a schedule that takes everyone to safety within ``T`` steps, or None."""
    n = len(spaces)
    idx = {sp["name"]: i for i, sp in enumerate(spaces)}
    people = [Fraction(sp["people"]) for sp in spaces]
    total = sum(people)
    big = total + 1  # more than anyone could need: no limit
    # nodes: source, sink, then (in, out) of each space at each time 0..T
    S, K = 0, 1

    def node(i, t, out):
        return 2 + 2 * (t * n + i) + out

    arcs, link_arc = [], {}
    for i, sp in enumerate(spaces):
        arcs.append([S, node(i, 0, 0), people[i]])
        for t in range(T + 1):
            hold = big if sp.get("exit") or sp.get("capacity") is None else sp["capacity"]
            arcs.append([node(i, t, 0), node(i, t, 1), hold])
            if t < T:
                arcs.append([node(i, t, 1), node(i, t + 1, 0), big])
        if sp.get("exit"):
            arcs.append([node(i, T, 1), K, big])
    for j, (u, v, c, d) in enumerate(links):
        for s in range(T):
            if s + d <= T:
                link_arc[(s, j)] = len(arcs)
                arcs.append([node(idx[u], s, 1), node(idx[v], s + d, 0), c])
    flow = _max_flow(2 + 2 * n * (T + 1), arcs, S, K)
    if sum(flow[a] for a in range(len(arcs)) if arcs[a][1] == K) < total:
        return None
    return [[flow[link_arc[(s, j)]] if (s, j) in link_arc else Fraction(0)
             for j in range(len(links))] for s in range(T)]


def evacuation(spaces: Sequence[dict], links: Sequence[tuple], max_steps: int = 100000):
    """The fewest steps ``T`` within which everyone reaches a place of safety, and the flows of
    a schedule that does it (one row per step, the people entering each link).

    ``spaces``: dicts with ``name``, ``people``, and optionally ``capacity`` (most people held)
    and ``exit`` (a place of safety). ``links``: ``(from, to, capacity per step, delay in
    steps)``, one way, delay at least 1. Raises ``ValueError`` when ``max_steps`` are not
    enough (no route to safety, or too slow)."""
    if all(sp.get("exit") or Fraction(sp["people"]) == 0 for sp in spaces):
        return 0, []
    hi = 1
    while (f := _flows_within(spaces, links, hi)) is None:
        if hi >= max_steps:
            raise ValueError(f"not everyone reaches a place of safety within {max_steps} steps")
        hi = min(2 * hi, max_steps)
    lo, best = hi // 2, f  # lo steps are not enough (or 0)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        g = _flows_within(spaces, links, mid)
        if g is None:
            lo = mid
        else:
            hi, best = mid, g
    return hi, best


def evacuation_certificate(spaces: Sequence[dict], links: Sequence[tuple], step, available,
                           flows: Sequence[Sequence] | None = None) -> dict:
    """An ``evacuation`` certificate: the fewest steps found by ``evacuation`` (or the given
    ``flows``), each step ``step`` seconds, against the time ``available`` in seconds."""
    if flows is None:
        _, flows = evacuation(spaces, links)
    out_spaces = []
    for sp in spaces:
        o = {"name": sp["name"], "people": _rat(Fraction(sp["people"]))}
        if sp.get("capacity") is not None:
            o["capacity"] = _rat(Fraction(sp["capacity"]))
        if sp.get("exit"):
            o["exit"] = True
        out_spaces.append(o)
    return {
        "kind": "evacuation",
        "spaces": out_spaces,
        "links": [{"from": u, "to": v, "capacity": _rat(Fraction(c)), "delay": int(d)}
                  for (u, v, c, d) in links],
        "step": _rat(Fraction(step)),
        "available": _rat(Fraction(available)),
        "flows": [[_rat(Fraction(x)) for x in row] for row in flows],
    }
