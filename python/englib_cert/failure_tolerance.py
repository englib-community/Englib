"""Producers for ``failure-tolerance``: networks that survive ``k`` failures.

The most routes sharing no link (part) and the fewest links (parts) whose loss separates the
target from the source come from one maximum flow with unit capacities; by Menger's theorem
they are equal, so the certificate states the exact tolerance. Plain Python, linear in the
network size per route found.
"""

from __future__ import annotations

from collections import deque
from typing import Sequence

__all__ = ["failure_tolerance", "failure_tolerance_certificate"]


def _max_flow(m: int, arcs: list, s: int, t: int):
    """Unit-capacity augmenting paths on ``m`` nodes; ``arcs`` holds ``[u, v, capacity]``.
    Returns the flow on each arc and the nodes reached from ``s`` in the residual graph."""
    adj = [[] for _ in range(m)]
    cap, to = [], []
    for u, v, c in arcs:
        adj[u].append(len(to)); to.append(v); cap.append(c)
        adj[v].append(len(to)); to.append(u); cap.append(0)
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
            reached = [p != -1 for p in par]
            return [first[2 * k] - cap[2 * k] for k in range(len(arcs))], reached
        v = t
        while v != s:
            e = par[v]
            cap[e] -= 1
            cap[e ^ 1] += 1
            v = to[e ^ 1]


def _paths(n: int, steps: dict, s: int, t: int) -> list:
    """Split a flow (``steps[u]``: list of parts ``v`` with one unit from ``u`` to ``v``) into
    routes from ``s`` to ``t``, dropping cycles."""
    routes = []
    while steps.get(s):
        path, where = [s], {s: 0}
        while path[-1] != t:
            v = steps[path[-1]].pop()
            if v in where:  # a cycle: drop it
                for x in path[where[v] + 1:]:
                    del where[x]
                del path[where[v] + 1:]
            else:
                where[v] = len(path)
                path.append(v)
        routes.append(path)
    return routes


def failure_tolerance(parts: Sequence[str], links: Sequence[tuple], source: str, target: str,
                      of: str = "links"):
    """The most routes from ``source`` to ``target`` sharing no link (``of="links"``) or no part
    between the ends (``of="parts"``), and a smallest cut: link indices or part names. The
    network survives ``len(routes) - 1`` failures, and not ``len(cut)``."""
    idx = {p: i for i, p in enumerate(parts)}
    n, s, t = len(parts), idx[source], idx[target]
    if of == "links":
        arcs = []
        for a, b in links:
            arcs += [[idx[a], idx[b], 1], [idx[b], idx[a], 1]]
        flow, reached = _max_flow(n, arcs, s, t)
        steps: dict = {}
        for k in range(len(links)):
            net = flow[2 * k] - flow[2 * k + 1]
            a, b = idx[links[k][0]], idx[links[k][1]]
            if net:
                u, v = (a, b) if net > 0 else (b, a)
                steps.setdefault(u, []).append(v)
        cut = [k for k, (a, b) in enumerate(links) if reached[idx[a]] != reached[idx[b]]]
    elif of == "parts":
        big = len(links) + 1  # more than any cut
        arcs = [[2 * i, 2 * i + 1, big if i in (s, t) else 1] for i in range(n)]
        for a, b in links:
            arcs += [[2 * idx[a] + 1, 2 * idx[b], big], [2 * idx[b] + 1, 2 * idx[a], big]]
        flow, reached = _max_flow(2 * n, arcs, 2 * s + 1, 2 * t)
        steps = {}
        for k, (a, b) in enumerate(links):
            u, v = idx[a], idx[b]
            fw, bw = flow[n + 2 * k], flow[n + 2 * k + 1]
            for _ in range(max(0, fw - bw)):
                steps.setdefault(u, []).append(v)
            for _ in range(max(0, bw - fw)):
                steps.setdefault(v, []).append(u)
        cut = [parts[i] for i in range(n) if reached[2 * i] and not reached[2 * i + 1]]
    else:
        raise ValueError('of: "links" or "parts"')
    routes = [[parts[i] for i in r] for r in _paths(n, steps, s, t)]
    return routes, cut


def failure_tolerance_certificate(parts: Sequence[str], links: Sequence[tuple], source: str,
                                  target: str, of: str = "links", failures: int | None = None):
    """A ``failure-tolerance`` certificate. Without ``failures``, it claims the exact tolerance
    (the routes and a cut of one more element); with it, the claim is checked here first."""
    routes, cut = failure_tolerance(parts, links, source, target, of)
    if not routes:
        raise ValueError(f"{target} cannot be reached from {source}")
    k = len(routes) - 1 if failures is None else failures
    if k >= len(routes):
        raise ValueError(f"the network survives only {len(routes) - 1} failures, not {k}")
    return {"kind": "failure-tolerance", "of": of, "parts": list(parts),
            "links": [list(l) for l in links], "source": source, "target": target,
            "failures": k, "routes": routes, "cut": cut}
