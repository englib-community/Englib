"""How much can a strip footing on clay carry before the ground gives way?

The clay is undrained, with a shear strength of 50 kPa; the footing is 2 m wide. Finite element
limit analysis gives a pressure the ground carries and a pressure above which it cannot be in
equilibrium, and the Lean checker proves both for this model. Plasticity theory gives the exact
value for a strip on a half-plane, ``(2 + pi) c = 257.08`` kPa, which lies between the two.

Half of the footing is modelled, with a roller on the line of symmetry; the block of ground is
5 m wide and 3 m deep, fixed below and at the side. A second run puts the footing on sand with
friction. Needs numpy and scipy.

Topic: Foundations, soil and slopes
"""

import math
import sys
from fractions import Fraction

from englib_cert import check, plane_collapse


def mesh(angles=16, rings=6, width=5.0, depth=3.0):
    """Triangles in a fan around the edge of the footing, at (1, 0): rays to the boundary of the
    block, cut into rings that get finer towards the edge."""
    corners = [math.atan2(-depth, -1.0), math.atan2(-depth, width - 1.0)]
    turns = sorted(set([-math.pi, 0.0] + corners +
                       [-math.pi + math.pi * j / angles for j in range(1, angles)]))

    def end(a):
        """Where the ray of angle ``a`` from (1, 0) leaves the block."""
        dx, dy = math.cos(a), math.sin(a)
        reach = [t for t in ((-1.0 / dx if dx < 0 else None),
                             ((width - 1.0) / dx if dx > 0 else None),
                             (-depth / dy if dy < 0 else None)) if t is not None and t > 1e-9]
        t = min(reach)
        return 1.0 + t * dx, t * dy

    nodes = [(1.0, 0.0)]
    ids = {}

    def node(p):
        p = (round(p[0], 3) + 0.0, round(p[1], 3) + 0.0)
        if p not in ids:
            ids[p] = len(nodes)
            nodes.append(p)
        return ids[p]

    rays = []
    for a in turns:
        x, y = end(a)
        rays.append([0] + [node((1 + (x - 1) * (r / rings) ** 1.5, y * (r / rings) ** 1.5))
                           for r in range(1, rings + 1)])
    triangles = []
    for left, right in zip(rays, rays[1:]):
        triangles.append([0, left[1], right[1]])
        for r in range(1, rings):
            quad = [left[r], left[r + 1], right[r + 1], right[r]]
            middle = node((sum(nodes[j][0] for j in quad) / 4, sum(nodes[j][1] for j in quad) / 4))
            triangles += [[quad[i], quad[(i + 1) % 4], middle] for i in range(4)]
    return nodes, triangles, rays


def certificate(strength=50, friction=0, **size):
    nodes, triangles, rays = mesh(**size)
    width, depth = max(x for x, _ in nodes), -min(y for _, y in nodes)
    first = rays[0]  # along the ground under the footing, from its edge to its middle
    loads = []
    for a, b in zip(first, first[1:]):
        length = abs(nodes[b][0] - nodes[a][0])
        loads.append(((a, b), (0, -round(length, 3)), None))  # a pressure of 1 kPa per factor
    rollers, fixed = [], []
    directed = {(t[i], t[(i + 1) % 3]) for t in triangles for i in range(3)}
    loaded = {frozenset(s) for s, _, _ in loads}
    for a, b in directed:
        if (b, a) in directed or frozenset((a, b)) in loaded:
            continue
        (xa, ya), (xb, yb) = nodes[a], nodes[b]
        if xa == xb == 0.0:
            rollers.append((a, b))
        elif ya == yb == -depth or xa == xb == width:
            fixed.append((a, b))
    return plane_collapse(nodes, triangles, strength, fixed=sorted(fixed),
                          rollers=sorted(rollers), loads=loads, friction=friction)


def sand():
    """The same footing on sand with a cohesion of 10 kPa and a friction angle of 30 degrees:
    ``c cos phi`` is rounded to 10 digits, ``sin phi`` is 1/2. The ground moves much further out,
    so the block is wider and deeper."""
    return certificate("8.660254038", "0.5", angles=12, rings=4, width=12.0, depth=5.0)


def main() -> int:
    nq = math.exp(math.pi * math.tan(math.pi / 6)) * math.tan(math.pi / 3) ** 2
    cases = [("clay", certificate(), (2 + math.pi) * 50),
             ("sand", sand(), 10 * (nq - 1) / math.tan(math.pi / 6))]
    ok = True
    for name, cert, exact in cases:
        lower, upper = (float(Fraction(cert[b]["factor"])) for b in ("lower", "upper"))
        print(f"{name}: {len(cert['triangles'])} triangles; carried: {lower:.2f} kPa; not carried "
              f"above: {upper:.2f} kPa; value of plasticity theory: {exact:.2f} kPa")
        verdict = check([cert])[0]
        print(verdict)
        ok = ok and verdict.ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
