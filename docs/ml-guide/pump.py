"""The pump monitor of the machine-learning guide: its network and its invented data.

    python3 docs/ml-guide/pump.py    # train the network again (needs numpy) and print its weights

Inputs, both scaled to [0, 1]: the flow, and the vibration (1 is 10 mm/s). A healthy pump
vibrates least near its best flow, so the level at which an alarm is right depends on the flow.
Outputs: the scores of "normal" and "alarm"; the larger one wins.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction as F

#: The trained weights (two decimals), one pair (weights, bias) per layer.
WEIGHTS = [
    ([["2.41", "-0.7"], ["-0.4", "1.42"], ["-0.16", "-0.27"], ["1.08", "1.94"]],
     ["0.28", "0.84", "0.4", "-0.4"]),
    ([["-0.65", "0.98", "-0.16", "1.16"], ["-0.43", "0.64", "-0.11", "0.76"],
      ["-1.77", "-0.27", "0.25", "-1.71"], ["1.6", "-0.85", "0.04", "-0.27"]],
     ["0.17", "0.2", "4.04", "0.35"]),
    ([["-1.17", "-0.77", "1.76", "1.3"], ["1.17", "0.77", "-1.76", "-1.3"]],
     ["0.57", "-0.37"]),
]
NET = [([[F(w) for w in row] for row in W], [F(v) for v in b]) for W, b in WEIGHTS]
#: The same network with one output, the margin "alarm minus normal".
MARGIN = NET[:-1] + [([[a - n for n, a in zip(*NET[-1][0])]], [NET[-1][1][1] - NET[-1][1][0]])]


def limit(flow: float) -> float:
    """The vibration above which the alarm is right (invented)."""
    return 0.35 + 1.2 * (flow - 0.5) ** 2


def items(seed: int, n: int) -> list[tuple[float, float, int]]:
    """``n`` labelled readings ``(flow, vibration, alarm)`` with a noisy label."""
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        q, v = rng.random(), rng.random()
        out.append((q, v, int(v > limit(q) + rng.gauss(0, 0.05))))
    return out


def train(seed=1, sizes=(2, 4, 4, 2), n=600, steps=6000, rate=0.02, decay=2e-3):
    """The weights, by Adam on the cross-entropy, rounded to two decimals."""
    import numpy as np
    rng = np.random.default_rng(seed)
    x = rng.uniform(0, 1, (n, 2))
    y = (x[:, 1] - (0.35 + 1.2 * (x[:, 0] - 0.5) ** 2) + rng.normal(0, 0.05, n) > 0).astype(int)
    W = [rng.normal(0, 1, (b, a)) * math.sqrt(2 / a) for a, b in zip(sizes, sizes[1:])]
    B = [np.full(b, 0.1) for b in sizes[1:]]
    params, last = W + B, len(W) - 1
    m, s = [0 * p for p in params], [0 * p for p in params]
    for k in range(1, steps + 1):
        acts, zs = [x], []
        for i in range(len(W)):
            zs.append(acts[-1] @ W[i].T + B[i])
            acts.append(np.maximum(zs[-1], 0) if i < last else zs[-1])
        p = np.exp(acts[-1] - acts[-1].max(1, keepdims=True))
        d = p / p.sum(1, keepdims=True)
        d[np.arange(n), y] -= 1
        d /= n
        gw, gb = [None] * len(W), [None] * len(W)
        for i in reversed(range(len(W))):
            gw[i], gb[i] = d.T @ acts[i] + decay * W[i], d.sum(0)
            if i:
                d = (d @ W[i]) * (zs[i - 1] > 0)
        for j, g in enumerate(gw + gb):
            m[j] = 0.9 * m[j] + 0.1 * g
            s[j] = 0.999 * s[j] + 0.001 * g * g
            params[j] -= rate * (m[j] / (1 - 0.9 ** k)) / (np.sqrt(s[j] / (1 - 0.999 ** k)) + 1e-8)
    return [(w.round(2).tolist(), b.round(2).tolist()) for w, b in zip(W, B)]


if __name__ == "__main__":
    for w, b in train():
        print(w, b)
