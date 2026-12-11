#!/usr/bin/env python3
"""Certify a digital controller as implemented: one-sample delay and quantisation.

Plant: a double integrator (position, velocity) sampled with period
``h = 0.1``, ``x[k+1] = A x[k] + B u[k]``. The state feedback ``u = −K x`` is
computed by a control task that finishes within one sampling period, so its
output is applied at the next sample: ``x[k+1] = A x[k] − B K x[k−1]``.
That the task does finish in time is a timing guarantee (worst-case
execution and response time of the code), which Englib takes as an
assumption; see DISCLAIMER.md.

With the augmented state ``z = (x[k], x[k−1])`` the loop is linear,
``z[k+1] = [[A, −BK], [I, 0]] z[k]`` (``Englib.StateSpace.delayedLoop``), and a
``dlti-lyapunov`` certificate for it proves stability of the delayed loop.
The actuator command is quantised with step ``q``, an error ``|e| ≤ q/2``
that enters as the disturbance ``w = B e``; the certificate's ``disturbance``
field then makes the checker prove an explicit ultimate bound on every
state component (input-to-state stability), and a tighter one for each state
(from the diagonal of ``P⁻¹``).

A longer delay (a slow task, a network) of ``d`` samples is
``x[k+1] = A x[k] − B K x[k−d]``; keeping the last ``d`` commands as extra
states makes it linear again (``input_delay_loop``,
``Englib.StateSpace.inputDelayLoop``).

Cases:
* ``moderate``: stable with the delay; certified, with the quantisation bound;
* ``aggressive``: stable in the ideal loop (spectral radius 0.5) but unstable
  once the delay is taken into account: no certificate exists;
* ``moderate, 2-sample delay``: the same moderate gain is unstable when the
  command arrives two samples late: no certificate exists;
* ``gentle, 2-sample delay``: a gentler gain is certified with that delay;
* ``gentle, jitter``: the delay changes at every step, 1 or 2 samples, chosen by
  nobody. One Lyapunov matrix must work for both delays
  (``dlti-switched-lyapunov``). It is found in floating point (``scipy``, an
  LMI solved as a small optimisation), rounded to fractions, and checked
  exactly: the solver is never trusted.

Usage:
    python3 digital_controller.py            # build, check, print a summary
    python3 digital_controller.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dlyap_exact, input_delay_loop, jitter_loop,
                           lyapunov_certificate, switched_lyapunov_certificate,
                           ultimate_bound, ultimate_bounds)

H = F(1, 10)
A = [[F(1), H], [F(0), F(1)]]
B = [H * H / 2, H]
Q_STEP = F(1, 100)  # actuator quantisation step
TRIES, BACKOFF = 20, 0.9  # retries of ε and 1 − ρ when the float estimates are too optimistic
# Weight of the buffered commands in AᵀPA − P = −Q for longer delays: a small weight keeps the
# bound on the plant states much tighter (chosen by trying 1, 1/100 and 1/1000 on the gentle case).
BUFFER_WEIGHT = F(1, 100)
JITTER_GAIN, JITTER_MAX_DELAY = (F(5), F(3)), 2  # the gentle gain; delays of 1 or 2 samples
ROUND_DENOMINATOR = 10**4  # the floating-point P is rounded to fractions with this denominator


def ideal_loop(K):
    """``A − B K`` (no delay)."""
    return [[A[i][j] - B[i] * K[j] for j in range(2)] for i in range(2)]


def delayed_loop(K):
    """``[[A, −B K], [I, 0]]``, the loop with a one-sample delay."""
    return [A[0] + [-B[0] * K[0], -B[0] * K[1]],
            A[1] + [-B[1] * K[0], -B[1] * K[1]],
            [F(1), F(0), F(0), F(0)],
            [F(0), F(1), F(0), F(0)]]


def loop(K, d: int):
    """The loop with a delay of ``d`` samples: ``delayed_loop`` (a buffer of states) for one
    sample, otherwise ``input_delay_loop`` (a buffer of ``d`` commands)."""
    if d == 1:
        return delayed_loop(K)
    return input_delay_loop(A, [[B[0]], [B[1]]], [[-K[0], -K[1]]], d)


def _matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))]


def spectral_radius(M, k: int = 512) -> float:
    """Gelfand's formula ``‖Mᵏ‖^(1/k)`` in floating point (display only)."""
    X = [[float(v) for v in row] for row in M]
    P, scale = [[float(i == j) for j in range(len(X))] for i in range(len(X))], 0.0
    import math
    for _ in range(k):
        P = _matmul(P, X)
        m = max(abs(v) for row in P for v in row) or 1.0
        P = [[v / m for v in row] for row in P]
        scale += math.log(m)
    return math.exp(scale / k)


def extreme_eigenvalues(P, iters: int = 2000) -> tuple[float, float]:
    """Smallest and largest eigenvalues of a symmetric positive definite matrix
    (power iteration in floating point; only used to choose ``ε`` and ``ρ``)."""
    X = [[float(v) for v in row] for row in P]
    n = len(X)

    def top(Y):
        v, lam = [1.0 + 0.1 * i for i in range(n)], 0.0
        for _ in range(iters):
            w = [sum(Y[i][j] * v[j] for j in range(n)) for i in range(n)]
            lam = max(abs(t) for t in w)
            v = [t / lam for t in w]
        return lam

    hi = top(X)
    lo = hi - top([[hi * (i == j) - X[i][j] for j in range(n)] for i in range(n)])
    return lo, hi


def certificate(K, d: int = 1):
    """Lyapunov certificate of the delayed loop with the quantisation disturbance.

    ``ε`` and ``ρ`` are taken just inside the extreme eigenvalues of ``P``
    (floating point, then rationalised: the checker re-verifies everything
    exactly), backing off by a factor ``BACKOFF`` while the floating-point estimates
    are too optimistic, and ``η`` is the best of a few candidates."""
    M = loop(K, d)
    n = len(M)
    weight = 1 if d == 1 else BUFFER_WEIGHT
    Q = [[(F(1) if i < 2 else weight) if i == j else F(0) for j in range(n)] for i in range(n)]
    P = dlyap_exact(M, Q)  # exact; not positive definite if the loop is unstable
    lo, hi = extreme_eigenvalues(P)
    if lo <= 0:
        raise ValueError("P is not positive definite: the delayed loop is not stable")
    eps, margin = lo * 0.999, 1 / (hi * 1.001)
    for _ in range(TRIES):
        try:
            lyapunov_certificate(M, P=P, eps=F(eps).limit_denominator(1000),
                                 rho=1 - F(margin).limit_denominator(10**6))
            break
        except ValueError:
            eps, margin = eps * BACKOFF, margin * BACKOFF
    eps = F(eps).limit_denominator(1000)
    rho = 1 - F(margin).limit_denominator(10**6)
    delta = [B[0] * Q_STEP / 2, B[1] * Q_STEP / 2] + [F(0)] * (len(M) - 2)
    best = None
    limit = 1 / rho - 1  # (1 + η) ρ < 1 means η < limit
    candidates = [F(1, 2**k) for k in range(1, 10)] + [limit * j / 8 for j in range(1, 8)]
    for eta in candidates:
        if (1 + eta) * rho >= 1:
            continue
        c = lyapunov_certificate(M, P=P, eps=eps, rho=rho, disturbance=delta, eta=eta)
        if best is None or ultimate_bound(c) < ultimate_bound(best):
            best = c
    return best


def common_lyapunov_float(modes):
    """A common Lyapunov matrix for ``modes`` in floating point: minimise ``t`` subject to
    ``P ≽ I`` and ``t P − AᵀPA ≽ 0`` for every mode (an LMI, solved here as a small smooth
    optimisation with ``scipy``). Only a guess: the exact certificate is checked by Lean."""
    import numpy as np
    from scipy.optimize import minimize
    n = len(modes[0])
    iu = np.triu_indices(n)

    def sym(v):
        P = np.zeros((n, n))
        P[iu] = v
        return P + np.triu(P, 1).T

    Ms = [np.array(M, dtype=float) for M in modes]
    cons = [{"type": "ineq", "fun": lambda z: min(np.linalg.eigvalsh(sym(z[:-1]) - np.eye(n)))}]
    cons += [{"type": "ineq", "fun": lambda z, M=M: min(np.linalg.eigvalsh(
        z[-1] * sym(z[:-1]) - M.T @ sym(z[:-1]) @ M))} for M in Ms]
    P0 = np.array(dlyap_exact(modes[0]), dtype=float)
    r = minimize(lambda z: z[-1], np.append(P0[iu], 2.0), constraints=cons, method="SLSQP",
                 options={"maxiter": 2000})
    return sym(r.x[:-1]).tolist()


def jitter_certificate(K, D: int):
    """``dlti-switched-lyapunov`` certificate for the loop whose delay is 1 to ``D`` samples
    at each step: the float ``P`` is rounded to fractions (made exactly symmetric), then
    ``ε`` and ``ρ`` are chosen exactly."""
    modes = jitter_loop(A, [[B[0]], [B[1]]], [[-K[0], -K[1]]], D)
    Pf = common_lyapunov_float(modes)
    n = len(Pf)
    Pq = [[F(Pf[i][j]).limit_denominator(ROUND_DENOMINATOR) for j in range(n)] for i in range(n)]
    Pq = [[(Pq[i][j] + Pq[j][i]) / 2 for j in range(n)] for i in range(n)]
    return switched_lyapunov_certificate(modes, P=Pq)


def simulate_jitter(K, D: int, steps=2000, seed=1) -> float:
    """Largest |position| / |starting position| over the last half of the run, from
    position 1, with a random delay of 1 to ``D`` samples at each step (no quantisation)."""
    rnd = random.Random(seed)
    x, past, worst = [1.0, 0.0], [[1.0, 0.0]] * D, 0.0
    for k in range(steps):
        d = rnd.randrange(D)  # applies the command from d + 1 samples ago
        old = past[D - 1 - d]
        u = -(float(K[0]) * old[0] + float(K[1]) * old[1])
        xnew = [x[0] + float(H) * x[1] + float(B[0]) * u, x[1] + float(B[1]) * u]
        past, x = past[1:] + [x], xnew
        if k > steps // 2:
            worst = max(worst, abs(x[0]))
    return worst


def simulate(K, d: int = 1, steps=2000, seed=1) -> list[float]:
    """Largest |position| and |velocity| after the transient, from rest, under random
    quantisation errors, with the command applied ``d`` samples late."""
    rnd = random.Random(seed)
    x, past, worst = [0.0, 0.0], [[0.0, 0.0]] * d, [0.0, 0.0]
    for k in range(steps):
        u = -(float(K[0]) * past[0][0] + float(K[1]) * past[0][1])
        u += rnd.uniform(-float(Q_STEP) / 2, float(Q_STEP) / 2)
        xnew = [x[0] + float(H) * x[1] + float(B[0]) * u, x[1] + float(B[1]) * u]
        past, x = past[1:] + [x], xnew
        if k > steps // 2:
            worst = [max(worst[0], abs(x[0])), max(worst[1], abs(x[1]))]
    return worst


CASES = {"moderate": ((F(10), F(5)), 1), "aggressive": ((F(50), F(10)), 1),
         "moderate, 2-sample delay": ((F(10), F(5)), 2),
         "gentle, 2-sample delay": ((F(5), F(3)), 2)}


def main() -> int:
    write = "--write" in sys.argv
    certs, ok = {}, True
    for name, (K, d) in CASES.items():
        ri, rd = spectral_radius(ideal_loop(K)), spectral_radius(loop(K, d))
        print(f"{name}: K = {K[0]}, {K[1]}; spectral radius ideal {ri:.2f}, with delay {rd:.2f}")
        try:
            c = certificate(K, d)
        except ValueError as e:
            print(f"  no certificate for the delayed loop ({e})")
            ok &= rd >= 1
            continue
        certs[name] = c
        ub, ubs, sim = ultimate_bound(c), ultimate_bounds(c), simulate(K, d)
        print(f"  certificate: every |x_i| ≤ {float(ub) ** 0.5:.4f} eventually (quantisation "
              f"step {Q_STEP})")
        print(f"  per state: |position| ≤ {float(ubs[0]) ** 0.5:.4f}, |velocity| ≤ "
              f"{float(ubs[1]) ** 0.5:.4f}; simulated: {sim[0]:.4f}, {sim[1]:.4f}")
    K, D = JITTER_GAIN, JITTER_MAX_DELAY
    print(f"gentle, jitter: K = {K[0]}, {K[1]}; delay 1 to {D} samples, changing at every step")
    jc = jitter_certificate(K, D)
    rho = F(jc["rho"]["num"], jc["rho"]["den"])
    print(f"  certificate: V shrinks by at least rho = {float(rho):.4f} at every step, whatever "
          f"the delay; simulated |position| after the transient: {simulate_jitter(K, D):.2e}")
    results = check(list(certs.values()))
    (jr,) = check([jc])
    print(f"  Lean: gentle, jitter: {'OK' if jr.ok else 'FAIL'} {jr.verdict or jr.error}; "
          f"per-state factors {[round(float(F(c)), 4) for c in jr.state_bound_factors or []]}")
    ok &= jr.ok and F(jr.rho) == rho
    for (name, c), r in zip(certs.items(), results):
        print(f"  Lean: {name}: {'OK' if r.ok else 'FAIL'} {r.verdict or r.error}; "
              f"proved x_i^2 ≤ {float(F(r.ultimate_bound)):.6f} eventually, and per state "
              f"position^2 ≤ {float(F(r.ultimate_bounds[0])):.6f}, "
              f"velocity^2 ≤ {float(F(r.ultimate_bounds[1])):.6f}")
        ok &= (r.ok and F(r.ultimate_bound) == ultimate_bound(c)
               and [F(b) for b in r.ultimate_bounds] == ultimate_bounds(c))
    if write:
        out = ENGLIB_HOME / "examples" / "certificates"
        c = certs["moderate"]
        (out / "valid_lyapunov_delayed_quantised.json").write_text(json.dumps(c) + "\n")
        bad = json.loads(json.dumps(c))
        bad["disturbance"]["eta"] = {"num": 1, "den": 1}  # (1 + eta) rho ≥ 1
        (out / "invalid_lyapunov_delayed_eta.json").write_text(json.dumps(bad) + "\n")
        (out / "valid_switched_lyapunov_jitter.json").write_text(json.dumps(jc) + "\n")
        bad = json.loads(json.dumps(jc))
        bad["modes"][1]["A"] = bad["modes"][0]["A"]  # the factorisation of mode 1 no longer fits
        (out / "invalid_switched_lyapunov_wrong_mode.json").write_text(json.dumps(bad) + "\n")
        print(f"wrote certificates to {out}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
