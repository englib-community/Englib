"""Producers for controllers as implemented: ``fixed-point-controller`` (a state feedback
computed with integers, its states within bounds and its integers within their types) and
``response-time-jitter`` (stable for every response time of the control task up to a bound)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _frac_matrix, _rat, invariant_ellipsoid_certificate, jitter_loop
from .core import switched_lyapunov_certificate

__all__ = ["fixed_point_controller_certificate", "response_time_certificate"]


def fixed_point_controller_certificate(A, B, gain, *, scale, step, measurement_error,
                                       command_error, state_bound, measurement_bits,
                                       accumulator_bits, P=None) -> dict:
    """A ``fixed-point-controller`` certificate for the plant ``x[k+1] = A x + B u`` and the
    controller that reads ``y_j`` with ``|step_j y_j − x_j| ≤ measurement_error_j`` and commands
    ``u_i`` within ``command_error`` of ``scale · Σ_j gain_ij y_j`` (``gain``: integers).

    The ellipsoid is the largest of the shape ``P`` (default: from the Lyapunov equation of the
    loop) in which ``|x_j| ≤ state_bound_j`` and which the rounding cannot leave; the checker
    then also checks that the readings and accumulators fit in ``measurement_bits`` and
    ``accumulator_bits`` signed bits. Raises ``ValueError`` when no ellipsoid is found (for
    instance a rounding too coarse for the bounds)."""
    A, B = _frac_matrix(A), _frac_matrix(B)
    n, m = len(A), len(gain)
    gain = [[int(g) for g in row] for row in gain]
    scale, command_error = Fraction(scale), Fraction(command_error)
    step = [Fraction(s) for s in step]
    meas = [Fraction(e) for e in measurement_error]
    bound = [Fraction(x) for x in state_bound]
    Kq = [[scale * gain[i][j] / step[j] for j in range(n)] for i in range(m)]
    loop = [[A[r][c] + sum((B[r][i] * Kq[i][c] for i in range(m)), Fraction(0))
             for c in range(n)] for r in range(n)]
    delta = [sum((abs(Kq[i][j]) * meas[j] for j in range(n)), Fraction(0)) + command_error
             for i in range(m)]
    mu = sum((d * d for d in delta), Fraction(0))
    limits = [(f"state {j}", [Fraction(int(i == j)) for i in range(n)], bound[j])
              for j in range(n)]
    e = invariant_ellipsoid_certificate(loop, B, limits, mu, P=P)
    return {"kind": "fixed-point-controller",
            "A": [[_rat(x) for x in row] for row in A],
            "B": [[_rat(x) for x in row] for row in B],
            "gain": gain, "scale": _rat(scale), "step": [_rat(s) for s in step],
            "measurementError": [_rat(x) for x in meas], "commandError": _rat(command_error),
            "stateBound": [_rat(x) for x in bound], "measurementBits": int(measurement_bits),
            "accumulatorBits": int(accumulator_bits),
            "P": e["P"], "lambda": e["lambda"], "kappa": e["kappa"], "mu": e["mu"],
            "LM": e["LM"], "DM": e["DM"],
            "stateLimits": [{"L": lim["L"], "D": lim["D"]} for lim in e["limits"]]}


def response_time_certificate(A, B, K, *, period, max_response_time, P=None) -> dict:
    """A ``response-time-jitter`` certificate: the loop ``x[t+1] = A x + B K x[held t]`` is
    stable for every sequence of response times of the control task in
    ``(0, max_response_time]``, the actuator applying the latest command ready at each sample.

    The largest delay is ``D = ⌈max_response_time / period⌉`` samples; one Lyapunov matrix
    must work for every delay from 1 to ``D`` (``jitter_loop``), found as by
    ``switched_lyapunov_certificate`` (or given as ``P``). Raises ``ValueError`` when none is
    found."""
    A, B, K = _frac_matrix(A), _frac_matrix(B), _frac_matrix(K)
    period, R = Fraction(period), Fraction(max_response_time)
    if period <= 0 or R <= 0:
        raise ValueError("the period and the response time must be positive")
    D = -(-R // period)
    sw = switched_lyapunov_certificate(jitter_loop(A, B, K, int(D)), P=P)
    q = lambda X: [[_rat(x) for x in row] for row in X]
    return {"kind": "response-time-jitter", "A": q(A), "B": q(B), "K": q(K),
            "period": _rat(period), "maxResponseTime": _rat(R),
            "P": sw["P"], "epsilon": sw["epsilon"], "rho": sw["rho"], "L1": sw["L1"],
            "D1": sw["D1"], "modes": [{"L2": md["L2"], "D2": md["D2"]} for md in sw["modes"]]}
