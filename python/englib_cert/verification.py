"""Producers of verification and validation certificates (Oberkampf and Roy, *Verification and
Validation in Scientific Computing*, Cambridge University Press, 2010): observed order of
accuracy (``order-of-accuracy``), grid convergence index (``grid-convergence``), area validation
metric (``area-metric``), predictive capability maturity (``pcmm``).

Floats are read through their decimal text (``0.1`` is 1/10); pass ``Fraction`` or strings for
full control. The producers compute what the checker checks, but the checker trusts none of it.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "FDA_2023_CREDIBILITY_RULE",
    "fda_2023_model_risk",
    "risk_informed_credibility_certificate",
    "GCI_RULE",
    "NASA_CAPABILITY_FACTORS",
    "NASA_RESULTS_FACTORS",
    "NASA_RULE",
    "PCMM_ELEMENTS",
    "PCMM_RULE",
    "VALIDATION_RULES",
    "area_metric",
    "area_metric_certificate",
    "cohort_convergence_certificate",
    "cohort_errors",
    "grid_convergence_certificate",
    "grid_convergence_index",
    "nasa_credibility_certificate",
    "observed_order",
    "paired_comparison",
    "paired_comparison_certificate",
    "order_of_accuracy_certificate",
    "pcmm_certificate",
    "validation_comparison",
    "validation_comparison_certificate",
]

#: The rule of ``grid-convergence``: Oberkampf and Roy (2010), Section 8.6.2, Table 8.1.
GCI_RULE = "oberkampf-roy-2010-table-8.1"

#: Factors of safety and limits of Table 8.1 (Oberkampf and Roy 2010; Roache 1998).
_FS_ASYMPTOTIC = Fraction(5, 4)
_FS_OTHER = Fraction(3)


def _f(x) -> Fraction:
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def _q(x) -> dict:
    return _rat(_f(x))


def observed_order(spacing_coarse, spacing_fine, error_coarse, error_fine) -> float:
    """``ln (e_c / e_f) / ln (h_c / h_f)`` in floating point (Eq. (5.22)), for reports."""
    return math.log(_f(error_coarse) / _f(error_fine)) / math.log(
        _f(spacing_coarse) / _f(spacing_fine))


def order_of_accuracy_certificate(*, levels: Sequence[tuple], formal_order, tolerance,
                                  quantity: str | None = None) -> dict:
    """An ``order-of-accuracy`` certificate from ``(spacing, error)`` pairs, coarse to fine."""
    cert = {"kind": "order-of-accuracy", "formalOrder": _q(formal_order),
            "tolerance": _q(tolerance),
            "levels": [{"spacing": _q(h), "error": _q(e)} for h, e in levels]}
    if quantity is not None:
        cert["quantity"] = quantity
    return cert


def _sqrt_below(r: Fraction, digits: int = 12) -> Fraction:
    """A fraction ``s`` with ``s² ≤ r``, within ``10^-digits`` of ``√r``."""
    scale = 10 ** digits
    s = Fraction(math.isqrt(r.numerator * scale * scale // r.denominator), scale)
    assert s * s <= r
    return s


def grid_convergence_index(solutions: Sequence, refinement_ratio, formal_order: int) -> dict:
    """The case of Table 8.1, its factor of safety and the smallest uncertainty the
    ``grid-convergence`` checker accepts (exact, or just above the GCI when ``p = 1/2``).

    ``solutions`` is fine first: ``[f1, f2]`` or ``[f1, f2, f3]``. Raises ``ValueError`` when the
    rule does not apply (oscillating or unchanged results)."""
    f = [_f(x) for x in solutions]
    r = _f(refinement_ratio)
    pf = int(formal_order)
    if r <= 1 or pf < 1 or len(f) not in (2, 3):
        raise ValueError("need r > 1, formal order >= 1 and two or three solutions")
    delta = abs(f[1] - f[0])
    if len(f) == 2:
        return {"case": "two", "fs": _FS_OTHER, "gci": _FS_OTHER * delta / (r ** pf - 1)}
    if f[1] == f[0]:
        raise ValueError("the two finest results are equal: no observed order")
    big_r = (f[2] - f[1]) / (f[1] - f[0])
    if big_r <= 0:
        raise ValueError(f"oscillating convergence (R = {big_r}): Table 8.1 does not apply")
    out = {"ratio": big_r, "observed": math.log(big_r) / math.log(r)}
    if r ** (9 * pf) <= big_r ** 10 <= r ** (11 * pf):
        out.update(case="agree", fs=_FS_ASYMPTOTIC, gci=_FS_ASYMPTOTIC * delta / (r ** pf - 1))
        out["extrapolated"] = f[0] + (f[0] - f[1]) / (r ** pf - 1)
    elif r ** pf <= big_r:
        out.update(case="formal", fs=_FS_OTHER, gci=_FS_OTHER * delta / (r ** pf - 1))
        out["extrapolated"] = f[0] + (f[0] - f[1]) / (r ** pf - 1)
    elif r <= big_r ** 2:
        out.update(case="observed", fs=_FS_OTHER, gci=_FS_OTHER * delta / (big_r - 1))
        out["extrapolated"] = f[0] + (f[0] - f[1]) / (big_r - 1)
    else:
        out.update(case="half", fs=_FS_OTHER, gci=_FS_OTHER * delta / (_sqrt_below(r) - 1))
    return out


def grid_convergence_certificate(*, solutions: Sequence, refinement_ratio, formal_order: int,
                                 uncertainty=None, quantity: str | None = None) -> dict:
    """A ``grid-convergence`` certificate (rule ``GCI_RULE``); fine mesh first. Without
    ``uncertainty``, the GCI itself is claimed."""
    if uncertainty is None:
        uncertainty = grid_convergence_index(solutions, refinement_ratio, formal_order)["gci"]
    cert = {"kind": "grid-convergence", "rule": GCI_RULE,
            "refinementRatio": _q(refinement_ratio), "formalOrder": int(formal_order),
            "solutions": [_q(x) for x in solutions], "uncertainty": _q(uncertainty)}
    if quantity is not None:
        cert["quantity"] = quantity
    return cert


def _ecdf(xs: Sequence[Fraction], x: Fraction) -> Fraction:
    return Fraction(sum(1 for a in xs if a <= x), len(xs))


def area_metric(model: Sequence, data: Sequence, model_high: Sequence | None = None) -> Fraction:
    """The area between the distributions of ``model`` and ``data`` (Oberkampf and Roy 2010,
    Eq. (12.52)), exact; with ``model_high``, the area outside the probability box of the
    intervals ``[model[i], model_high[i]]`` (Section 12.8.5)."""
    lo = [_f(x) for x in model]
    hi = [_f(x) for x in model_high] if model_high is not None else lo
    ys = [_f(x) for x in data]
    if not lo or not ys or len(hi) != len(lo):
        raise ValueError("need samples of the model and data, and as many upper ends as samples")
    bs = sorted(set(lo + hi + ys))
    area = Fraction(0)
    for b, c in zip(bs, bs[1:]):
        fl, fu, s = _ecdf(hi, b), _ecdf(lo, b), _ecdf(ys, b)
        area += (c - b) * max(Fraction(0), s - fu, fl - s)
    return area


def area_metric_certificate(*, model: Sequence, data: Sequence, max_area,
                            model_high: Sequence | None = None, quantity: str | None = None,
                            units: str | None = None) -> dict:
    """An ``area-metric`` certificate: the area between model and data is at most ``max_area``
    (the user's requirement, in the units of the quantity)."""
    cert = {"kind": "area-metric", "model": [_q(x) for x in model]}
    if model_high is not None:
        cert["modelHigh"] = [_q(x) for x in model_high]
    cert.update(data=[_q(x) for x in data], maxArea=_q(max_area))
    if quantity is not None:
        cert["quantity"] = quantity
    if units is not None:
        cert["units"] = units
    return cert


#: The rule of ``pcmm``: Oberkampf and Roy (2010), Section 15.2 (after Oberkampf, Trucano and
#: Pilch, SAND2007-5948).
PCMM_RULE = "oberkampf-roy-2010-section-15.2"

#: The six elements of the PCMM, in the order of the certificate (Table 15.1).
PCMM_ELEMENTS = ("representation and geometric fidelity", "physics and material model fidelity",
                 "code verification", "solution verification", "model validation",
                 "uncertainty quantification and sensitivity analysis")


def pcmm_certificate(*, application: str, assessed: Sequence, required: Sequence,
                     evidence: Sequence[tuple[int, str]] = ()) -> dict:
    """A ``pcmm`` certificate: six assessed and six required scores (0 to 3, in tenths, in the
    order of ``PCMM_ELEMENTS``) and ``(element number 1-6, reference)`` pairs of evidence."""
    cert = {"kind": "pcmm", "rule": PCMM_RULE, "application": application,
            "assessed": [_q(x) for x in assessed], "required": [_q(x) for x in required]}
    if evidence:
        cert["evidence"] = [{"element": int(e), "reference": ref} for e, ref in evidence]
    return cert


# Validation comparison: ASME V&V 20-2009 as quoted by Roache, J. Verif. Valid. Uncert. 2 (2017)
# 024501, Eqs. (1)-(9). Rule names say how U_val is aggregated.
VALIDATION_RULES = ("roache-2017-eq-3", "roache-2017-eq-4")


def validation_comparison(simulation, data, u_num, u_input, u_data,
                          rule: str = "roache-2017-eq-4") -> dict:
    """E = S - D, U_val (Eq. (3) root-sum-square, or Eq. (4) U_num + RSS of the others, as
    floats), the bound U_val + |E| on the model error (Eq. (9)) and Roache's case: "1A" when
    |E| >= 7 U_val (Eq. (8)), else "2*"."""
    if rule not in VALIDATION_RULES:
        raise ValueError(f"rule must be one of {VALIDATION_RULES}")
    e = float(simulation) - float(data)
    un, ui, ud = float(u_num), float(u_input), float(u_data)
    if rule == "roache-2017-eq-3":
        u_val = math.sqrt(un * un + ui * ui + ud * ud)
    else:
        u_val = un + math.sqrt(ui * ui + ud * ud)
    return {"E": e, "U_val": u_val, "bound": u_val + abs(e),
            "case": "1A" if abs(e) >= 7 * u_val else "2*"}


def validation_comparison_certificate(*, simulation, data, u_num, u_input, u_data,
                                      max_model_error, rule: str = "roache-2017-eq-4",
                                      quantity: str | None = None,
                                      units: str | None = None) -> dict:
    """A ``validation-comparison`` certificate: the claim U_val + |S - D| <= max_model_error."""
    if rule not in VALIDATION_RULES:
        raise ValueError(f"rule must be one of {VALIDATION_RULES}")
    cert = {"kind": "validation-comparison", "rule": rule, "simulation": _q(simulation),
            "data": _q(data), "uNum": _q(u_num), "uInput": _q(u_input), "uData": _q(u_data),
            "maxModelError": _q(max_model_error)}
    if quantity is not None:
        cert["quantity"] = quantity
    if units is not None:
        cert["units"] = units
    return cert


def cohort_errors(results: Sequence, relative: bool = False) -> list[list[float]]:
    """Errors of every case (rows) on every mesh but the last (columns) against the last, as
    floats: ``max |v - r|``, divided by ``max |r|`` when ``relative``. ``results[i][j]`` is
    the result of case i on mesh j: a number or a list of samples."""
    out = []
    for case in results:
        rows = [[float(x) for x in (r if isinstance(r, (list, tuple)) else [r])] for r in case]
        ref = rows[-1]
        norm = max(abs(x) for x in ref) if relative else 1.0
        out.append([max(abs(a - b) for a, b in zip(r, ref)) / norm for r in rows[:-1]])
    return out


def cohort_convergence_certificate(*, meshes: Sequence[str], mesh: str, results: Sequence,
                                   names: Sequence[str], max_error, max_cov=None,
                                   relative: bool = False, quantity: str | None = None,
                                   units: str | None = None) -> dict:
    """A ``cohort-convergence`` certificate: ``results[i][j]`` is the result of case
    ``names[i]`` on mesh ``meshes[j]`` (coarse to fine, the last the reference), a number or a
    list of samples; the claim is that every case's error on ``mesh`` is at most
    ``max_error`` (and their coefficient of variation at most ``max_cov``)."""
    def samples(r):
        return [_q(x) for x in (r if isinstance(r, (list, tuple)) else [r])]
    cert: dict = {"kind": "cohort-convergence", "meshes": list(meshes), "mesh": mesh,
                  "error": "relative" if relative else "absolute", "maxError": _q(max_error),
                  "cases": [{"name": n, "results": [samples(r) for r in case]}
                            for n, case in zip(names, results)]}
    if max_cov is not None:
        cert["maxCov"] = _q(max_cov)
    if quantity is not None:
        cert["quantity"] = quantity
    if units is not None:
        cert["units"] = units
    return cert


def paired_comparison(simulated: Sequence, measured: Sequence) -> dict:
    """RMS error, Pearson's correlation and bias (simulated minus measured) of paired values,
    as floats (the checker recomputes them exactly)."""
    s = [float(x) for x in simulated]
    m = [float(x) for x in measured]
    if len(s) != len(m) or not s:
        raise ValueError("simulated and measured must be nonempty and of the same length")
    n = len(s)
    d = [a - b for a, b in zip(s, m)]
    ms, mm = sum(s) / n, sum(m) / n
    cov = sum((a - ms) * (b - mm) for a, b in zip(s, m))
    vs = sum((a - ms) ** 2 for a in s)
    vm = sum((b - mm) ** 2 for b in m)
    r = cov / math.sqrt(vs * vm) if vs > 0 and vm > 0 else float("nan")
    return {"rms": math.sqrt(sum(x * x for x in d) / n), "pearson": r, "bias": sum(d) / n}


def paired_comparison_certificate(*, simulated: Sequence, measured: Sequence,
                                  max_rms=None, min_correlation=None,
                                  sites: Sequence[str] | None = None,
                                  quantity: str | None = None,
                                  units: str | None = None) -> dict:
    """A ``paired-comparison`` certificate: simulated and measured values at the same sites, with
    the claims RMS error <= ``max_rms`` and Pearson's r >= ``min_correlation`` (either or both;
    the thresholds are the user's). Values are written as exact fractions of what is given
    (pass ``Fraction`` or decimal strings to avoid binary floats)."""
    if len(simulated) != len(measured) or not simulated:
        raise ValueError("simulated and measured must be nonempty and of the same length")
    if max_rms is None and min_correlation is None:
        raise ValueError("give max_rms, min_correlation or both")
    pairs = []
    for i, (a, b) in enumerate(zip(simulated, measured)):
        p = {"simulated": _q(a), "measured": _q(b)}
        if sites is not None:
            p["site"] = sites[i]
        pairs.append(p)
    cert: dict = {"kind": "paired-comparison", "pairs": pairs}
    if max_rms is not None:
        cert["maxRms"] = _q(max_rms)
    if min_correlation is not None:
        cert["minCorrelation"] = _q(min_correlation)
    if quantity is not None:
        cert["quantity"] = quantity
    if units is not None:
        cert["units"] = units
    return cert


# NASA-STD-7009B (2024): factors of the M&S capability (4.2.1.8, [M&S 48]) and results
# (4.3.6.1, [M&S 31]) assessments, levels 0 to 4 (Appendix E labelling).
NASA_RULE = "nasa-std-7009b-2024"
NASA_CAPABILITY_FACTORS = (
    "M&S data pedigree", "M&S verification", "M&S validation",
    "M&S development technical review", "M&S development process/product management")
NASA_RESULTS_FACTORS = (
    "M&S use assessment", "M&S input pedigree", "M&S uncertainty characterization",
    "M&S results robustness", "M&S use/analysis technical review",
    "M&S use process/product management")


def nasa_credibility_certificate(*, assessment: str, application: str, assessed: Sequence,
                                 thresholds: Sequence,
                                 evidence: Sequence[tuple[int, str]] = ()) -> dict:
    """A ``nasa-credibility`` certificate: ``assessment`` is "capability" (5 factors) or
    "results" (6 factors); levels and project thresholds are whole numbers 0 to 4, in the order
    of ``NASA_CAPABILITY_FACTORS`` or ``NASA_RESULTS_FACTORS``."""
    if assessment not in ("capability", "results"):
        raise ValueError('assessment must be "capability" or "results"')
    cert = {"kind": "nasa-credibility", "rule": NASA_RULE, "assessment": assessment,
            "application": application, "assessed": [int(x) for x in assessed],
            "thresholds": [int(x) for x in thresholds]}
    if evidence:
        cert["evidence"] = [{"factor": int(f), "reference": ref} for f, ref in evidence]
    return cert


#: The FDA guidance "Assessing the Credibility of Computational Modeling and Simulation in
#: Medical Device Submissions" (United States, 17 November 2023), after ASME V&V 40.
FDA_2023_CREDIBILITY_RULE = "fda-2023-cmns-credibility"

_GRADES = {"low": 0, "medium": 1, "high": 2}
_RISKS = ["low", "low-medium", "medium", "medium-high", "high"]


def fda_2023_model_risk(influence: str, consequence: str) -> str:
    """Model risk of Figure 2 of the FDA 2023 guidance (3 x 3 grid read as the sum of the two
    grades; transcribed from the figure, not reviewed): "low" to "high" in five levels."""
    return _RISKS[_GRADES[influence] + _GRADES[consequence]]


def risk_informed_credibility_certificate(*, application: str, influence: str,
                                          consequence: str, factors: Sequence[dict],
                                          model_risk: str | None = None,
                                          context_of_use: str | None = None,
                                          risk_grid: Sequence[Sequence[int]] | None = None
                                          ) -> dict:
    """A ``risk-informed-credibility`` certificate (FDA 2023 guidance). ``factors``: dicts with
    ``name``, ``levels``, ``commensurate`` (the level commensurate with model risk, set by the
    project), ``goal`` and/or ``assessed``, optionally ``rationale`` and ``evidence`` (a list of
    references). ``model_risk`` defaults to that of Figure 2 (or of ``risk_grid``)."""
    if model_risk is None:
        model_risk = (_RISKS[risk_grid[_GRADES[influence]][_GRADES[consequence]]] if risk_grid
                      else fda_2023_model_risk(influence, consequence))
    cert = {"kind": "risk-informed-credibility", "rule": FDA_2023_CREDIBILITY_RULE,
            "application": application, "modelInfluence": influence,
            "decisionConsequence": consequence, "modelRisk": model_risk,
            "factors": [{k: v for k, v in f.items() if v is not None} for f in factors]}
    if context_of_use is not None:
        cert["contextOfUse"] = context_of_use
    if risk_grid is not None:
        cert["riskGrid"] = [list(map(int, r)) for r in risk_grid]
    return cert
