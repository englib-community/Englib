#!/usr/bin/env python3
"""A risk-informed credibility plan for a cardiac model (FDA 2023 guidance, after ASME V&V 40).

A hypothetical cardiac electrophysiology and mechanics model is used, together with bench
tests, to answer a question about a device. Model influence is medium (the bench tests also
inform the decision) and the decision consequence low, so the model risk of Figure 2 of the
guidance is low-medium. Each credibility factor has a gradation, the level the project deems
commensurate with that risk, a goal or an assessed level, and its evidence: Englib certificates
for code verification (the FDA cardiac test problems, with and without bath, and the Guccione
law routine) and for the quantities read off the traces. One factor is planned below its
commensurate level with a rationale, as the guidance asks (Step 5.3). A copy without that
rationale is refused, and so is one claiming the model risk is low.

The application, the levels and the rationale are illustrative: this is about checking that a
plan is consistent, not about any real device.

Usage:
    python3 cardiac_credibility_plan.py            # check, print a summary
    python3 cardiac_credibility_plan.py --write    # also refresh examples/certificates/

Question: Is my credibility plan consistent with its model risk?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, risk_informed_credibility_certificate

#: Numerical code verification, the gradation of Figure 3 of the guidance: (1) not performed,
#: (2) compared to another verified code, (3) discretization error against an exact solution,
#: (4) observed order of accuracy compared to the formal order.
FACTORS = [
    {"name": "Numerical code verification", "levels": 4, "commensurate": 3, "goal": 4,
     "assessed": 4,
     "evidence": ["valid_cardiac_ep_convergence.json", "valid_cardiac_bath_convergence.json",
                  "valid_guccione_stress_land_problem1.json"]},
    {"name": "Discretization error", "levels": 3, "commensurate": 2, "goal": 2, "assessed": 2,
     "evidence": ["valid_cardiac_bath_convergence_shifted.json"]},
    {"name": "Use error", "levels": 3, "commensurate": 2, "goal": 2, "assessed": 2,
     "evidence": ["valid_activation_times_cable.json"]},
    {"name": "Test samples", "levels": 5, "commensurate": 3, "goal": 2,
     "rationale": "the bench tests use the samples of the device family; the question of "
                  "interest does not depend on sample-to-sample variation"},
    {"name": "Model form", "levels": 4, "commensurate": 2, "goal": 3},
]


def certificate(factors=FACTORS, **kw) -> dict:
    return risk_informed_credibility_certificate(
        application="hypothetical cardiac model supporting a device question (illustrative)",
        context_of_use="illustrative", influence="medium", consequence="low",
        factors=factors, **kw)


def main() -> int:
    no_rationale = copy.deepcopy(FACTORS)
    del no_rationale[3]["rationale"]
    good = {"risk_informed_credibility_cardiac": certificate()}
    bad = {"risk_informed_credibility_no_rationale": certificate(no_rationale),
           "risk_informed_credibility_risk": certificate(model_risk="low")}
    results = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:220]}")
    ok = all(r.ok for r in results[:len(good)]) and not any(r.ok for r in results[len(good):])
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
