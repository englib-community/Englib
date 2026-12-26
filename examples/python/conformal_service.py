#!/usr/bin/env python3
"""Promises for a model in service: by class, by region, per input, on a loss. Invented data.

Usage:
    python3 conformal_service.py            # build, check, print a summary
    python3 conformal_service.py --write    # also refresh examples/certificates/

Question: Does my model keep its promises for a rare class, at night, and on an unusual input?
Topic: How wrong can a computer model be?

An inspection model names the defect in a picture. Its prediction sets are calibrated for each
class and for each operating region (day, night). A second score, the distance of a picture from
the training data, raises an alarm for unusual pictures. Last, the detection threshold is chosen
so that the share of defects overlooked stays below 10% on average (conformal risk control).
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, conformal_alarm_certificate,
                         conformal_groups_certificate, conformal_risk_control_certificate,
                         group_threshold)

_rng = random.Random(7)
RISK = F(1, 10)


def scores(n: int, scale: float) -> list[F]:
    """Invented scores of the true answers, between 0 and 1: larger for a harder group."""
    return [F(min(999, round(1000 * _rng.expovariate(1 / scale))), 1000) for _ in range(n)]


# --- by class: "crack" is rare and hard, "stain" has too few items for a threshold ---
CLASSES = {"scratch": scores(60, 0.15), "crack": scores(19, 0.4), "stain": scores(5, 0.2)}
BY_CLASS = conformal_groups_certificate(by="class", groups=CLASSES, risk=RISK, tests=[
    ([F(1, 20), F(99, 100), F(24, 25)], None, 0), ([F(3, 5), F(11, 20), F(17, 20)], None, 1)])
# --- by region: the same model is less sure at night ---
REGIONS = {"day": scores(50, 0.12), "night": scores(30, 0.35)}
BY_REGION = conformal_groups_certificate(by="region", groups=REGIONS, risk=RISK, tests=[
    ([F(1, 5), F(1, 2), F(3, 2)], "day", 0), ([F(1, 5), F(1, 2), F(3, 2)], "night", 1)])
# --- an alarm for unusual pictures, 5% false alarms per picture in each region ---
DISTANCE = {"day": scores(60, 0.2), "night": scores(40, 0.3)}
ALARM = conformal_alarm_certificate(groups=DISTANCE, risk=F(1, 20), inputs=[
    (F(1, 10), "day"), (F(93, 100), "day"), (F(4, 5), "night"), (F(1, 5), "night"), (2, "night")])
# --- the share of the defects of a picture that is overlooked, as the threshold is lowered ---
SENSITIVITY = [F(k, 20) for k in range(11)]


def overlooked() -> list[F]:
    """The share of the (1 to 4) defects of a picture missed at each sensitivity."""
    defects = [_rng.random() ** 3 / 2 for _ in range(_rng.randint(1, 4))]
    return [F(sum(d > s for d in defects), len(defects)) for s in SENSITIVITY]


LOSSES = [overlooked() for _ in range(40)]
CONTROL = conformal_risk_control_certificate(losses=LOSSES, risk=RISK, bound=1,
                                             parameters=SENSITIVITY)

GOOD = {"conformal_groups_class": BY_CLASS, "conformal_groups_region": BY_REGION,
        "conformal_alarm": ALARM,
        "conformal_alarm_one_group": conformal_alarm_certificate(
            groups={"all": DISTANCE["day"]}, risk=F(1, 20), inputs=[(F(3, 10), "all")]),
        "conformal_risk_control": CONTROL,
        "conformal_risk_control_last": {**CONTROL, "chosen": 10}}

# one threshold for all the regions together: too low for the night
_POOLED = group_threshold(REGIONS["day"] + REGIONS["night"], RISK)
_GROWS = json.loads(json.dumps(CONTROL))
_GROWS["losses"][3] = [0, 0, "1/2"] + [0] * 8
BAD = {
    "conformal_groups_pooled": conformal_groups_certificate(
        by="region", groups=REGIONS, risk=RISK, thresholds={n: _POOLED for n in REGIONS}),
    # five items cannot support 90%
    "conformal_groups_few": conformal_groups_certificate(
        by="class", groups=CLASSES, risk=RISK, thresholds={"stain": 1}),
    "conformal_groups_wrong_set": {**BY_REGION, "tests": [
        {**BY_REGION["tests"][1], "set": [0]}]},
    # the alarm of the unusual picture left out; a threshold below the rank
    "conformal_alarm_hidden": {**ALARM, "alarms": ALARM["alarms"][1:]},
    "conformal_alarm_low": conformal_alarm_certificate(
        groups=DISTANCE, risk=F(1, 20), thresholds={"night": F(1, 2)}),
    "conformal_alarm_no_group": {**ALARM, "inputs": [{"score": 0.5}], "alarms": []},
    # a parameter too early; a loss that grows; a last value that still loses too much
    "conformal_risk_control_early": {**CONTROL, "chosen": CONTROL["chosen"] - 1},
    "conformal_risk_control_grows": _GROWS,
    "conformal_risk_control_no_safe_value": {
        **CONTROL, "losses": [r[:2] for r in CONTROL["losses"]], "chosen": 1,
        "parameters": CONTROL["parameters"][:2]},
}


def main() -> int:
    for cert in (BY_CLASS, BY_REGION, ALARM):
        print({g["name"]: g.get("threshold") for g in cert["groups"]},
              [t["set"] for t in cert.get("tests", [])] or cert.get("alarms"))
    print(f"all regions together: {_POOLED}; sensitivity {CONTROL['parameters'][CONTROL['chosen']]}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
