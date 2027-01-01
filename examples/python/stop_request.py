"""Did the machine stop in time? A requirement with times, checked on a test log.

The requirement: whenever the stop button is pressed in the first five seconds, the speed is at
most 0.1 m/s within two seconds and stays there for one second. The log has a sample every 0.1 s.
The checker decides it twice: about the samples, and about every run through them in which the
speed changes no faster than 1.5 m/s^2, as the brake and the drive allow.

Topic: Control
Question: Did the machine stop within two seconds of the button, also between two log entries?
"""

from fractions import Fraction

from englib_cert import check, signal_requirement_certificate

TIMES = [Fraction(k, 10) for k in range(101)]
BUTTON = [1 if 20 <= k < 25 else 0 for k in range(101)]
SPEED = [Fraction(3, 2) if k < 20 else max(Fraction(0), Fraction(3, 2) - Fraction(k - 20, 10))
         for k in range(101)]

SLOW = {"op": "atMost", "signal": "speed", "value": Fraction(1, 10)}
REQUIREMENT = {"op": "always", "from": 0, "to": 5, "of": {
    "op": "implies",
    "if": {"op": "atLeast", "signal": "button", "value": 1},
    "then": {"op": "eventually", "from": 0, "to": 2,
             "of": {"op": "always", "from": 0, "to": 1, "of": SLOW}}}}


def certificate(rates=None) -> dict:
    return signal_requirement_certificate(TIMES, {"button": BUTTON, "speed": SPEED},
                                          REQUIREMENT, rates=rates)


def main() -> int:
    ok = True
    # a button is either up or down: between samples it may change as fast as the log can show
    for name, rates in (("at the samples", None),
                        ("between samples", {"button": 10, "speed": Fraction(3, 2)})):
        verdict = check([certificate(rates)])[0]
        print(f"{name}: {verdict.verdict if verdict.ok else verdict.error}")
        ok = ok and verdict.ok
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
