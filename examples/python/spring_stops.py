"""Will the mass ever hit the stops? A barrier certificate for a stiffening spring.

A mass on a damped spring that gets stiffer the further it moves, ``x'' = -x - x^3 - x'``, is let
go anywhere with position and speed within 0.5 of rest. Stops stand at ``x = -2`` and ``x = 2``.
Simulating some starts shows that those runs stay away from the stops. The certificate shows it
for every start and all time.

Topic: Vibration
Question: Does a mass on a spring, let go near rest, ever reach the stops?
"""

from englib_cert import barrier_certificate, check

F = [{(0, 1): 1}, {(1, 0): -1, (3, 0): -1, (0, 1): -1}]
START = [[{(0, 0): "1/4", (2, 0): -1, (0, 2): -1}]]
STOPS = [[{(1, 0): 1, (0, 0): -2}], [{(1, 0): -1, (0, 0): -2}]]


def certificate() -> dict:
    return barrier_certificate(F, START, STOPS, degree=4)


def main() -> int:
    verdict = check([certificate()])[0]
    print(verdict)
    return 0 if verdict.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
