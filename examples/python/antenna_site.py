"""Where is the cheapest place for a junction box, and can no place be cheaper?

Cables run from a junction box to three cabinets at (0, 0), (8, 0) and (4, 3), in metres, and
every metre costs the same. Finding the place with the least total length is a second-order cone
program: a length t_i at least the distance to cabinet i, and the sum of the t_i as small as
possible. A box at (4, 2.3) needs less than 9.9285 m. The dual of the program, three directions
of length at most 1 that cancel, shows that no place needs less than 9.928 m.

Topic: Electrical power and wiring
Question: Can any place for the junction box need less cable than the one chosen?
"""

from fractions import Fraction

from englib_cert import check, cone_program_certificate

CABINETS = [(0, 0), (8, 0), (4, 3)]


def certificate() -> dict:
    # coordinates: the box (px, py) as differences of nonnegative numbers, then (t, dx, dy)
    # for each cabinet in a second-order cone
    cones = [("nonneg", 4)] + [("soc", 3)] * 3
    cost = [0] * 4 + [1, 0, 0] * 3
    rows = []
    for i, (cx, cy) in enumerate(CABINETS):
        for axis, corner in enumerate((cx, cy)):
            d = 4 + 3 * i + 1 + axis
            rows.append(({d: 1, 2 * axis: 1, 2 * axis + 1: -1}, corner))  # d + p = cabinet
    # The dual: for each cabinet a direction of length at most 1, and the three cancel.
    half, side = Fraction(1, 2), Fraction(866, 1000)  # at most sqrt(3) / 2
    dual = [-side, -half, side, -half, 0, 1]
    # The box at (4, 2.3), with the distances rounded up.
    height, far = Fraction(23, 10), Fraction(46142, 10000)  # at least sqrt(4 * 4 + 2.3 * 2.3)
    point = [4, 0, height, 0, far, -4, -height, far, 4, -height, 3 - height, 0, 3 - height]
    return cone_program_certificate(cones, cost, rows, dual=dual, point=point)


def main() -> int:
    result = check([certificate()])[0]
    print(result.verdict if result.ok else result.error)
    return 0 if result.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
