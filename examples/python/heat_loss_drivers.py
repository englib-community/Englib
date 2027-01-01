"""Which number should be measured better before sizing a heat pump?

A house loses heat through 100 m2 of walls, 20 m2 of windows and by air exchange in 250 m3:
loss = difference of temperature x (100 U_wall + 20 U_window + 82.5 air changes per hour), in
watts. The two U-values (W/m2K), the air change rate and the design temperature difference (K)
are only known within ranges. The checker computes exactly how much of the variance of the loss
each one explains: the air change rate explains more than half, and the window U-value less than
3 %, even counted together with everything it interacts with. A blower-door test is worth more
than a better window data sheet.

Topic: Heating, buildings and comfort
Question: Which uncertain number drives the heat loss, and which one can be left as it is?
"""

from englib_cert import check, sobol_certificate

INPUTS = [("wall", "0.25", "0.45"), ("window", "1.1", "1.6"), ("air", "0.2", "1.0"),
          ("difference", 22, 26)]
LOSS = [(100, [1, 0, 0, 1]), (20, [0, 1, 0, 1]), ("82.5", [0, 0, 1, 1])]


def certificate() -> dict:
    return sobol_certificate(INPUTS, LOSS, [("air", "0.5", None), ("window", None, "0.03")])


def main() -> int:
    result = check([certificate()])[0]
    print(result.verdict if result.ok else result.error)
    return 0 if result.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
