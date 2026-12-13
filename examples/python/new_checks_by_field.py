#!/usr/bin/env python3
"""One small example per field for the newer checkers: fault trees (`fault-tree`), natural
frequencies kept out of bands (`frequency-bands`), finite element error bounds on a bar
(`bar-error`) and systems of equations (`equations`). All data are invented, and each example
says what it proves. Nothing here says that a real device or structure is safe.

Usage:
    python3 new_checks_by_field.py            # build, check, print a summary
    python3 new_checks_by_field.py --write    # also refresh examples/certificates/

Question: One small example per field for the newer checks
Topic: Several fields at once
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, all_of, any_of, bar_error_certificate, check, event,
                         equations_certificate, fault_tree_certificate,
                         frequency_bands_certificate, inp, sin)


# ---------------------------------------------------------------- helpers

def bar_solve(a, c, load, length, n, left, right):
    """Linear finite elements for -a u'' + c u = load(x) on n equal elements (a plain Galerkin
    program in floats, standing in for any finite element code)."""
    a, c = float(a), float(c)
    coeffs = [float(q) for q in load]

    def f(x):
        return sum(q * x ** k for k, q in enumerate(coeffs))

    h = float(length) / n
    xs = [F(length) * i / n for i in range(n + 1)]
    size = n + 1
    A = [[0.0] * size for _ in range(size)]
    b = [0.0] * size
    gauss = [(-0.7745966692414834, 5 / 9), (0.0, 8 / 9), (0.7745966692414834, 5 / 9)]
    for e in range(n):
        x0 = float(xs[e])
        for i in (0, 1):
            for j in (0, 1):
                same = i == j
                A[e + i][e + j] += (a / h) * (1 if same else -1) + c * h * (2 if same else 1) / 6
            for g, w in gauss:
                x = x0 + h * (1 + g) / 2
                shape = (1 - g) / 2 if i == 0 else (1 + g) / 2
                b[e + i] += w * h / 2 * f(x) * shape
    for i, v in ((0, float(left)), (n, float(right))):
        for j in range(size):
            b[j] -= A[j][i] * v
            A[j][i] = 0.0
            A[i][j] = 0.0
        A[i][i] = 1.0
        b[i] = v
    for i in range(size):
        for j in range(i + 1, size):
            m = A[j][i] / A[i][i]
            if m:
                for k in range(i, size):
                    A[j][k] -= m * A[i][k]
                b[j] -= m * b[i]
    u = [0.0] * size
    for i in reversed(range(size)):
        u[i] = (b[i] - sum(A[i][j] * u[j] for j in range(i + 1, size))) / A[i][i]
    u[0], u[-1] = F(left), F(right)
    return xs, u


def bar(*, a, c=0, load, length, n, left, right, tol):
    xs, u = bar_solve(a, c, load, length, n, left, right)
    return bar_error_certificate(a=a, c=c, load=load, nodes=xs, values=u, tol=tol)


def chain(masses, springs):
    """Stiffness and mass matrices of masses in a line; spring 0 ties mass 0 to the ground."""
    n = len(masses)
    K = [[0] * n for _ in range(n)]
    for i, k in enumerate(springs):
        K[i][i] += k
        if i > 0:
            K[i - 1][i - 1] += k
            K[i - 1][i] -= k
            K[i][i - 1] -= k
    M = [[masses[i] if i == j else 0 for j in range(n)] for i in range(n)]
    return K, M


def hz(rpm):
    return F(rpm) / 60


# ---------------------------------------------------------------- examples (field: certificate)

GOOD = {}
BAD = {}

# Aerospace: loss of pitch control in one flight hour needs both hydraulic systems lost, or all
# three flight computers lost. Is it below 1e-7?
GOOD["field_aerospace_pitch_control"] = fault_tree_certificate(
    events=[("hydraulic A", F(1, 10**4), F(2, 10**4)), ("hydraulic B", F(1, 10**4), F(2, 10**4)),
            ("computer 1", F(1, 10**4), F(3, 10**4)), ("computer 2", F(1, 10**4), F(3, 10**4)),
            ("computer 3", F(1, 10**4), F(3, 10**4))],
    top=any_of(all_of(event(0), event(1)), all_of(event(2), event(3), event(4))),
    limit=F(1, 10**7))

# Automotive: total loss of braking in a year: both brake circuits fail, or the pedal linkage.
GOOD["field_automotive_brakes"] = fault_tree_certificate(
    events=[("front circuit", F(1, 1000), F(2, 1000)), ("rear circuit", F(1, 1000), F(2, 1000)),
            ("pedal linkage", F(1, 10**7), F(1, 10**6))],
    top=any_of(all_of(event(0), event(1)), event(2)), limit=F(1, 10**5))

# Biomedical: oxygen between two capillaries 100 µm apart (D c'' = consumption, c = 40 mmHg at
# both). Is the finite element answer (50 elements) within 0.5 mmHg everywhere?
GOOD["field_biomedical_tissue_oxygen"] = bar(
    a=2000, load=[-20], length=100, n=50, left=40, right=40, tol=F(1, 2))

# Building: a floor (two lumped masses, kg; springs, N/m) must have no natural frequency below
# 1 Hz, and none between 1.5 and 2.5 Hz (the pace of walking).
K_FLOOR, M_FLOOR = chain([6000, 6000], [5_000_000, 3_000_000])
GOOD["field_building_floor"] = frequency_bands_certificate(
    K=K_FLOOR, M=M_FLOOR, above=1, bands=[(F(15, 10), F(25, 10))])
BAD["field_building_floor_soft"] = frequency_bands_certificate(
    K=K_FLOOR, M=M_FLOOR, above=1, bands=[(F(15, 10), 6)])

# Chemical: reaction and diffusion in a catalyst slab (-D c'' + k c = 0, c = 1 at both faces,
# lengths in mm). Is the finite element answer (100 elements) within 0.02 everywhere?
GOOD["field_chemical_catalyst_slab"] = bar(
    a=1, c=4, load=[0], length=2, n=100, left=1, right=1, tol=F(2, 100))

# Civil: sag of a cable under a drifted snow load (-T y'' = w(x), y = 0 at both supports;
# T in kN, w in kN/m rising from 1 to 3 across 40 m). Within 2 cm with 80 elements?
GOOD["field_civil_cable_sag"] = bar(
    a=500, load=[1, F(1, 20)], length=40, n=80, left=0, right=0, tol=F(2, 100))

# Communications: a site goes off air in a year if both the fibre and the radio backup are cut,
# or both the mains and the battery fail.
GOOD["field_communications_site"] = fault_tree_certificate(
    events=[("fibre cut", F(1, 20), F(1, 10)), ("radio backup", F(1, 100), F(2, 100)),
            ("mains", F(1, 10), F(2, 10)), ("battery", F(1, 200), F(1, 100))],
    top=any_of(all_of(event(0), event(1)), all_of(event(2), event(3))), limit=F(5, 1000))

# Control: a pendulum held by a proportional controller, k (r - θ) = m g l sin θ. For every
# set point r in [0.2, 0.4] rad, there is exactly one resting angle near the set point.
TH, R = inp(0), inp(1)
GOOD["field_control_pendulum"] = equations_certificate(
    equations=[50 * (R - TH) - F(981, 100) * sin(TH)],
    unknowns=[("angle rad", F(25, 100))], parameters=[("set point rad", F(2, 10), F(4, 10))])

# Electrical: a substation loses supply in a year if both transformers fail, or both incoming
# lines are lost.
GOOD["field_electrical_substation"] = fault_tree_certificate(
    events=[("transformer 1", F(1, 100), F(2, 100)), ("transformer 2", F(1, 100), F(2, 100)),
            ("line 1", F(2, 100), F(5, 100)), ("line 2", F(2, 100), F(5, 100))],
    top=any_of(all_of(event(0), event(1)), all_of(event(2), event(3))), limit=F(3, 1000))

# Electronics: a circuit board on its mounts (two masses, kg; springs, N/m) must keep its natural
# frequencies out of the fan's 40 to 60 Hz.
K_PCB, M_PCB = chain([F(2, 10), F(1, 10)], [60_000, 40_000])
GOOD["field_electronics_board"] = frequency_bands_certificate(
    K=K_PCB, M=M_PCB, bands=[(40, 60)])

# Engineering practice: a delivery is late if both the supplier and the backup supplier are late,
# or the permit is refused.
GOOD["field_practice_delivery"] = fault_tree_certificate(
    events=[("supplier late", F(1, 10), F(2, 10)), ("backup late", F(1, 10), F(3, 10)),
            ("permit refused", F(1, 100), F(2, 100))],
    top=any_of(all_of(event(0), event(1)), event(2)), limit=F(1, 10))

# Environmental: a pollutant in a lake channel between two basins (dispersion and decay,
# -D c'' + k c = source; c fixed in the basins; km, mg/L). Within 0.05 mg/L with 25 elements?
GOOD["field_environmental_channel"] = bar(
    a=2, c=F(1, 2), load=[F(1, 2)], length=5, n=25, left=2, right=1, tol=F(5, 100))

# Environmental biotechnology: a chemostat (Monod growth). For every dilution rate D in
# [0.2, 0.3] per hour, there is exactly one working steady state near the guess:
# D = mu_max S / (Ks + S) and X = Y (S0 - S).
S, X, D = inp(0), inp(1), inp(2)
GOOD["field_env_biotech_chemostat"] = equations_certificate(
    equations=[D * (2 + S) - F(5, 10) * S, X - F(5, 10) * (20 - S)],
    unknowns=[("substrate g/L", F(16, 10)), ("biomass g/L", F(92, 10))],
    parameters=[("dilution 1/h", F(2, 10), F(3, 10))])

# Finance: the yield of a 3-year bond (coupon 5, face 100). For every price in [98, 102],
# exactly one yield solves price = 5/(1+y) + 5/(1+y)^2 + 105/(1+y)^3.
Y, PRICE = inp(0), inp(1)
GOOD["field_finance_bond_yield"] = equations_certificate(
    equations=[5 / (1 + Y) + 5 / (1 + Y) ** 2 + 105 / (1 + Y) ** 3 - PRICE],
    unknowns=[("yield", F(5, 100))], parameters=[("price", 98, 102)])

# Fluids and heat: a pin between two hot walls, cooled by air (-kA T'' + hP T = hP T_air;
# T = 100 and 80 C at the walls, m). Within 0.2 C with 60 elements?
GOOD["field_fluids_pin"] = bar(
    a=F(1, 2), c=3, load=[60], length=F(3, 10), n=60, left=100, right=80, tol=F(2, 10))

# Geomatics: a position from two measured distances to known points (0, 0) and (100, 0), m.
# For every distance in its error range, exactly one position lies in the box north of the
# baseline.
PX, PY, R1, R2 = inp(0), inp(1), inp(2), inp(3)
GOOD["field_geomatics_trilateration"] = equations_certificate(
    equations=[PX * PX + PY * PY - R1 * R1, (PX - 100) ** 2 + PY * PY - R2 * R2],
    unknowns=[("east m", 40), ("north m", 50)],
    parameters=[("distance 1 m", F(64010, 1000), F(64040, 1000)),
                ("distance 2 m", F(78090, 1000), F(78120, 1000))])

# Industrial biotechnology: a batch is lost if it is contaminated, or both agitators fail, or
# both the temperature control and its alarm fail.
GOOD["field_industrial_biotech_batch"] = fault_tree_certificate(
    events=[("contamination", F(1, 1000), F(3, 1000)), ("agitator", F(1, 100), F(2, 100)),
            ("standby agitator", F(2, 100), F(5, 100)), ("temperature control", F(1, 100),
                                                         F(3, 100)),
            ("alarm", F(1, 100), F(2, 100))],
    top=any_of(event(0), all_of(event(1), event(2)), all_of(event(3), event(4))),
    limit=F(1, 100))

# Manufacturing: a machine-tool column (two masses, kg; springs, N/m) must keep its natural
# frequencies out of the spindle's 6,000 to 9,000 rpm, with 10 % margins.
K_COL, M_COL = chain([400, 200], [3_200_000_000, 1_200_000_000])
GOOD["field_manufacturing_column"] = frequency_bands_certificate(
    K=K_COL, M=M_COL, bands=[(hz(6000) * F(9, 10), hz(9000) * F(11, 10))])

# Maritime: a ship loses propulsion if both engines fail, or the shaft, or both fuel pumps.
# Without the assumption of independent failures (a common cause, such as bad fuel, could stop
# both engines), the same tree cannot be shown below the limit.
SHIP = [("engine 1", F(1, 100), F(3, 100)), ("engine 2", F(1, 100), F(3, 100)),
        ("shaft", F(1, 10**5), F(1, 10**4)), ("fuel pump A", F(1, 100), F(2, 100)),
        ("fuel pump B", F(1, 100), F(2, 100))]
SHIP_TOP = any_of(all_of(event(0), event(1)), event(2), all_of(event(3), event(4)))
GOOD["field_maritime_propulsion"] = fault_tree_certificate(
    events=SHIP, top=SHIP_TOP, limit=F(2, 1000))
BAD["field_maritime_propulsion_common_cause"] = fault_tree_certificate(
    events=SHIP, top=SHIP_TOP, limit=F(2, 1000), independent=False)

# Materials: hydrogen in a steel wall, made at a steady rate and trapped (-D c'' + k c = g;
# c = 0 at both faces; mm). Within 0.01 with 160 elements?
GOOD["field_materials_hydrogen"] = bar(
    a=1, c=2, load=[1], length=4, n=160, left=0, right=0, tol=F(1, 100))

# Nanotechnology: a MEMS sensor of two masses on springs must keep its natural frequencies out
# of 5 to 8 kHz. Masses (kg) and stiffnesses (N/m) are both multiplied by 10^9; their ratio,
# which sets the frequencies, does not change.
K_MEMS, M_MEMS = chain([1, 1], [400_000, 1_000_000])
GOOD["field_nanotechnology_mems"] = frequency_bands_certificate(
    K=K_MEMS, M=M_MEMS, bands=[(5000, 8000)])

# Nuclear: temperature across a fuel plate cooled on both faces (-k T'' = q, T = 90 C at both
# faces; mm, W/mm³ and W/(mm K)). Within 1 C with 10 elements?
GOOD["field_nuclear_fuel_plate"] = bar(
    a=F(2, 100), load=[F(5, 100)], length=F(15, 10), n=10, left=90, right=90, tol=1)
BAD["field_nuclear_fuel_plate_coarse"] = bar(
    a=F(2, 100), load=[F(5, 100)], length=F(15, 10), n=2, left=90, right=90, tol=F(1, 10))

# Other engineering: a lift traps its passengers if both the main drive and the emergency
# lowering fail, or the door controller fails.
GOOD["field_other_lift"] = fault_tree_certificate(
    events=[("main drive", F(1, 100), F(2, 100)), ("emergency lowering", F(1, 1000),
                                                    F(5, 1000)),
            ("door controller", F(1, 10**4), F(5, 10**4))],
    top=any_of(all_of(event(0), event(1)), event(2)), limit=F(1, 1000))

# Resources: a mine loses ventilation if both fans fail, or both the grid and the generator.
GOOD["field_resources_ventilation"] = fault_tree_certificate(
    events=[("fan A", F(1, 100), F(2, 100)), ("fan B", F(1, 100), F(2, 100)),
            ("grid", F(5, 100), F(1, 10)), ("generator", F(1, 100), F(3, 100))],
    top=any_of(all_of(event(0), event(1)), all_of(event(2), event(3))), limit=F(5, 1000))


def main() -> int:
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
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
