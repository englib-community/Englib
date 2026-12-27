#!/usr/bin/env python3
"""Formulas with min, max and limits: a column that buckles, a limited command, a section class.

Everyday design formulas have corners: a factor that is never above 1, a command cut to the range of
its valve, a resistance that falls when the plates get thin. Write them with `min`, `max`, `abs` or
`np.clip`, as usual, and prove a claim for whole ranges of the inputs. All data are invented, except
the size of the steel section.

Usage:
    python3 formulas_with_limits.py

Question: Does my column hold its load at every height, also when the formula has min and max?
Topic: Start here
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))

import englib  # noqa: E402


def attempt(what, call):
    """Print the proof, or the exception."""
    try:
        print(f"PROVED      {what}: {call().summary}")
    except englib.EnglibError as e:
        print(f"{'FALSE' if isinstance(e, englib.Disproved) else 'NOT PROVED':12}{what}: {e}")


# 1. A steel column with a small initial bow, by the formula of Ayrton and Perry (1886)
# -------------------------------------------------------------------------------

AREA, INERTIA, MODULUS = 7808e-6, 2003e-8, 200.3e-6         # HEB 200, about its weak axis
YIELD, STIFFNESS = 235e6, 210e9


@englib.robust(load=(0.6e6, 0.8e6), height=(3, 4), low=1.2)
def reserve(load, height):
    """Resistance divided by the load. The bow is height/300; short columns do not buckle."""
    squash = AREA * YIELD
    slender = height * np.sqrt(squash / (STIFFNESS * INERTIA)) / np.pi
    bow = max(height - 1, 0) / 300 * AREA / MODULUS
    half = (1 + bow + slender**2) / 2
    factor = min(1, 1 / (half + np.sqrt(half**2 - slender**2)))
    return factor * squash / load


attempt("a column of 3 to 4 m", reserve.check)
attempt("the same with twice the reserve", lambda: englib.within(
    reserve, low=2, load=(0.6e6, 0.8e6), height=(3, 4)))

# 2. A command that is cut to the range of its valve
# --------------------------------------------------------------------------------------


def command(error, speed):
    """Opening of a valve, from -2 to 2 mm."""
    return np.clip(3 * error - 0.5 * speed, -2, 2)


attempt("the command stays in its range", lambda: englib.prove(
    command, lambda u: abs(u) <= 2, error=(-5, 5), speed=(-10, 10)))

# 3. A steel section that loses resistance when its plates are thin
# -------------------------------------------------------------------------------


@englib.robust(width=(0.08, 0.10), thick=(0.006, 0.010), stress=(180e6, 220e6), high=1)
def use(width, thick, stress):
    """Moment of 80 kN m over the resistance, which goes from plastic (width/thick up to 10) down to
    elastic (from 14) on a straight line."""
    thin = np.clip((width / thick - 10) / 4, 0, 1)
    return 80e3 / ((642.5e-6 - 72.9e-6 * thin) * stress)


attempt("the section carries the moment", use.check)
