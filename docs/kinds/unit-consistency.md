# Units in equations: consistent dimensions, exact conversions

| `kind` | Claim |
|---|---|
| `"unit-consistency"` | every equation of a program has the same dimension on both sides, and every coefficient is the one its units require |

Code computes with plain numbers, each standing for a quantity in some unit. Mixing kilometres
and metres, degrees and radians, or kW and W gives wrong numbers with the right dimension, which
a check of dimensions alone does not see. The certificate checks both: for each term of each
equation, the dimensions agree, and the coefficient written in the code is exactly the
conversion its units require (times the physical constant the term stands for, if any).

The certificate gives the `quantities` (a `name` and the `unit` its number is in) and the
`equations` (`lhs`, a quantity, and `terms`). A term is `coefficient · π^pi · Π quantity^power`
(exact fractions; `power` 1 by default); it may stand for a physical `constant` (`value`, `pi`,
`unit`: `½` in `½ m v²`, standard gravity in `m g`), and may allow a relative `tolerance` on its
coefficient, for a literal rounded in the code (`0.10471976` for `π/30`). A sum is right when
each of its terms is.

Units are written with the symbols of the SI Brochure: `kg m s-2`, `km/h`, `W/(m2 K)`, `N·m`,
`m²`, `µs` (exponents follow the symbol, as `m2`, `s-1`, `s^-1` or `s⁻¹`; one `/` divides by
what follows; parentheses group). The catalogue is BIPM, *The International System of Units
(SI)*, 9th edition (2019), version 4.01 (June 2026), <https://doi.org/10.59161/AUEZ1291>:

* the base units (Table 2) and the 22 units with special names (Table 4), except the degree
  Celsius: a Celsius temperature is not a multiple of the kelvin (`t/°C = T/K − 273.15`,
  §2.3.1); the radian and the steradian are the unit one;
* the prefixes of Table 7, on SI units and the gram, one prefix at a time;
* the non-SI units of Table 8 with an exact value and a symbol: `min`, `h`, `d`, `°`, `′`, `″`,
  `a`, `ha`, `b`, `l`, `L`, `t`, `Å`, `Gal`, `bar`, `au`, `eV`, `var`. Not the dalton (its value
  has an uncertainty), the nautical mile and the knot (no symbol), or the neper, bel and
  decibel (logarithmic).

A certificate may declare other `units` (`{"symbol": "rpm", "value": "1/30",
"pi": 1, "unit": "rad/s"}`) and other base units, `bases` (a bit, a currency). Sizes are exact
numbers `q · πᵉ`, so that degrees and revolutions convert exactly.

Proved (`Englib.UnitCheck.Term.physical`, `Englib.Cert.VerifiedUnitConsistency.physical`):
**for all numbers of the quantities in their units, each term computed by the code, times the
size of its left side's unit, is the physical term in coherent SI units**: exactly, or within
the relative tolerance stated (a coefficient without `π` is compared with one with `π` through
20-decimal bounds of `π`); and **the dimensions of each term and its left side agree**.

A refusal names the term: `equations[3] (power), term 0: the coefficient is 1, the units require
1/1000`, or `equations[5] (pressure), term 0: its dimension is s-2 kg, the left side's s-2 m-1
kg` (dimensions in base units, in the order of Table 2).

What it does not say:

* The equations and units are those of the code: that they are is not checked.
* The sizes of units declared by the certificate are its own: the checker shows that some were
  declared, and does not check them.
* Affine conversions (degrees Celsius, gauge pressures) and logarithmic units are not covered.

The Python producer `unit_consistency_certificate` assembles the certificate and raises
`UnitMismatch` at the first wrong term; `unit_factor("m/s", "km/h")` gives the exact
coefficient, `(Fraction(18, 5), 0)`. Example: `examples/python/units_motor_drive.py`.

**Inputs refused**: no equation.

Schema: [`schemas/unit-consistency.schema.json`](../../schemas/unit-consistency.schema.json);
authoritative definitions: `Englib/Core/UnitCheck/Defs.lean`, `Englib/Core/UnitCheck.lean`,
`Englib/Cert/Core/UnitCheck.lean`.
