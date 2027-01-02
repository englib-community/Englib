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

**Conversions.** Temperatures in °C or °F, and gauges, do not start at zero, so they are not
factors: a quantity in such a unit may only appear in `conversions`, each saying that the code
computes `to = coefficient · from + offset`:

```json
{ "kind": "unit-consistency",
  "quantities": [ {"name": "t_c", "unit": "°C"}, {"name": "t_k", "unit": "K"},
                  {"name": "p_g", "unit": "barg"}, {"name": "p", "unit": "Pa"} ],
  "units": [ {"symbol": "barg", "value": 1, "unit": "bar", "offset": 1.01325} ],
  "equations": [],
  "conversions": [ {"from": "t_c", "to": "t_k", "coefficient": 1, "offset": 273.15},
                   {"from": "p_g", "to": "p", "coefficient": 100000, "offset": 101325} ] }
```

A difference of temperatures is written in `K` (or `°R`), which can be a factor. The `offset` of a
declared unit is where its 0 is, in `unit`: here the air pressure the gauge reads as zero.

Units are written with the symbols of the SI Brochure: `kg m s-2`, `km/h`, `W/(m2 K)`, `N·m`,
`m²`, `µs` (exponents follow the symbol, as `m2`, `s-1`, `s^-1` or `s⁻¹`; one `/` divides by
what follows; parentheses group). The catalogue is BIPM, *The International System of Units
(SI)*, 9th edition (2019), version 4.01 (June 2026), <https://doi.org/10.59161/AUEZ1291>:

* the base units (Table 2) and the 22 units with special names (Table 4); the degree Celsius
  only in conversions (`t/°C = T/K − 273.15`, §2.3.1); the radian and the steradian are the unit
  one;
* the prefixes of Table 7, on SI units and the gram, one prefix at a time;
* the non-SI units of Table 8 with an exact value and a symbol: `min`, `h`, `d`, `°`, `′`, `″`,
  `a`, `ha`, `b`, `l`, `L`, `t`, `Å`, `Gal`, `bar`, `au`, `eV`, `var`. Not the dalton (its value
  has an uncertainty), the nautical mile and the knot (no symbol), or the neper, bel and
  decibel (logarithmic).

From NIST Special Publication 811 (2008), Appendix B,
<https://doi.org/10.6028/NIST.SP.811e2008>, with their exact sizes: `in`, `ft`, `yd`, `mi`
(international), `nmi`, `knot`, `lb` (a mass), `oz`, `lbf`, `psi`, `hp` (550 ft·lbf/s), `galUS`
(the imperial gallon differs), `°R`, and in conversions `°F` (`T/K = (t/°F + 459.67)/1.8`).
`degC`, `degF` and `degR` may be written for `°C`, `°F` and `°R`. A certificate that declares
one of these symbols must give it this value.

A certificate may declare other `units` (`{"symbol": "rpm", "value": "1/30",
"pi": 1, "unit": "rad/s"}`) and other base units, `bases` (a bit, a currency). Sizes are exact
numbers `q · πᵉ`, so that degrees and revolutions convert exactly.

Proved for conversions (`Englib.UnitCheck.Conversion.physical`): what the code computes, read in
its unit, is the value read in the other. Proved (`Englib.UnitCheck.Term.physical`, `Englib.Cert.VerifiedUnitConsistency.physical`):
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
* Logarithmic units (neper, decibel) are not covered.
* The zero of a gauge, declared by the certificate, is its own: the air pressure on the day is not
  checked.

The Python producer `unit_consistency_certificate` assembles the certificate and raises
`UnitMismatch` at the first wrong term; `unit_factor("m/s", "km/h")` gives the exact
coefficient, `(Fraction(18, 5), 0)`. Example: `examples/python/units_motor_drive.py`.

**Inputs refused**: neither an equation nor a conversion.

Schema: [`schemas/unit-consistency.schema.json`](../../schemas/unit-consistency.schema.json);
authoritative definitions: `Englib/Core/UnitCheck/Defs.lean`, `Englib/Core/UnitCheck.lean`,
`Englib/Cert/Core/UnitCheck.lean`.
