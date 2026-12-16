/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Machine.Fits.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Fits between holes and shafts (ISO 286)

A shaft goes into a hole. Neither is made exactly to size: each may be off by a small amount,
within limits named by a code. "H7" is a hole that may be 0 to 25 µm too big (at 40 mm);
"g6" is a shaft that may be 9 to 25 µm too small. The pair "H7/g6" is a *fit*.

The *clearance* is hole size minus shaft size. If it is always positive, the parts slide
(clearance fit). If always negative, the shaft must be pressed in (interference fit). In
between, either may happen (transition fit).

## Main definitions

* `Fits.bandEnds`, `Fits.band?`: the size bands of the table.
* `Fits.tolerances`: the catalog of common tolerances (`H7`, `g6`, …), 0 to 120 mm.
* `Fits.Fit`: the limits of a hole and a shaft (µm from the nominal size).
* `Fits.Fit.minClear`, `Fits.Fit.maxClear`: the smallest and largest clearance.
* `Fits.preferred`: the common fits, from loose to tight.

## Main statements

* `Fits.Fit.clearance_between`: **any hole and any shaft within their limits have a
  clearance between `minClear` and `maxClear`.**

## Source

The "Useful tolerances" table of the Wikipedia page "Engineering fit" (read 2026-12-09), which
cites P. Rapp, *Engineers Black Book*, 2nd ed., 2004, ISBN 0-9580571-1-7, p. 70. Values are in
mm there, in µm here. One cell is corrected: c11 for 6–10 mm reads −0.080/−0.205 on the page.
Its width (0.125) breaks the rule that every grade-11 tolerance of a band has the same width
(0.090 there), and the matching hole C11 reads +0.170/+0.080; so c11 is −0.080/−0.170. Every
other cell passes this width check. The list of common fits is the hole-basis list of ISO 286-1
as given on https://www.amesweb.info/fits-tolerances/preferred-tolerances-table.aspx. The
catalog is `secondary`: still to be checked against ISO 286-2.

## Tags

fit, tolerance, ISO 286, hole, shaft, clearance, interference, catalog

## Summary

- Contents: hole and shaft fits (H7/g6, …), 0 to 120 mm (catalog)
- Results: **any pair made within limits has a gap in the computed range**

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib.Fits

/-- **Any hole and shaft within their limits have a clearance between `minClear` and
`maxClear`.** `d` is the nominal size and `hole`, `shaft` the real sizes, in mm; the
clearance is in µm. -/
theorem Fit.clearance_between (f : Fit) {d hole shaft : ℚ}
    (hh : d + f.holeLo / 1000 ≤ hole ∧ hole ≤ d + f.holeHi / 1000)
    (hs : d + f.shaftLo / 1000 ≤ shaft ∧ shaft ≤ d + f.shaftHi / 1000) :
    f.minClear ≤ (hole - shaft) * 1000 ∧ (hole - shaft) * 1000 ≤ f.maxClear := by
  unfold Fit.minClear Fit.maxClear
  constructor <;> linarith [hh.1, hh.2, hs.1, hs.2]

end Englib.Fits
