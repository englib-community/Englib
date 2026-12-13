/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog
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

/-- The upper ends of the size bands (mm). A size is in a band when it is above the end of the
band before and at most this end. -/
def bandEnds : List ℕ := [3, 6, 10, 18, 24, 30, 40, 50, 65, 80, 100, 120]

/-- The band of a size `d` (mm), if the table covers it (`0 < d ≤ 120`). -/
def band? (d : ℚ) : Option ℕ :=
  if d ≤ 0 then none else bandEnds.findIdx? fun (e : ℕ) => decide (d ≤ (e : ℚ))

/-- A tolerance: in each band, the largest and smallest deviation from the nominal size (µm).
Holes are named in capitals (`H7`), shafts in small letters (`g6`). -/
structure Tolerance where
  /-- `(upper, lower)` deviation in each band, in µm. -/
  devs : List (ℤ × ℤ)
  deriving DecidableEq, Repr

/-- The deviations `(upper, lower)` of a tolerance at size `d` (µm), if covered. -/
def Tolerance.at? (t : Tolerance) (d : ℚ) : Option (ℤ × ℤ) := (band? d).bind fun i => t.devs[i]?

/-- The rows of the table, in µm: for each tolerance, `(upper, lower)` in each band. -/
def rows : List (String × List (ℤ × ℤ)) := [
  ("c11", [(-60, -120), (-70, -145), (-80, -170), (-95, -205), (-110, -240), (-110, -240),
    (-120, -280), (-130, -290), (-140, -330), (-150, -340), (-170, -390), (-180, -400)]),
  ("d9", [(-20, -45), (-30, -60), (-40, -76), (-50, -93), (-65, -117), (-65, -117),
    (-80, -142), (-80, -142), (-100, -174), (-100, -174), (-120, -207), (-120, -207)]),
  ("f7", [(-6, -16), (-10, -22), (-13, -28), (-16, -34), (-20, -41), (-20, -41),
    (-25, -50), (-25, -50), (-30, -60), (-30, -60), (-36, -71), (-36, -71)]),
  ("g6", [(-2, -8), (-4, -12), (-5, -14), (-6, -17), (-7, -20), (-7, -20),
    (-9, -25), (-9, -25), (-10, -29), (-10, -29), (-12, -34), (-12, -34)]),
  ("h6", [(0, -6), (0, -8), (0, -9), (0, -11), (0, -13), (0, -13),
    (0, -16), (0, -16), (0, -19), (0, -19), (0, -22), (0, -22)]),
  ("h7", [(0, -10), (0, -12), (0, -15), (0, -18), (0, -21), (0, -21),
    (0, -25), (0, -25), (0, -30), (0, -30), (0, -35), (0, -35)]),
  ("h9", [(0, -25), (0, -30), (0, -36), (0, -43), (0, -52), (0, -52),
    (0, -62), (0, -62), (0, -74), (0, -74), (0, -87), (0, -87)]),
  ("h11", [(0, -60), (0, -75), (0, -90), (0, -110), (0, -130), (0, -130),
    (0, -160), (0, -160), (0, -190), (0, -190), (0, -220), (0, -220)]),
  ("k6", [(6, 0), (9, 1), (10, 1), (12, 1), (15, 2), (15, 2),
    (18, 2), (18, 2), (21, 2), (21, 2), (25, 3), (25, 3)]),
  ("n6", [(10, 4), (16, 8), (19, 10), (23, 12), (28, 15), (28, 15),
    (33, 17), (33, 17), (39, 20), (39, 20), (45, 23), (45, 23)]),
  ("p6", [(12, 6), (20, 12), (24, 15), (29, 18), (35, 22), (35, 22),
    (42, 26), (42, 26), (51, 32), (51, 32), (59, 37), (59, 37)]),
  ("s6", [(20, 14), (27, 19), (32, 23), (39, 28), (48, 35), (48, 35),
    (59, 43), (59, 43), (72, 53), (78, 59), (93, 71), (101, 79)]),
  ("u6", [(24, 18), (31, 23), (37, 28), (44, 33), (54, 41), (61, 48),
    (76, 60), (86, 70), (106, 87), (121, 102), (146, 124), (166, 144)]),
  ("C11", [(120, 60), (145, 70), (170, 80), (205, 95), (240, 110), (240, 110),
    (280, 120), (290, 130), (330, 140), (340, 150), (390, 170), (400, 180)]),
  ("D9", [(45, 20), (60, 30), (76, 40), (93, 50), (117, 65), (117, 65),
    (142, 80), (142, 80), (174, 100), (174, 100), (207, 120), (207, 120)]),
  ("F8", [(20, 6), (28, 10), (35, 13), (43, 16), (53, 20), (53, 20),
    (64, 25), (64, 25), (76, 30), (76, 30), (90, 36), (90, 36)]),
  ("G7", [(12, 2), (16, 4), (20, 5), (24, 6), (28, 7), (28, 7),
    (34, 9), (34, 9), (40, 10), (40, 10), (47, 12), (47, 12)]),
  ("H7", [(10, 0), (12, 0), (15, 0), (18, 0), (21, 0), (21, 0),
    (25, 0), (25, 0), (30, 0), (30, 0), (35, 0), (35, 0)]),
  ("H8", [(14, 0), (18, 0), (22, 0), (27, 0), (33, 0), (33, 0),
    (39, 0), (39, 0), (46, 0), (46, 0), (54, 0), (54, 0)]),
  ("H9", [(25, 0), (30, 0), (36, 0), (43, 0), (52, 0), (52, 0),
    (62, 0), (62, 0), (74, 0), (74, 0), (87, 0), (87, 0)]),
  ("H11", [(60, 0), (75, 0), (90, 0), (110, 0), (130, 0), (130, 0),
    (160, 0), (160, 0), (190, 0), (190, 0), (220, 0), (220, 0)]),
  ("K7", [(0, -10), (3, -9), (5, -10), (6, -12), (6, -15), (6, -15),
    (7, -18), (7, -18), (9, -21), (9, -21), (10, -25), (10, -25)]),
  ("N7", [(-4, -14), (-4, -16), (-4, -19), (-5, -23), (-7, -28), (-7, -28),
    (-8, -33), (-8, -33), (-9, -39), (-9, -39), (-10, -45), (-10, -45)]),
  ("P7", [(-6, -16), (-8, -20), (-9, -24), (-11, -29), (-14, -35), (-14, -35),
    (-17, -42), (-17, -42), (-21, -51), (-21, -51), (-24, -59), (-24, -59)]),
  ("S7", [(-14, -24), (-15, -27), (-17, -32), (-21, -39), (-27, -48), (-27, -48),
    (-34, -59), (-34, -59), (-42, -72), (-48, -78), (-58, -93), (-66, -101)]),
  ("U7", [(-18, -28), (-19, -31), (-22, -37), (-26, -44), (-33, -54), (-40, -61),
    (-51, -76), (-61, -86), (-76, -106), (-91, -121), (-111, -146), (-131, -166)])]

/-- **The catalog of common tolerances**, shafts first, then holes. -/
def tolerances : Catalog Tolerance where
  ref :=
    { rule := { issuer := "ISO", identifier := "ISO 286-2", edition := "2010",
                clause := "tables of limit deviations", jurisdiction := .none,
                force := .standard }
      name := "common hole and shaft tolerances, 0 to 120 mm"
      version := 1
      source := .secondary "https://en.wikipedia.org/wiki/Engineering_fit" }
  items := rows.map fun (n, d) => (n, ⟨d⟩)

/-- The common hole-basis fits, from the loosest to the tightest. -/
def preferred : List String :=
  ["H11/c11", "H9/d9", "H8/f7", "H7/g6", "H7/h6", "H7/k6", "H7/n6", "H7/p6", "H7/s6", "H7/u6"]

/-- The limits of a fit at one size, in µm from the nominal size. -/
structure Fit where
  /-- Smallest hole. -/
  holeLo : ℚ
  /-- Largest hole. -/
  holeHi : ℚ
  /-- Smallest shaft. -/
  shaftLo : ℚ
  /-- Largest shaft. -/
  shaftHi : ℚ
  deriving DecidableEq, Repr

/-- The smallest clearance: smallest hole minus largest shaft (µm; negative means
interference). -/
def Fit.minClear (f : Fit) : ℚ := f.holeLo - f.shaftHi

/-- The largest clearance: largest hole minus smallest shaft (µm). -/
def Fit.maxClear (f : Fit) : ℚ := f.holeHi - f.shaftLo

/-- How much the parts may vary in all: the hole's range plus the shaft's (µm). A wider total
is cheaper to make. -/
def Fit.spread (f : Fit) : ℚ := (f.holeHi - f.holeLo) + (f.shaftHi - f.shaftLo)

/-- **Any hole and shaft within their limits have a clearance between `minClear` and
`maxClear`.** `d` is the nominal size and `hole`, `shaft` the real sizes, in mm; the
clearance is in µm. -/
theorem Fit.clearance_between (f : Fit) {d hole shaft : ℚ}
    (hh : d + f.holeLo / 1000 ≤ hole ∧ hole ≤ d + f.holeHi / 1000)
    (hs : d + f.shaftLo / 1000 ≤ shaft ∧ shaft ≤ d + f.shaftHi / 1000) :
    f.minClear ≤ (hole - shaft) * 1000 ∧ (hole - shaft) * 1000 ≤ f.maxClear := by
  unfold Fit.minClear Fit.maxClear
  constructor <;> linarith [hh.1, hh.2, hs.1, hs.2]

/-- The fit named like `H7/g6` at size `d` (mm), or what is wrong with the name or size. -/
def fitAt (name : String) (d : ℚ) : Except String Fit := do
  let (h, s) ← match name.splitOn "/" with
    | [h, s] => pure (h, s)
    | _ => throw s!"\"{name}\" is not a fit: write it like \"H7/g6\" (hole/shaft)"
  let some ht := tolerances.find? h | throw s!"\"{h}\" is not a known hole tolerance \
    (known: {", ".intercalate (tolerances.names.filter (·.front.isUpper))})"
  let some st := tolerances.find? s | throw s!"\"{s}\" is not a known shaft tolerance \
    (known: {", ".intercalate (tolerances.names.filter (·.front.isLower))})"
  unless h.front.isUpper do throw s!"\"{h}\": a hole is written in capitals, like \"H7\""
  unless s.front.isLower do throw s!"\"{s}\": a shaft is written in small letters, like \"g6\""
  let some (hu, hl) := ht.at? d | throw s!"the size {d} mm is outside the table (above 0, up \
    to 120 mm)"
  let some (su, sl) := st.at? d | throw s!"the size {d} mm is outside the table"
  pure ⟨hl, hu, sl, su⟩

end Englib.Fits
