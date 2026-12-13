/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog
public import Englib.Core.Elementary.Trig

/-!
# Metric screws and bolts: sizes, strength classes, and the pull a bolt takes

Metric screws are named by their diameter: `M10` is 10 mm across, with the usual ("coarse")
thread pitch of 1.5 mm; `M10x1.25` is the same diameter with a fine pitch. Their strength is
named by a *property class* such as `8.8`: the first number times 100 is the tensile strength
in MPa (800), and the product of the two numbers times 10 is the yield strength (640).

A bolt pulled along its axis breaks through the threaded part. Its *stress area* is
`π/4 (d − 0.9382 P)²`, with `d` the diameter and `P` the pitch.

## Main definitions

* `Fasteners.Thread`, `Fasteners.threads`: the catalog of metric threads, M1 to M64, coarse
  and fine.
* `Fasteners.PropertyClass`, `Fasteners.classes`: the property classes 4.6 to 12.9.
* `Fasteners.stressAreaLo`: a fraction at most the stress area (using a fraction below π).
* `Fasteners.tensionCapacity`: what `n` bolts take in tension, at yield, divided by a safety
  factor.

## Main statements

* `Fasteners.stressAreaLo_le`: **the fraction is at most the true stress area.**

## Sources

Thread sizes and pitches: ISO 261/262 (1998) as listed on
https://en.wikipedia.org/wiki/ISO_metric_screw_thread (read 2026-12-09). The stress-area
formula and the reading of the class names are common, consolidated engineering knowledge
(ISO 898-1): the class name gives *nominal* strengths, and the standard's minimum values differ
slightly for some sizes (for example 8.8 above M16). Both catalogs are `secondary`: still to be
checked against the standards.

## Tags

screw, bolt, metric thread, ISO 261, property class, ISO 898-1, catalog

## Summary

- Contents: metric threads M1–M64 and bolt classes 4.6–12.9 (catalogs)
- Results: **the stress area used is at most the true one**

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib.Fasteners

/-- A metric thread. -/
structure Thread where
  /-- Nominal diameter (mm). -/
  d : ℚ
  /-- Pitch (mm). -/
  pitch : ℚ
  /-- Coarse (the usual pitch) or fine. -/
  coarse : Bool
  /-- First choice (series R10) or second choice (R20). -/
  firstChoice : Bool
  deriving DecidableEq, Repr

/-- Rows of the thread table: diameter, coarse pitch and fine pitches (all in hundredths of a
mm), and whether the size is a first choice (R10). -/
def threadRows : List (ℕ × ℕ × List ℕ × Bool) :=
  [(100, 25, [20], true), (120, 25, [20], true), (140, 30, [20], false),
   (160, 35, [20], true), (180, 35, [20], false), (200, 40, [25], true),
   (250, 45, [35], true), (300, 50, [35], true), (350, 60, [35], false),
   (400, 70, [50], true), (500, 80, [50], true), (600, 100, [75], true),
   (700, 100, [75], false), (800, 125, [100, 75], true), (1000, 150, [125, 100], true),
   (1200, 175, [150, 125], true), (1400, 200, [150], false), (1600, 200, [150], true),
   (1800, 250, [200, 150], false), (2000, 250, [200, 150], true),
   (2200, 250, [200, 150], false), (2400, 300, [200], true), (2700, 300, [200], false),
   (3000, 350, [200], true), (3300, 350, [200], false), (3600, 400, [300], true),
   (3900, 400, [300], false), (4200, 450, [300], true), (4500, 450, [300], false),
   (4800, 500, [300], true), (5200, 500, [400], false), (5600, 550, [400], true),
   (6000, 550, [400], false), (6400, 600, [400], true)]

/-- A number of hundredths written with at most two decimals: `125` is `1.25`. -/
def hundredthsText (m : ℕ) : String :=
  let whole := toString (m / 100)
  let frac := m % 100
  if frac = 0 then whole
  else if frac % 10 = 0 then s!"{whole}.{frac / 10}"
  else s!"{whole}.{if frac < 10 then "0" else ""}{frac}"

/-- Where the thread data come from. -/
def threadSource : CatalogRef where
  rule := { issuer := "ISO", identifier := "ISO 261 / ISO 262", edition := "1998",
            clause := "selected sizes", jurisdiction := .none, force := .standard }
  name := "metric threads"
  version := 1
  source := .secondary "https://en.wikipedia.org/wiki/ISO_metric_screw_thread"

/-- **The catalog of metric threads**, smallest first: `M10` (coarse), then its fine pitches
`M10x1.25`, `M10x1`. -/
def threads : Catalog Thread where
  ref := threadSource
  items := threadRows.flatMap fun (d, p, fine, first) =>
    (s!"M{hundredthsText d}", ⟨(d : ℚ) / 100, (p : ℚ) / 100, true, first⟩) ::
      fine.map fun f =>
        (s!"M{hundredthsText d}x{hundredthsText f}", ⟨(d : ℚ) / 100, (f : ℚ) / 100, false, first⟩)

/-- A property class of bolts and screws. -/
structure PropertyClass where
  /-- Nominal tensile strength (MPa). -/
  tensile : ℚ
  /-- Nominal yield strength (MPa). -/
  yield : ℚ
  deriving DecidableEq, Repr

/-- The property classes, as the two numbers of their names (`8.8` is `(8, 8)`). -/
def classNumbers : List (ℕ × ℕ) :=
  [(4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (8, 8), (9, 8), (10, 9), (12, 9)]

/-- **The catalog of property classes**, weakest first. The class `a.b` has the nominal
tensile strength `100 a` MPa and yield strength `10 a b` MPa. -/
def classes : Catalog PropertyClass where
  ref :=
    { rule := { issuer := "ISO", identifier := "ISO 898-1", edition := "2013",
                clause := "property classes", jurisdiction := .none, force := .standard }
      name := "property classes"
      version := 1
      source := .secondary "common reading of the class names (ISO 898-1)" }
  items := classNumbers.map fun (a, b) =>
    (s!"{a}.{b}", ⟨100 * (a : ℚ), 10 * (a : ℚ) * b⟩)

/-- The factor of the pitch in the stress-area diameter, `d − 0.9382 P` (ISO 898-1). -/
def stressPitchFactor : ℚ := 9382 / 10000

/-- A fraction at most the stress area `π/4 (d − 0.9382 P)²` (mm²): it uses a fraction below
π (`TrigBounds.piLo`). -/
def stressAreaLo (t : Thread) : ℚ := TrigBounds.piLo / 4 * (t.d - stressPitchFactor * t.pitch) ^ 2

/-- **The fraction is at most the true stress area.** -/
theorem stressAreaLo_le (t : Thread) :
    (stressAreaLo t : ℝ) ≤ Real.pi / 4 * ((t.d : ℝ) - stressPitchFactor * t.pitch) ^ 2 := by
  have h := TrigBounds.piLo_lt
  have hsq : (0 : ℝ) ≤ ((t.d : ℝ) - stressPitchFactor * t.pitch) ^ 2 := sq_nonneg _
  simp only [stressAreaLo]
  push_cast
  nlinarith

/-- What `n` bolts of thread `t` and class `c` take in tension (N): `n` times the stress area
times the yield strength, divided by the safety factor `γ` (from the rule followed). -/
def tensionCapacity (n : ℕ) (t : Thread) (c : PropertyClass) (γ : ℚ) : ℚ :=
  n * stressAreaLo t * c.yield / γ

end Englib.Fasteners
