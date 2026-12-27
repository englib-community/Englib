/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Catalog
public import Englib.Core.Elementary.Trig.Defs

/-!
# Metric screws and bolts: sizes, strength classes, and the pull a bolt takes: definitions

The definitions of `Englib.Mechanical.Machine.Fasteners` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib.Fasteners

/-- A metric thread. -/
structure Thread where
  /-- Nominal diameter (mm). -/
  d : Rat
  /-- Pitch (mm). -/
  pitch : Rat
  /-- Coarse (the usual pitch) or fine. -/
  coarse : Bool
  /-- First choice (series R10) or second choice (R20). -/
  firstChoice : Bool
  deriving DecidableEq, Repr

/-- Rows of the thread table: diameter, coarse pitch and fine pitches (all in hundredths of a
mm), and whether the size is a first choice (R10). -/
def threadRows : List (Nat × Nat × List Nat × Bool) :=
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
def hundredthsText (m : Nat) : String :=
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
@[macro_inline] def threads : Catalog Thread where
  ref := threadSource
  items := threadRows.flatMap fun (d, p, fine, first) =>
    (s!"M{hundredthsText d}", ⟨(d : Rat) / 100, (p : Rat) / 100, true, first⟩) ::
      fine.map fun f =>
        (s!"M{hundredthsText d}x{hundredthsText f}",
          ⟨(d : Rat) / 100, (f : Rat) / 100, false, first⟩)

/-- A property class of bolts and screws. -/
structure PropertyClass where
  /-- Nominal tensile strength (MPa). -/
  tensile : Rat
  /-- Nominal yield strength (MPa). -/
  yield : Rat
  deriving DecidableEq, Repr

/-- The property classes, as the two numbers of their names (`8.8` is `(8, 8)`). -/
def classNumbers : List (Nat × Nat) :=
  [(4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (8, 8), (9, 8), (10, 9), (12, 9)]

/-- **The catalog of property classes**, weakest first. The class `a.b` has the nominal
tensile strength `100 a` MPa and yield strength `10 a b` MPa. -/
@[macro_inline] def classes : Catalog PropertyClass where
  ref :=
    { rule := { issuer := "ISO", identifier := "ISO 898-1", edition := "2013",
                clause := "property classes", jurisdiction := .none, force := .standard }
      name := "property classes"
      version := 1
      source := .secondary "common reading of the class names (ISO 898-1)" }
  items := classNumbers.map fun (a, b) =>
    (s!"{a}.{b}", ⟨100 * (a : Rat), 10 * (a : Rat) * b⟩)

/-- The factor of the pitch in the stress-area diameter, `d − 0.9382 P` (ISO 898-1). -/
@[macro_inline] def stressPitchFactor : Rat := 9382 / 10000

/-- A fraction at most the stress area `π/4 (d − 0.9382 P)²` (mm²): it uses a fraction below
π (`TrigBounds.piLo`). -/
def stressAreaLo (t : Thread) : Rat := TrigBounds.piLo / 4 * (t.d - stressPitchFactor * t.pitch) ^ 2

/-- What `n` bolts of thread `t` and class `c` take in tension (N): `n` times the stress area
times the yield strength, divided by the safety factor `γ` (from the rule followed). -/
def tensionCapacity (n : Nat) (t : Thread) (c : PropertyClass) (γ : Rat) : Rat :=
  n * stressAreaLo t * c.yield / γ

end Englib.Fasteners
