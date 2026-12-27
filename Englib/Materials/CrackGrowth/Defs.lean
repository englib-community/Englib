/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Defs
public import Englib.Core.Parallel.Defs

/-!
# Growth of a crack under repeated loads: definitions

The definitions of `Englib.Materials.CrackGrowth` that the checker runs (see there for what they
mean), without Mathlib.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace CrackGrowth

/-- A crack that grows by Paris' law, with ranges for what is not known exactly. -/
structure Data where
  /-- The geometry factor `Y`, a formula of the crack size (input 0) and of `inputs` (from 1 on). -/
  geometry : Formula
  /-- The ranges of the other inputs of the geometry factor. -/
  inputs : List (Interval Rat)
  /-- The stress range of a cycle. -/
  stress : Interval Rat
  /-- The constant `C` of Paris' law. -/
  constant : Interval Rat
  /-- The exponent `m` of Paris' law. -/
  exponent : Interval Rat
  /-- The size of the crack at the start. -/
  first : Interval Rat
  /-- The size that the crack may not pass. -/
  critical : Rat
  /-- The width of the steps of the sum, as a share of the crack size. -/
  step : Rat
  /-- The number of cycles claimed. -/
  cycles : Nat
  /-- The greatest stress of a cycle and the toughness, for the check against fracture. -/
  fracture : Option (Interval Rat × Rat)

namespace Data

/-- Whether the data have a meaning: ranges that are not empty, sizes, stresses and constants above
0, a critical size above the first one, a step between 0 and 1. -/
def Valid (d : Data) : Prop :=
  (∀ I ∈ d.inputs, I.lo ≤ I.hi) ∧ (0 < d.stress.lo ∧ d.stress.lo ≤ d.stress.hi) ∧
    (0 < d.constant.lo ∧ d.constant.lo ≤ d.constant.hi) ∧
    (0 < d.exponent.lo ∧ d.exponent.lo ≤ d.exponent.hi) ∧
    (0 < d.first.lo ∧ d.first.lo ≤ d.first.hi) ∧ d.first.hi < d.critical ∧
    (0 < d.step ∧ d.step ≤ 1) ∧
    ∀ p ∈ d.fracture, 0 < p.1.lo ∧ p.1.lo ≤ p.1.hi ∧ 0 < p.2

instance (d : Data) : Decidable d.Valid := by
  unfold Valid
  exact inferInstance

/-- The ranges of all inputs while the crack size is in `I`: the size, the inputs of the geometry
factor, the stress range, `C`, `m`, and the greatest stress if given. -/
def box (d : Data) (I : Interval Rat) : Array (Interval Rat) :=
  (I :: (d.inputs ++ ([d.stress, d.constant, d.exponent] ++
    (d.fracture.map (·.1)).toList))).toArray

/-- The stress intensity `Y S √(π a)`, with the stress `S` in input `j`. -/
def intensity (d : Data) (j : Nat) : Formula :=
  .mul (.mul d.geometry (.var j)) (.sqrt (.mul .pi (.var 0)))

/-- The growth in one cycle by Paris' law, `C ΔK ^ m`, written `C exp (m log ΔK)`. -/
def rate (d : Data) : Formula :=
  let n := d.inputs.length
  .mul (.var (n + 2)) (.exp (.mul (.var (n + 3)) (.log (d.intensity (n + 1)))))

/-- Whether the greatest stress intensity stays within the toughness while the crack size is in `I`
(always, if no toughness is given). -/
def safeOn (d : Data) (I : Interval Rat) : Bool :=
  match d.fracture with
  | none => true
  | some (_, k) => match Formula.encloseQ (d.box I) (d.intensity (d.inputs.length + 4)) with
    | some J => decide (J.hi ≤ k)
    | none => false

/-- A bound of the growth in one cycle while the crack size is in `I`; `none` when the formula is
not defined there, and when the stress intensity may be above the toughness. -/
def rateHi (d : Data) (I : Interval Rat) : Option Rat :=
  if d.safeOn I then
    match Formula.encloseQ (d.box I) d.rate with
    | some J => if 0 < J.hi then some J.hi else none
    | none => none
  else none

/-- The unit in which the ends of the steps are rounded. -/
def unit (d : Data) : Rat := d.first.hi * d.step / 1000

/-- The end of the step that starts at the size `c`. -/
def next (d : Data) (c : Rat) : Rat :=
  min d.critical ((c * (1 + d.step) / d.unit).floor * d.unit)

/-- The steps from the size `c` to the critical one, `n` at most. -/
def steps (d : Data) : Nat → Rat → List (Interval Rat)
  | 0, _ => []
  | n + 1, c => if c < d.next c then ⟨c, d.next c⟩ :: steps d n (d.next c) else []

end Data

/-- The most steps of a sum. A choice of this library, against certificates that would take
hours. -/
def maxSteps : Nat := 1000000

/-- The parts of a cycle in which the cycles of a step are counted, rounded down. -/
def parts : Nat := 1000000

/-- The number of steps each task handles (any value gives the same sum). -/
def stepsPerTask : Nat := 16

/-- The cycles needed to cross the steps `(width, bound of the growth in one cycle)`, in parts of a
cycle, rounded down, the bound never falling from step to step (`m` is the largest so far). `none`
if a step has no bound. -/
def count : List (Rat × Option Rat) → Rat → Option Nat
  | [], _ => some 0
  | (_, none) :: _, _ => none
  | (w, some r) :: t, m =>
    let R := max r m
    (count t R).map fun k => k + (w / R * parts).floor.toNat

namespace Data

/-- The steps with their bounds. -/
def table (d : Data) : List (Rat × Option Rat) :=
  Par.map stepsPerTask (fun I => (I.hi - I.lo, d.rateHi I)) (d.steps maxSteps d.first.hi)

/-- **The cycles that the crack needs at least**, in parts of a cycle, from its first size to the
critical one. -/
def total (d : Data) : Option Nat :=
  match d.rateHi d.first with
  | none => none
  | some m => count d.table m

/-- **The test**: valid data, steps that reach the critical size, and more cycles needed than
claimed. -/
def Check (d : Data) : Prop :=
  d.Valid ∧ ((d.steps maxSteps d.first.hi).getLastD ⟨0, 0⟩).hi = d.critical ∧
    ∃ k ∈ d.total, d.cycles * parts < k

instance (d : Data) : Decidable d.Check :=
  if hv : d.Valid ∧ ((d.steps maxSteps d.first.hi).getLastD ⟨0, 0⟩).hi = d.critical then
    match h : d.total with
    | none => isFalse fun ⟨_, _, k, hk, _⟩ => by simp [h] at hk
    | some k =>
      if hk : d.cycles * parts < k then isTrue ⟨hv.1, hv.2, k, by simp [h], hk⟩
      else isFalse fun ⟨_, _, j, hj, hlt⟩ => by
        simp only [h, Option.mem_def, Option.some.injEq] at hj
        exact hk (hj ▸ hlt)
  else isFalse fun h => hv ⟨h.1, h.2.1⟩

end Data

end CrackGrowth

end Englib
