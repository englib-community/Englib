/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.CrackGrowth
public import Englib.Materials.CrackGrowth

/-!
# What a verified `crack-growth` certificate means

A crack that grows by at most Paris' law in each cycle, for some values of the inputs in their
ranges, does not pass the critical size within the cycles claimed.

## Main statements

* `Cert.VerifiedCrackGrowth.size_le`: **the size of the crack, cycle by cycle**.
* `Cert.VerifiedCrackGrowth.cycles_le_integral`: the usual integral is at least the cycles.
* `Cert.VerifiedCrackGrowth.intensity_le`: the stress intensity is above 0 and, with a toughness,
  the greatest one within it.
* `Cert.VerifiedCrackGrowth.exists_history`: there is such a crack, so the claim is not empty.
-/

@[expose] public section

namespace Englib.Cert.VerifiedCrackGrowth

open Englib.CrackGrowth

variable (V : VerifiedCrackGrowth)

/-- **The crack does not pass the critical size within the cycles claimed**: for every sequence of
sizes that starts in the range of the first size, does not shrink, and grows in each cycle by at
most `C ΔK ^ m` for some values of the inputs in their ranges. -/
theorem size_le {a : ℕ → ℝ} (ha : V.data.History a) :
    ∀ n ≤ V.data.cycles, a n ≤ V.data.critical := Data.size_le V.ok ha

/-- For fixed values of the inputs, the integral of `1 / (C ΔK ^ m)` from the greatest first size to
the critical one is at least the cycles claimed. -/
theorem cycles_le_integral {x : ℕ → ℝ} (hx : V.data.InRange x)
    (hi : IntervalIntegrable (fun a => 1 / V.data.growth (Data.withSize x a))
      MeasureTheory.volume V.data.first.hi V.data.critical) :
    (V.data.cycles : ℝ) ≤
      ∫ a in (V.data.first.hi : ℝ)..V.data.critical, 1 / V.data.growth (Data.withSize x a) :=
  Data.cycles_le_integral V.ok hx hi

/-- Up to the critical size, the range of the stress intensity is above 0, so that the law has its
usual meaning (`Data.growth_eq`), and the greatest stress intensity is within the toughness, if
given. -/
theorem intensity_le {x : ℕ → ℝ} (hx : V.data.InRange x) (h1 : (V.data.first.lo : ℝ) ≤ x 0)
    (h2 : x 0 ≤ V.data.critical) :
    0 < V.data.range x ∧ ∀ p ∈ V.data.fracture, V.data.greatest x ≤ p.2 :=
  Data.intensity_le V.ok hx h1 h2

/-- There is a crack as in `size_le`, one that grows by the full law at each cycle: the claim is not
empty. -/
theorem exists_history : ∃ (x : ℕ → ℝ) (a : ℕ → ℝ), V.data.InRange x ∧ V.data.History a ∧
    ∀ n, a (n + 1) = a n + V.data.growth (Data.withSize x (a n)) :=
  Data.exists_history V.ok.1

end Englib.Cert.VerifiedCrackGrowth
