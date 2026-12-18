/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Gas.Mixture.Defs
public import Englib.Core.Gas.Nasa

/-!
# Ideal gas mixtures: heat and entropy changes

The enthalpy and entropy of a gas of `Englib.Core.Gas.Nasa` at any temperature of its ranges,
and of an ideal mixture of such gases (mole fractions `yᵢ`), with exact rational bounds:

* the heat taken by a flow `n` (mol/s) warmed at constant pressure from `T₁` to `T₂`,
  `Q = n Σ yᵢ (Hᵢ(T₂) − Hᵢ(T₁))`;
* the entropy change of the mixture from `(T₁, p₁)` to `(T₂, p₂)`, composition unchanged,
  `ΔS = n (Σ yᵢ (S°ᵢ(T₂) − S°ᵢ(T₁)) − R ln (p₂/p₁))` (the mixing terms cancel, see
  `Gas.mixSR_eq`).

## Main definitions

* `Gas.Species.hR`, `Gas.Species.sR`: the gas's `H/R` and `S°/R` from the range holding `T`.
* `Gas.Species.Covers`: `T` lies in a range of the gas.
* `Gas.hmix`: the enthalpy of given amounts of gases (moles), with `hmixLo`, `hmixHi`.
* `Gas.dhR`, `Gas.dsR`: the changes of a mixture, divided by `R`, per mole.
* `Gas.dhLo`, `Gas.dhHi`, `Gas.dsLo`, `Gas.dsHi`: their exact bounds.

## Main statements

* `Gas.dh_mem`, `Gas.ds_mem`: **the changes lie between the bounds**; `Gas.hmix_mem`.

## Implementation notes

Ideal gases and ideal mixing: valid at low pressure, far from condensation (water vapour in a
mixture must stay below its saturation pressure, which is not checked here). Two ranges of a gas
meet at 1000 K only approximately (the report's fits), so `hR` jumps there by a tiny amount.

## Tags

ideal gas mixture, enthalpy, entropy, heating, combustion products, air

## Summary

- Contents: heat and entropy changes of ideal gas mixtures (air, flue gas, fuel gas)
- Results: **exact bounds of the heat and the entropy change**
-/

@[expose] public section

namespace Englib

namespace Gas

namespace Species

variable (g : Species)

/-- `H/R` of the gas at `T` (kelvin), from the first range holding `T`; `0` outside every range
(the checkers refuse such temperatures, see `Covers`). -/
noncomputable def hR (T : ℚ) : ℝ :=
  match g.piece T with
  | some c => c.hR T
  | none => 0

/-- `S°/R` of the gas at `T` and the standard pressure, from the first range holding `T`; `0`
outside every range. -/
noncomputable def sR (T : ℚ) : ℝ :=
  match g.piece T with
  | some c => c.sR T
  | none => 0

/-- Lower bound of `hR`. -/
def hRLo (T : ℚ) : ℚ := match g.piece T with | some c => c.hRLo T | none => 0
/-- Upper bound of `hR`. -/
def hRHi (T : ℚ) : ℚ := match g.piece T with | some c => c.hRHi T | none => 0
/-- Lower bound of `sR`. -/
def sRLo (T : ℚ) : ℚ := match g.piece T with | some c => c.sRLo T | none => 0
/-- Upper bound of `sR`. -/
def sRHi (T : ℚ) : ℚ := match g.piece T with | some c => c.sRHi T | none => 0

theorem hR_mem {T : ℚ} (h : Nasa7.LogOk T) :
    (g.hRLo T : ℝ) ≤ g.hR T ∧ g.hR T ≤ g.hRHi T := by
  unfold hR hRLo hRHi
  cases g.piece T with
  | none => simp
  | some c => exact c.hR_mem h

theorem sR_mem {T : ℚ} (h : Nasa7.LogOk T) :
    (g.sRLo T : ℝ) ≤ g.sR T ∧ g.sR T ≤ g.sRHi T := by
  unfold sR sRLo sRHi
  cases g.piece T with
  | none => simp
  | some c => exact c.sR_mem h


/-- The checker's `hRLoQ` (over `ℚ`, in `Defs`, written by hand) is `hRLo`. -/
theorem hRLoQ_eq (T : ℚ) : g.hRLoQ T = g.hRLo T := by
  unfold hRLoQ hRLo
  cases g.piece T <;> simp only [Nasa7.hRLoQ_eq]

/-- The checker's `hRHiQ` (over `ℚ`, in `Defs`, written by hand) is `hRHi`. -/
theorem hRHiQ_eq (T : ℚ) : g.hRHiQ T = g.hRHi T := by
  unfold hRHiQ hRHi
  cases g.piece T <;> simp only [Nasa7.hRHiQ_eq]

/-- The checker's `sRLoQ` (over `ℚ`, in `Defs`, written by hand) is `sRLo`. -/
theorem sRLoQ_eq (T : ℚ) : g.sRLoQ T = g.sRLo T := by
  unfold sRLoQ sRLo
  cases g.piece T <;> simp only [Nasa7.sRLoQ_eq]

/-- The checker's `sRHiQ` (over `ℚ`, in `Defs`, written by hand) is `sRHi`. -/
theorem sRHiQ_eq (T : ℚ) : g.sRHiQ T = g.sRHi T := by
  unfold sRHiQ sRHi
  cases g.piece T <;> simp only [Nasa7.sRHiQ_eq]

end Species

/-- `H/R` of the amounts `m` (gases with their moles) at `T`, in mol·K: `Σ nᵢ Hᵢ(T)/R`. -/
noncomputable def hmix (m : List (Species × ℚ)) (T : ℚ) : ℝ :=
  (m.map fun p => (p.2 : ℝ) * p.1.hR T).sum

/-- Lower bound of `hmix`. -/
def hmixLo (m : List (Species × ℚ)) (T : ℚ) : ℚ := (m.map fun p => p.2 * p.1.hRLo T).sum

/-- Upper bound of `hmix`. -/
def hmixHi (m : List (Species × ℚ)) (T : ℚ) : ℚ := (m.map fun p => p.2 * p.1.hRHi T).sum

/-- **The enthalpy of the amounts lies between the bounds**, when no amount is negative. -/
theorem hmix_mem {m : List (Species × ℚ)} (hy : ∀ p ∈ m, 0 ≤ p.2) {T : ℚ}
    (h : Nasa7.LogOk T) : (hmixLo m T : ℝ) ≤ hmix m T ∧ hmix m T ≤ hmixHi m T := by
  induction m with
  | nil => simp [hmixLo, hmixHi, hmix]
  | cons p m ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hy q (List.mem_cons_of_mem _ hq)
    simp only [hmixLo, hmixHi, hmix, List.map_cons, List.sum_cons] at *
    obtain ⟨a, b⟩ := p.1.hR_mem h
    have y0 : (0 : ℝ) ≤ p.2 := by exact_mod_cast hy p List.mem_cons_self
    have e1 := mul_le_mul_of_nonneg_left a y0
    have e2 := mul_le_mul_of_nonneg_left b y0
    simp only [Rat.cast_add, Rat.cast_mul]
    constructor <;> linarith

/-- `ΔH/R` of one mole of the mixture `m` (gases with their mole fractions) from `T₁` to `T₂`,
in kelvin: `Σ yᵢ (Hᵢ(T₂) − Hᵢ(T₁))/R`. -/
noncomputable def dhR (m : List (Species × ℚ)) (T1 T2 : ℚ) : ℝ :=
  (m.map fun p => (p.2 : ℝ) * (p.1.hR T2 - p.1.hR T1)).sum

/-- Lower bound of `dhR`. -/
def dhLo (m : List (Species × ℚ)) (T1 T2 : ℚ) : ℚ :=
  (m.map fun p => p.2 * (p.1.hRLo T2 - p.1.hRHi T1)).sum

/-- Upper bound of `dhR`. -/
def dhHi (m : List (Species × ℚ)) (T1 T2 : ℚ) : ℚ :=
  (m.map fun p => p.2 * (p.1.hRHi T2 - p.1.hRLo T1)).sum

/-- **The enthalpy change lies between the bounds**, when the mole fractions are not negative
and the logarithm bounds apply at both temperatures. -/
theorem dh_mem {m : List (Species × ℚ)} (hy : ∀ p ∈ m, 0 ≤ p.2) {T1 T2 : ℚ}
    (h1 : Nasa7.LogOk T1) (h2 : Nasa7.LogOk T2) :
    (dhLo m T1 T2 : ℝ) ≤ dhR m T1 T2 ∧ dhR m T1 T2 ≤ dhHi m T1 T2 := by
  induction m with
  | nil => simp [dhLo, dhHi, dhR]
  | cons p m ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hy q (List.mem_cons_of_mem _ hq)
    simp only [dhLo, dhHi, dhR, List.map_cons, List.sum_cons] at *
    obtain ⟨a, b⟩ := p.1.hR_mem h1
    obtain ⟨c, d⟩ := p.1.hR_mem h2
    have y0 : (0 : ℝ) ≤ p.2 := by exact_mod_cast hy p List.mem_cons_self
    have e1 := mul_le_mul_of_nonneg_left (show (p.1.hRLo T2 : ℝ) - p.1.hRHi T1 ≤
      p.1.hR T2 - p.1.hR T1 by linarith) y0
    have e2 := mul_le_mul_of_nonneg_left (show p.1.hR T2 - p.1.hR T1 ≤
      (p.1.hRHi T2 : ℝ) - p.1.hRLo T1 by linarith) y0
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
    constructor <;> linarith

/-- `ΔS/R` of one mole of the mixture `m` from `(T₁, p₁)` to `(T₂, p₂)`, composition
unchanged and the fractions adding up to 1: `Σ yᵢ (S°ᵢ(T₂) − S°ᵢ(T₁))/R − ln (p₂/p₁)`. -/
noncomputable def dsR (m : List (Species × ℚ)) (T1 T2 p1 p2 : ℚ) : ℝ :=
  (m.map fun p => (p.2 : ℝ) * (p.1.sR T2 - p.1.sR T1)).sum - Real.log ((p2 / p1 : ℚ) : ℝ)

/-- The logarithm of the pressure ratio, bounds. -/
def logRatioLo (p1 p2 : ℚ) : ℚ :=
  LogBounds.lo (p2 / p1) (LogBounds.choose (p2 / p1)) Nasa7.logTerms

/-- The logarithm of the pressure ratio, bounds. -/
def logRatioHi (p1 p2 : ℚ) : ℚ :=
  LogBounds.hi (p2 / p1) (LogBounds.choose (p2 / p1)) Nasa7.logTerms

/-- Lower bound of `dsR`. -/
def dsLo (m : List (Species × ℚ)) (T1 T2 p1 p2 : ℚ) : ℚ :=
  (m.map fun p => p.2 * (p.1.sRLo T2 - p.1.sRHi T1)).sum - logRatioHi p1 p2

/-- Upper bound of `dsR`. -/
def dsHi (m : List (Species × ℚ)) (T1 T2 p1 p2 : ℚ) : ℚ :=
  (m.map fun p => p.2 * (p.1.sRHi T2 - p.1.sRLo T1)).sum - logRatioLo p1 p2

/-- **The entropy change lies between the bounds**, when the mole fractions are not negative and
the logarithm bounds apply at both temperatures and to the pressure ratio. -/
theorem ds_mem {m : List (Species × ℚ)} (hy : ∀ p ∈ m, 0 ≤ p.2) {T1 T2 p1 p2 : ℚ}
    (h1 : Nasa7.LogOk T1) (h2 : Nasa7.LogOk T2) (hp : Nasa7.LogOk (p2 / p1)) :
    (dsLo m T1 T2 p1 p2 : ℝ) ≤ dsR m T1 T2 p1 p2 ∧ dsR m T1 T2 p1 p2 ≤ dsHi m T1 T2 p1 p2 := by
  have hs : (((m.map fun p => p.2 * (p.1.sRLo T2 - p.1.sRHi T1)).sum : ℚ) : ℝ) ≤
        (m.map fun p => (p.2 : ℝ) * (p.1.sR T2 - p.1.sR T1)).sum ∧
      (m.map fun p => (p.2 : ℝ) * (p.1.sR T2 - p.1.sR T1)).sum ≤
        (((m.map fun p => p.2 * (p.1.sRHi T2 - p.1.sRLo T1)).sum : ℚ) : ℝ) := by
    induction m with
    | nil => simp
    | cons p m ih =>
      obtain ⟨ih1, ih2⟩ := ih fun q hq => hy q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons] at *
      obtain ⟨a, b⟩ := p.1.sR_mem h1
      obtain ⟨c, d⟩ := p.1.sR_mem h2
      have y0 : (0 : ℝ) ≤ p.2 := by exact_mod_cast hy p List.mem_cons_self
      have e1 := mul_le_mul_of_nonneg_left (show (p.1.sRLo T2 : ℝ) - p.1.sRHi T1 ≤
        p.1.sR T2 - p.1.sR T1 by linarith) y0
      have e2 := mul_le_mul_of_nonneg_left (show p.1.sR T2 - p.1.sR T1 ≤
        (p.1.sRHi T2 : ℝ) - p.1.sRLo T1 by linarith) y0
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      constructor <;> linarith
  obtain ⟨l1, l2⟩ := LogBounds.mem hp Nasa7.logTerms
  simp only [dsLo, dsHi, dsR, logRatioLo, logRatioHi]
  simp only [Rat.cast_sub]
  constructor <;> linarith [hs.1, hs.2]

/-- The checker's `hmixLoQ` (over `ℚ`, in `Defs`, written by hand) is `hmixLo`. -/
theorem hmixLoQ_eq (m : List (Species × ℚ)) (T : ℚ) : hmixLoQ m T = hmixLo m T := by
  simp only [hmixLoQ, hmixLo, Species.hRLoQ_eq]

/-- The checker's `hmixHiQ` (over `ℚ`, in `Defs`, written by hand) is `hmixHi`. -/
theorem hmixHiQ_eq (m : List (Species × ℚ)) (T : ℚ) : hmixHiQ m T = hmixHi m T := by
  simp only [hmixHiQ, hmixHi, Species.hRHiQ_eq]

/-- The checker's `dhLoQ` (over `ℚ`, in `Defs`, written by hand) is `dhLo`. -/
theorem dhLoQ_eq (m : List (Species × ℚ)) (T1 T2 : ℚ) : dhLoQ m T1 T2 = dhLo m T1 T2 := by
  simp only [dhLoQ, dhLo, Species.hRLoQ_eq, Species.hRHiQ_eq]

/-- The checker's `dhHiQ` (over `ℚ`, in `Defs`, written by hand) is `dhHi`. -/
theorem dhHiQ_eq (m : List (Species × ℚ)) (T1 T2 : ℚ) : dhHiQ m T1 T2 = dhHi m T1 T2 := by
  simp only [dhHiQ, dhHi, Species.hRLoQ_eq, Species.hRHiQ_eq]

/-- The checker's `logRatioLoQ` (over `ℚ`, in `Defs`, written by hand) is `logRatioLo`. -/
theorem logRatioLoQ_eq (p1 p2 : ℚ) : logRatioLoQ p1 p2 = logRatioLo p1 p2 := by
  simp only [logRatioLoQ, logRatioLo, LogBounds.loQ_eq, LogBounds.chooseQ_eq]

/-- The checker's `logRatioHiQ` (over `ℚ`, in `Defs`, written by hand) is `logRatioHi`. -/
theorem logRatioHiQ_eq (p1 p2 : ℚ) : logRatioHiQ p1 p2 = logRatioHi p1 p2 := by
  simp only [logRatioHiQ, logRatioHi, LogBounds.hiQ_eq, LogBounds.chooseQ_eq]

/-- The checker's `dsLoQ` (over `ℚ`, in `Defs`, written by hand) is `dsLo`. -/
theorem dsLoQ_eq (m : List (Species × ℚ))
    (T1 T2 p1 p2 : ℚ) : dsLoQ m T1 T2 p1 p2 = dsLo m T1 T2 p1 p2 := by
  simp only [dsLoQ, dsLo, Species.sRLoQ_eq, Species.sRHiQ_eq, logRatioHiQ_eq]

/-- The checker's `dsHiQ` (over `ℚ`, in `Defs`, written by hand) is `dsHi`. -/
theorem dsHiQ_eq (m : List (Species × ℚ))
    (T1 T2 p1 p2 : ℚ) : dsHiQ m T1 T2 p1 p2 = dsHi m T1 T2 p1 p2 := by
  simp only [dsHiQ, dsHi, Species.sRLoQ_eq, Species.sRHiQ_eq, logRatioLoQ_eq]

end Gas

end Englib
