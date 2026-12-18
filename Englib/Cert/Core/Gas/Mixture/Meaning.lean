/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Gas.Mixture
public import Englib.Core.Gas.Mixture

/-!
# Gas heating certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.gasR_nonneg`.
* `Cert.VerifiedGasHeating.heat_near`.
* `Cert.VerifiedGasEntropy.entropy_near`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The gas constant is not negative. -/
theorem gasR_nonneg : (0 : ℝ) ≤ (Gas.R : ℝ) := by
  have : (0 : ℚ) ≤ Gas.R := by norm_num [Gas.R]
  exact_mod_cast this

/-- **The heat is within the tolerance of the claim**: `|n R ΔH/R − heat| ≤ tol`, with the
enthalpies of the NASA Glenn coefficients. -/
theorem VerifiedGasHeating.heat_near (V : VerifiedGasHeating) :
    |(V.n : ℝ) * Gas.R * Gas.dhR V.m V.T1 V.T2 - V.heat| ≤ V.tol := by
  obtain ⟨a, b⟩ := Gas.dh_mem V.hy (Gas.Nasa7.LogOkQ_eq _ ▸ V.h1) (Gas.Nasa7.LogOkQ_eq _ ▸ V.h2)
  have k : (0 : ℝ) ≤ V.n * Gas.R := mul_nonneg (by exact_mod_cast V.hn) gasR_nonneg
  have e1 := mul_le_mul_of_nonneg_left a k
  have e2 := mul_le_mul_of_nonneg_left b k
  have l : ((V.heat - V.tol : ℚ) : ℝ) ≤ (gasHeatLo V.m V.n V.T1 V.T2 : ℚ) := by
    exact_mod_cast V.hlo
  have h : ((gasHeatHi V.m V.n V.T1 V.T2 : ℚ) : ℝ) ≤ (V.heat + V.tol : ℚ) := by
    exact_mod_cast V.hhi
  simp only [gasHeatLo, gasHeatHi, Gas.dhLoQ_eq, Gas.dhHiQ_eq] at l h
  push_cast at l h
  rw [abs_le]
  constructor <;> linarith

/-- **The entropy change is within the tolerance of the claim**: `|n R ΔS/R − entropy| ≤ tol`,
composition unchanged. -/
theorem VerifiedGasEntropy.entropy_near {m : List (Gas.Species × ℚ)} {n T1 T2 : ℚ}
    (hy : ∀ p ∈ m, 0 ≤ p.2) (hn : 0 ≤ n) (h1 : Gas.Nasa7.LogOk T1)
    (h2 : Gas.Nasa7.LogOk T2) (E : VerifiedGasEntropy m n T1 T2) :
    |(n : ℝ) * Gas.R * Gas.dsR m T1 T2 E.p1 E.p2 - E.entropy| ≤ E.tol := by
  obtain ⟨a, b⟩ := Gas.ds_mem hy h1 h2 (Gas.Nasa7.LogOkQ_eq _ ▸ E.hp)
  have k : (0 : ℝ) ≤ n * Gas.R := mul_nonneg (by exact_mod_cast hn) gasR_nonneg
  have e1 := mul_le_mul_of_nonneg_left a k
  have e2 := mul_le_mul_of_nonneg_left b k
  have l : ((E.entropy - E.tol : ℚ) : ℝ) ≤ (n * Gas.R * Gas.dsLoQ m T1 T2 E.p1 E.p2 : ℚ) := by
    exact_mod_cast E.hlo
  have h : ((n * Gas.R * Gas.dsHiQ m T1 T2 E.p1 E.p2 : ℚ) : ℝ) ≤ (E.entropy + E.tol : ℚ) := by
    exact_mod_cast E.hhi
  rw [Gas.dsLoQ_eq] at l
  rw [Gas.dsHiQ_eq] at h
  push_cast at l h
  rw [abs_le]
  constructor <;> linarith

end Englib.Cert
