/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.CardiacBathConvergence
public import Englib.Cert.Biomedical.CardiacEpConvergence.Meaning
public import Englib.Biomedical.CardiacTestProblems

/-!
# Bidomain-with-bath solver verification certificates: meaning

What a verified `cardiac-bath-convergence` certificate proves
(`Englib.Cert.Biomedical.CardiacBathConvergence` runs the check without Mathlib).

## Main definitions

* `Cert.CardiacBath.κR`, `σeR`, `σbR`, `aR`, `bR`: the constants of the FDA bath problems.
* `Cert.CardiacBath.exactV`, `exactPhi`: the exact grounded solution, from
  `CardiacTestProblems.Bath`.
* `Cert.CardiacBath.errorV`, `errorPhi`: the largest nodal errors of a grid.

## Main statements

* `Cert.CardiacBath.aR_eq`: `α / σ_e = α π² (1 + √2) / s` when `κ = 1/√2`.
* `Cert.CardiacBath.exactPhi_ground`: the reference `φ_e` is `0` at `x₁ = −1`.
* `Cert.VerifiedCardiacBath.errorV_le`, `errorPhi_le`: **the largest nodal errors of each grid
  are at most the reported bounds**.
* `Cert.VerifiedCardiacBath.orderV`, `orderPhi`: **the observed orders of `V` and `φ_e` on the
  two finest grids are within the tolerance of the formal order**.
-/

@[expose] public section

noncomputable section

open Englib.Run Real

namespace Englib.Cert

namespace CardiacBath

open Englib Englib.TrigBounds CardiacEp CardiacTestProblems

/-! ### The constants -/

/-- `κ = 1/√2` (FDA 2023, Section 3.3). -/
def κR : ℝ := 1 / √2

/-- The intracellular conductivity along `x₁`, `σ_i = s / π²`. -/
def σiR : ℝ := (sFibre : ℝ) / π ^ 2

/-- The extracellular conductivity along `x₁`, `σ_e = (1 − κ) σ_i / κ`. -/
def σeR : ℝ := (1 - κR) * σiR / κR

/-- The bath conductivity, `σ_b = σ_e / 2`. -/
def σbR : ℝ := σeR / 2

/-- `a = α / σ_e`. -/
def aR : ℝ := (alpha : ℝ) / σeR

/-- `b = α / σ_b`. -/
def bR : ℝ := (alpha : ℝ) / σbR

lemma sqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)

lemma sqrt2_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma one_lt_sqrt2 : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma σeR_pos : 0 < σeR := by
  have h1 := one_lt_sqrt2
  have h2 := sqrt2_pos
  have hk : κR < 1 := by unfold κR; rw [div_lt_one h2]; exact h1
  have hk0 : 0 < κR := by unfold κR; positivity
  have hs : (0 : ℝ) < sFibre := by norm_num [sFibre]
  unfold σeR σiR
  have : 0 < π ^ 2 := by positivity
  have : 0 < 1 - κR := by linarith
  positivity

/-- **`a = α / σ_e = α π² (1 + √2) / s`** when `κ = 1/√2`. -/
theorem aR_eq : aR = (alpha / sFibre : ℚ) * ((π * π) * (1 + √2)) := by
  have h2 := sqrt2_sq
  have hp := sqrt2_pos
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : √2 - 1 ≠ 0 := by have := one_lt_sqrt2; linarith
  unfold aR σeR σiR κR
  push_cast
  rw [show (1 - 1 / √2) = (√2 - 1) / √2 by field_simp]
  field_simp
  rw [mul_assoc (alpha : ℝ), show (√2 - 1) * (1 + √2) = 1 by nlinarith [h2], mul_one]

/-- `b = 2 a`. -/
theorem bR_eq : bR = 2 * aR := by
  have := σeR_pos.ne'
  unfold bR aR σbR
  field_simp

/-! ### Interval facts -/

lemma ivR_const (c : ℚ) : ivR (Interval.constQ c) = Interval.const (c : ℝ) := by
  simp [ivR, Interval.constQ, Interval.const]

lemma ivR_add (I J : Interval ℚ) : ivR (Interval.addQ I J) = Interval.add (ivR I) (ivR J) := by
  simp [ivR, Interval.addQ, Interval.add]

lemma ivR_neg (I : Interval ℚ) : ivR (Interval.negQ I) = Interval.neg (ivR I) := by
  simp [ivR, Interval.negQ, Interval.neg]

lemma ivR_sub (I J : Interval ℚ) : ivR (Interval.subQ I J) = Interval.sub (ivR I) (ivR J) := by
  simp [ivR, Interval.subQ, Interval.sub]

lemma mem_sqrt2 (h : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) :
    Interval.Mem (√2) (ivR sqrt2Iv) := by
  have a := SqrtBounds.lo_le h
  have b := SqrtBounds.le_hi h
  push_cast at a b
  exact ⟨a, b⟩

lemma mem_pi : Interval.Mem π (ivR piIv) := ⟨piLo_lt.le, lt_piHi.le⟩

lemma mem_kappa (h : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) :
    Interval.Mem κR (ivR kappaIv) := by
  have e : κR = ((1 / 2 : ℚ) : ℝ) * √2 := by
    unfold κR
    have := sqrt2_sq
    have := sqrt2_pos.ne'
    push_cast
    field_simp
    nlinarith
  rw [e, kappaIv, ivR_mul, ivR_const]
  exact Interval.mem_mul (Interval.mem_const _) (mem_sqrt2 h)

lemma mem_a (h : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) :
    Interval.Mem aR (ivR aIv) := by
  rw [aR_eq, aIv]
  simp only [ivR_mul, ivR_add, ivR_const, Rat.cast_one]
  exact Interval.mem_mul (Interval.mem_const _) (Interval.mem_mul
    (Interval.mem_mul mem_pi mem_pi) (Interval.mem_add (Interval.mem_const _) (mem_sqrt2 h)))

lemma mem_b (h : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) :
    Interval.Mem bR (ivR bIv) := by
  rw [bR_eq, bIv, ivR_mul, ivR_const]
  push_cast
  exact Interval.mem_mul (Interval.mem_const _) (mem_a h)

lemma mem_sqrtT {T : ℚ} (h : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) : Interval.Mem (√(1 + (T : ℝ))) (ivR (sqrtIv T)) := by
  have a := SqrtBounds.lo_le h
  have b := SqrtBounds.le_hi h
  push_cast at a b
  exact ⟨a, b⟩

lemma mem_cos {e : Entry} (h : EntryOk 1 e) :
    Interval.Mem (Real.cos (π * e.1)) (ivR ⟨e.2.1, e.2.2⟩) := by
  have a := cosPiLo_le (1 * e.1)
  have b := le_cosPiHi (1 * e.1)
  obtain ⟨h1, h2⟩ := h
  simp only [Nat.cast_one, one_mul] at h1 h2 a b
  exact ⟨by simpa [ivR, h1, cosPiLoQ_eq] using a, by simpa [ivR, h2, cosPiHiQ_eq] using b⟩

/-! ### The exact solution -/

/-- The exact voltage at `x₁ = x`, time `T`: `CardiacTestProblems.Bath.V` with `a = α / σ_e`. -/
def exactV (T x : ℚ) : ℝ := Bath.V aR T x

/-- The grounded constant `C = κ √(1 + T) + b`. -/
def cR (T : ℚ) : ℝ := κR * √(1 + (T : ℝ)) + bR

/-- The exact grounded extracellular potential at `x₁ = x`: `CardiacTestProblems.Bath.φL`,
`φT` or `φR` with `C = κ √(1 + T) + b`. -/
def exactPhi (T x : ℚ) : ℝ :=
  if x < 0 then Bath.φL κR bR (cR T) T x
  else if x ≤ 1 then Bath.φT κR aR (cR T) T x
  else Bath.φR κR aR bR (cR T) T x

/-- **The reference `φ_e` is grounded**: `0` at `x₁ = −1`. -/
theorem exactPhi_ground (T : ℚ) : exactPhi T (-1) = 0 := by
  have h := Bath.ground κR bR (T : ℝ)
  simp only [exactPhi, show (-1 : ℚ) < 0 by norm_num, ite_true]
  push_cast
  exact h

lemma mem_vIv {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) (h2 : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2))
    {e : Entry} (he : EntryOk 1 e) : Interval.Mem (exactV T e.1) (ivR (vIv T e)) := by
  unfold exactV Bath.V vIv
  rw [ivR_sub, ivR_mul, ivR_mul, ivR_const]
  exact Interval.mem_sub (Interval.mem_mul (mem_sqrtT hT) (mem_cos he))
    (Interval.mem_mul (mem_a h2) (Interval.mem_const _))

lemma mem_cIv {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) (h2 : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2)) :
    Interval.Mem (cR T) (ivR (cIv T)) := by
  unfold cR cIv
  rw [ivR_add, ivR_mul]
  exact Interval.mem_add (Interval.mem_mul (mem_kappa h2) (mem_sqrtT hT)) (mem_b h2)

lemma mem_phiIv {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) (h2 : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2))
    {e : Entry} (he : EntryOk 1 e) : Interval.Mem (exactPhi T e.1) (ivR (phiIv T e)) := by
  have hs := Interval.mem_mul (mem_kappa h2) (mem_sqrtT hT)
  have hc := mem_cIv hT h2
  unfold exactPhi phiIv
  split_ifs with h1 h3
  · simp only [ivR_add, ivR_neg, ivR_mul, ivR_const]
    have e : Bath.φL κR bR (cR T) T e.1 = -(κR * √(1 + (T : ℝ))) + bR * e.1 + cR T := by
      unfold Bath.φL; ring
    rw [e]
    exact Interval.mem_add (Interval.mem_add (Interval.mem_neg hs)
      (Interval.mem_mul (mem_b h2) (Interval.mem_const _))) hc
  · simp only [ivR_add, ivR_neg, ivR_mul, ivR_const]
    have e : Bath.φT κR aR (cR T) T e.1 =
        -(κR * √(1 + (T : ℝ)) * Real.cos (π * e.1)) + aR * e.1 + cR T := by
      unfold Bath.φT; ring
    rw [e]
    exact Interval.mem_add (Interval.mem_add (Interval.mem_neg (Interval.mem_mul hs
      (mem_cos he))) (Interval.mem_mul (mem_a h2) (Interval.mem_const _))) hc
  · simp only [ivR_add, ivR_mul, ivR_const]
    have e : Bath.φR κR aR bR (cR T) T e.1 =
        κR * √(1 + (T : ℝ)) + aR + bR * ((e.1 - 1 : ℚ) : ℝ) + cR T := by
      unfold Bath.φR; push_cast; ring
    rw [e]
    exact Interval.mem_add (Interval.mem_add (Interval.mem_add hs (mem_a h2))
      (Interval.mem_mul (mem_b h2) (Interval.mem_const _))) hc

/-! ### Errors and orders -/

/-- **The largest error of `V` at the tissue nodes** of a grid, `0` without nodes. -/
def errorV (T : ℚ) (L : BathGrid) : ℝ :=
  (L.tissue.zip L.v).foldr (fun p acc => max |(p.2 : ℝ) - exactV T p.1.1| acc) 0

/-- **The largest error of `φ_e` at the nodes** of a grid (after subtracting the first value
when the solver does not ground `φ_e`), `0` without nodes. -/
def errorPhi (g : Bool) (T : ℚ) (L : BathGrid) : ℝ :=
  (L.nodes.zip (L.phiRel g)).foldr (fun p acc => max |(p.2 : ℝ) - exactPhi T p.1.1| acc) 0

lemma entryOk_of_mem_nodes {L : BathGrid} (hL : LevelOk L) {e : Entry} (he : e ∈ L.nodes) :
    EntryOk 1 e := by
  simp only [BathGrid.nodes, List.mem_flatMap, List.mem_replicate] at he
  obtain ⟨e', he', -, h⟩ := he
  rw [h]
  exact hL.1 e' he'

lemma entryOk_of_mem_tissue {L : BathGrid} (hL : LevelOk L) {e : Entry} (he : e ∈ L.tissue) :
    EntryOk 1 e :=
  entryOk_of_mem_nodes hL (List.mem_filter.1 he).1

/-- The largest error of `V` lies between the two bounds. -/
theorem errorV_mem {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) (h2 : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2))
    {L : BathGrid} (hL : LevelOk L) :
    (vLo T L : ℝ) ≤ errorV T L ∧ errorV T L ≤ vHi T L := by
  unfold vLo errorV vHi
  refine foldr_bounds _ _ _ _ fun p hp => err_mem ?_
  exact mem_vIv hT h2 (entryOk_of_mem_tissue hL (List.of_mem_zip hp).1)

/-- The largest error of `φ_e` lies between the two bounds. -/
theorem errorPhi_mem {g : Bool} {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) (h2 : SqrtBounds.Box 2 (SqrtBounds.lo 2) (SqrtBounds.hi 2))
    {L : BathGrid} (hL : LevelOk L) :
    (phiLo g T L : ℝ) ≤ errorPhi g T L ∧ errorPhi g T L ≤ phiHi g T L := by
  unfold phiLo errorPhi phiHi
  refine foldr_bounds _ _ _ _ fun p hp => err_mem ?_
  exact mem_phiIv hT h2 (entryOk_of_mem_nodes hL (List.of_mem_zip hp).1)

/-- The order test on bounds of two errors bounds their observed order. -/
theorem order_of_bounds {hc hf cLo cHi fLo fHi pf tol : ℚ} {Ec Ef : ℝ}
    (hchk : CardiacOrderCheck hc hf cLo cHi fLo fHi pf tol)
    (c1 : (cLo : ℝ) ≤ Ec) (c2 : Ec ≤ cHi) (f1 : (fLo : ℝ) ≤ Ef) (f2 : Ef ≤ fHi) :
    ((pf - tol : ℚ) : ℝ) ≤ Verification.observedOrder ((hc / hf : ℚ) : ℝ) Ec Ef ∧
      Verification.observedOrder ((hc / hf : ℚ) : ℝ) Ec Ef ≤ ((pf + tol : ℚ) : ℝ) := by
  obtain ⟨hhf, hhc, hcLo, hfLo, -, hlo, hhi⟩ := hchk
  have hr : (1 : ℝ) < ((hc / hf : ℚ) : ℝ) := by
    have : (1 : ℚ) < hc / hf := (one_lt_div hhf).2 hhc
    exact_mod_cast this
  have hcLo' : (0 : ℝ) < cLo := by exact_mod_cast hcLo
  have hfLo' : (0 : ℝ) < fLo := by exact_mod_cast hfLo
  have hEc : 0 < Ec := hcLo'.trans_le c1
  have hEf : 0 < Ef := hfLo'.trans_le f1
  have rlo : ((cLo / fHi : ℚ) : ℝ) ≤ Ec / Ef := by
    push_cast
    exact div_le_div₀ hEc.le c1 hEf f2
  have rhi : Ec / Ef ≤ ((cHi / fLo : ℚ) : ℝ) := by
    push_cast
    exact div_le_div₀ (hEc.le.trans c2) c2 hfLo' f1
  have e (q : ℚ) : (q : ℝ) = (q.num : ℝ) / q.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  constructor
  · rw [e (pf - tol), Verification.le_observedOrder_iff hr hEc hEf _ (pf - tol).den_pos]
    have h1 : ((((hc / hf) ^ (pf - tol).num : ℚ)) : ℝ) ≤
        (((cLo / fHi) ^ (pf - tol).den : ℚ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at h1 ⊢
    refine h1.trans (pow_le_pow_left₀ ?_ (by push_cast at rlo; exact rlo) _)
    have : (0 : ℝ) < fHi := hEf.trans_le f2
    positivity
  · rw [e (pf + tol), Verification.observedOrder_le_iff hr hEc hEf _ (pf + tol).den_pos]
    have h1 : ((((cHi / fLo) ^ (pf + tol).den : ℚ)) : ℝ) ≤
        (((hc / hf) ^ (pf + tol).num : ℚ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at h1 ⊢
    refine (pow_le_pow_left₀ (div_pos hEc hEf).le (by push_cast at rhi; exact rhi) _).trans h1

end CardiacBath

open CardiacBath

/-- **The largest nodal error of `V` on each grid is at most the reported bound.** -/
theorem VerifiedCardiacBath.errorV_le (V : VerifiedCardiacBath) {L : BathGrid}
    (hL : L ∈ V.levels) : errorV V.T L ≤ vHi V.T L :=
  (errorV_mem V.ok.2.1 V.ok.2.2.1 (V.ok.2.2.2.1 L hL)).2

/-- **The largest nodal error of `φ_e` on each grid is at most the reported bound.** -/
theorem VerifiedCardiacBath.errorPhi_le (V : VerifiedCardiacBath) {L : BathGrid}
    (hL : L ∈ V.levels) : errorPhi V.ground V.T L ≤ phiHi V.ground V.T L :=
  (errorPhi_mem V.ok.2.1 V.ok.2.2.1 (V.ok.2.2.2.1 L hL)).2

/-- **The observed order of `V` on the two finest grids is within the tolerance of the formal
order**, with the true largest nodal errors. -/
theorem VerifiedCardiacBath.orderV (V : VerifiedCardiacBath) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤ Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ)
        (errorV V.T V.c) (errorV V.T V.f) ∧
      Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (errorV V.T V.c) (errorV V.T V.f) ≤
        ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨-, hT, h2, -, hc, hf, hv, -⟩ := V.ok
  obtain ⟨c1, c2⟩ := errorV_mem hT h2 hc
  obtain ⟨f1, f2⟩ := errorV_mem hT h2 hf
  exact order_of_bounds hv c1 c2 f1 f2

/-- **The observed order of `φ_e` on the two finest grids is within the tolerance of the formal
order**, with the true largest nodal errors. -/
theorem VerifiedCardiacBath.orderPhi (V : VerifiedCardiacBath) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤ Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ)
        (errorPhi V.ground V.T V.c) (errorPhi V.ground V.T V.f) ∧
      Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (errorPhi V.ground V.T V.c)
        (errorPhi V.ground V.T V.f) ≤ ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨-, hT, h2, -, hc, hf, -, hp⟩ := V.ok
  obtain ⟨c1, c2⟩ := errorPhi_mem hT h2 hc
  obtain ⟨f1, f2⟩ := errorPhi_mem hT h2 hf
  exact order_of_bounds hp c1 c2 f1 f2

end Englib.Cert
