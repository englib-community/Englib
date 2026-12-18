/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.CardiacEpConvergence
public import Englib.Biomedical.CardiacTestProblems
public import Englib.Core.Elementary.CosPi
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Elementary.Sqrt
public import Englib.Core.Interval
public import Englib.Core.Verification.Order

/-!
# Cardiac electrophysiology solver verification certificates: meaning

What a verified `cardiac-ep-convergence` certificate proves
    (`Englib.Cert.Biomedical.CardiacEpConvergence`
runs the check without Mathlib).

## Main definitions

* `Cert.CardiacEp.levelError`: the largest error at the nodes against the exact `V`.

## Main statements

* `Cert.CardiacEp.exact_eq`: the reference is `CardiacTestProblems.V` with modes `1, 2, 3`.
* `Cert.VerifiedCardiacEp.error_le`: **the largest nodal error of each grid is at most the
  reported bound**.
* `Cert.VerifiedCardiacEp.order`: **the observed order on the two finest grids is within the
  tolerance of the formal order**.
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

namespace CardiacEp

open Englib Englib.TrigBounds

/-- A rational interval seen in `ℝ`. -/
def ivR (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

lemma ivR_mul (I J : Interval ℚ) : ivR (Interval.mulQ I J) = Interval.mul (ivR I) (ivR J) := by
  simp [ivR, Interval.mulQ, Interval.mul]

lemma nodeOk_of_mem_grid : ∀ (m : ℕ) (Ts : List (List Entry)), TablesOk m Ts →
    ∀ n ∈ grid Ts, NodeOk m n
  | _, [], _, n, hn => by
    simp only [grid, List.mem_singleton] at hn
    subst hn
    trivial
  | m, T :: Ts, ⟨hT, hTs⟩, n, hn => by
    simp only [grid, List.mem_flatMap, List.mem_map] at hn
    obtain ⟨e, he, n', hn', rfl⟩ := hn
    exact ⟨hT e he, nodeOk_of_mem_grid (m + 1) Ts hTs n' hn'⟩

/-- `∏ cos ((m + j) π a_j)` over the coordinates of a node. -/
noncomputable def realProd : ℕ → List ℚ → ℝ
  | _, [] => 1
  | m, a :: as => Real.cos (m * Real.pi * a) * realProd (m + 1) as

lemma mem_nodeIv : ∀ (m : ℕ) (n : List Entry), NodeOk m n →
    Interval.Mem (realProd m (n.map Prod.fst)) (ivR (nodeIv n))
  | _, [], _ => by simp [realProd, nodeIv, ivR, Interval.constQ, Interval.Mem]
  | m, e :: es, ⟨⟨h1, h2⟩, hes⟩ => by
    rw [List.map_cons, realProd, nodeIv, ivR_mul]
    refine Interval.mem_mul ?_ (mem_nodeIv (m + 1) es hes)
    have a := cosPiLo_le (m * e.1)
    have b := le_cosPiHi (m * e.1)
    have hc : Real.cos (Real.pi * ((m * e.1 : ℚ) : ℝ)) = Real.cos (m * Real.pi * e.1) := by
      push_cast; ring_nf
    rw [hc] at a b
    exact ⟨by simpa [ivR, h1, cosPiLoQ_eq] using a, by simpa [ivR, h2, cosPiHiQ_eq] using b⟩

/-- **The reference is the exact solution**: `√(1 + T) ∏ cos ((j + 1) π c_j)` is
`CardiacTestProblems.V` with modes `1, 2, …` at the point `c`. -/
theorem exact_eq (T : ℝ) (c : List ℚ) :
    √(1 + T) * realProd 1 c =
      CardiacTestProblems.V (fun j : Fin c.length => (j : ℕ) + 1) T (fun j => (c.get j : ℝ)) := by
  unfold CardiacTestProblems.V CardiacTestProblems.F
  congr 1
  suffices h : ∀ (m : ℕ) (c : List ℚ), realProd m c =
      ∏ j : Fin c.length, Real.cos (((j : ℕ) + m : ℕ) * Real.pi * (c.get j : ℝ)) by
    rw [h]
  intro m c
  induction c generalizing m with
  | nil => simp [realProd]
  | cons a as ih =>
    change _ = ∏ j : Fin (as.length + 1),
      Real.cos (((j : ℕ) + m : ℕ) * Real.pi * ((a :: as).get j : ℝ))
    rw [realProd, ih, Fin.prod_univ_succ]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]
      congr 2
      push_cast
      ring

lemma err_mem {v : ℚ} {I : Interval ℚ} {y : ℝ} (hy : Interval.Mem y (ivR I)) :
    (errLo v I : ℝ) ≤ |(v : ℝ) - y| ∧ |(v : ℝ) - y| ≤ errHi v I := by
  obtain ⟨h1, h2⟩ := hy
  simp only [ivR] at h1 h2
  constructor
  · simp only [errLo, Rat.abs_eq_abs]
    split_ifs with h
    · simp
    · push_cast
      rcases not_and_or.1 h with h' | h'
      · have : (v : ℝ) < I.lo := by exact_mod_cast lt_of_not_ge h'
        refine min_le_of_left_le ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
      · have : (I.hi : ℝ) < v := by exact_mod_cast lt_of_not_ge h'
        refine min_le_of_right_le ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
  · simp only [errHi, Rat.abs_eq_abs]
    push_cast
    rcases le_total (v : ℝ) y with h | h
    · refine le_max_of_le_right ?_
      rw [abs_of_nonpos (by linarith)]
      exact (by linarith : -((v : ℝ) - y) ≤ -((v : ℝ) - I.hi)).trans (neg_le_abs _)
    · refine le_max_of_le_left ?_
      rw [abs_of_nonneg (by linarith)]
      exact (by linarith : (v : ℝ) - y ≤ v - I.lo).trans (le_abs_self _)

/-- The exact `V` at a node (over the reals). -/
noncomputable def exactV (T : ℚ) (n : List Entry) : ℝ :=
  √(1 + (T : ℝ)) * realProd 1 (n.map Prod.fst)

/-- **The largest error at the nodes** of a grid: `max |V_h − V(T, x)|`, `0` without nodes. -/
noncomputable def levelError (T : ℚ) (L : EpGrid) : ℝ :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max |(p.2 : ℝ) - exactV T p.1| acc) 0

lemma foldr_bounds {α : Type*} (ps : List α) (f : α → ℝ) (lo hi : α → ℚ)
    (h : ∀ p ∈ ps, (lo p : ℝ) ≤ f p ∧ f p ≤ hi p) :
    ((ps.foldr (fun p acc => max (lo p) acc) 0 : ℚ) : ℝ) ≤
        ps.foldr (fun p acc => max (f p) acc) 0 ∧
      ps.foldr (fun p acc => max (f p) acc) 0 ≤
        ((ps.foldr (fun p acc => max (hi p) acc) 0 : ℚ) : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨h1, h2⟩ := h p (by simp)
    simp only [List.foldr_cons]
    push_cast
    exact ⟨max_le_max h1 ih1, max_le_max h2 ih2⟩

/-- **The largest nodal error lies between the two bounds.** -/
theorem levelError_mem {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) {L : EpGrid} (hL : LevelOk L) :
    (levelLo T L : ℝ) ≤ levelError T L ∧ levelError T L ≤ levelHi T L := by
  unfold levelLo levelError levelHi
  refine foldr_bounds _ _ _ _ fun p hp => ?_
  have hn := nodeOk_of_mem_grid 1 L.tables hL.1 p.1 (List.of_mem_zip hp).1
  refine err_mem ?_
  unfold exactIv exactV
  rw [ivR_mul]
  refine Interval.mem_mul ⟨?_, ?_⟩ (mem_nodeIv 1 p.1 hn)
  · have := SqrtBounds.lo_le hT
    simpa [ivR, sqrtIv] using this
  · have := SqrtBounds.le_hi hT
    simpa [ivR, sqrtIv] using this

end CardiacEp

open CardiacEp

/-- **The largest nodal error of each grid is at most the reported bound.** -/
theorem VerifiedCardiacEp.error_le (V : VerifiedCardiacEp) {L : EpGrid} (hL : L ∈ V.levels) :
    levelError V.T L ≤ levelHi V.T L :=
  (levelError_mem V.ok.2.1 (V.ok.2.2.1 L hL)).2

/-- **The observed order on the two finest grids is within the tolerance of the formal order**:
`p_f − tol ≤ ln (E_c / E_f) / ln (h_c / h_f) ≤ p_f + tol`, with the true largest nodal errors. -/
theorem VerifiedCardiacEp.order (V : VerifiedCardiacEp) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤
        Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (levelError V.T V.c)
          (levelError V.T V.f) ∧
      Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (levelError V.T V.c)
          (levelError V.T V.f) ≤ ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨-, hbox, -, hc, hf, hhf, hhc, hcLo, hfLo, -, hlo, hhi⟩ := V.ok
  obtain ⟨c1, c2⟩ := levelError_mem hbox hc
  obtain ⟨f1, f2⟩ := levelError_mem hbox hf
  set Ec := levelError V.T V.c
  set Ef := levelError V.T V.f
  have hr : (1 : ℝ) < ((V.c.h / V.f.h : ℚ) : ℝ) := by
    have : (1 : ℚ) < V.c.h / V.f.h := (one_lt_div hhf).2 hhc
    exact_mod_cast this
  have hcLo' : (0 : ℝ) < levelLo V.T V.c := by exact_mod_cast hcLo
  have hfLo' : (0 : ℝ) < levelLo V.T V.f := by exact_mod_cast hfLo
  have hEc : 0 < Ec := hcLo'.trans_le c1
  have hEf : 0 < Ef := hfLo'.trans_le f1
  have hfHi : (0 : ℝ) < levelHi V.T V.f := hEf.trans_le f2
  have rlo : ((levelLo V.T V.c / levelHi V.T V.f : ℚ) : ℝ) ≤ Ec / Ef := by
    push_cast
    exact div_le_div₀ hEc.le c1 hEf f2
  have rhi : Ec / Ef ≤ ((levelHi V.T V.c / levelLo V.T V.f : ℚ) : ℝ) := by
    push_cast
    exact div_le_div₀ (hEc.le.trans c2) c2 hfLo' f1
  have e (q : ℚ) : (q : ℝ) = (q.num : ℝ) / q.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  constructor
  · rw [e (V.pf - V.tol), Verification.le_observedOrder_iff hr hEc hEf _ (V.pf - V.tol).den_pos]
    have h1 : ((((V.c.h / V.f.h) ^ (V.pf - V.tol).num : ℚ)) : ℝ) ≤
        (((levelLo V.T V.c / levelHi V.T V.f) ^ (V.pf - V.tol).den : ℚ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at h1 ⊢
    refine h1.trans (pow_le_pow_left₀ ?_ (by push_cast at rlo; exact rlo) _)
    positivity
  · rw [e (V.pf + V.tol), Verification.observedOrder_le_iff hr hEc hEf _ (V.pf + V.tol).den_pos]
    have h1 : ((((levelHi V.T V.c / levelLo V.T V.f) ^ (V.pf + V.tol).den : ℚ)) : ℝ) ≤
        (((V.c.h / V.f.h) ^ (V.pf + V.tol).num : ℚ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at h1 ⊢
    refine (pow_le_pow_left₀ (div_pos hEc hEf).le (by push_cast at rhi; exact rhi) _).trans h1

end Englib.Cert
