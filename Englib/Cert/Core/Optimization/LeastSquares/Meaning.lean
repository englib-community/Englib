/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.LeastSquares
public import Englib.Core.Optimization.LeastSquares

/-!
# Least-squares adjustment: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLeastSquares.sound`: the exact minimiser exists, is close to `x`, and its variances
  and residuals are as claimed.
-/

@[expose] public section

open Englib.Cert Englib.SparseSolve Englib.LeastSquares

namespace Englib.Cert

/-- The exact adjusted values: a solution of the normal equations. -/
def VerifiedLeastSquares.Adjusted (W : VerifiedLeastSquares) (u : Nat → Rat) : Prop :=
  ∀ i < W.n, dotQ u ((matrix W.n W.measures).getD i []) = ofArray (rhs W.n W.measures) i

lemma VerifiedLeastSquares.solves (W : VerifiedLeastSquares) {u f : Nat → Rat} :
    Solves (matrix W.n W.measures) 1 f u ↔
      ∀ i < W.n, dotQ u ((matrix W.n W.measures).getD i []) = f i := by
  simp [Solves, size_matrix]

/-- The exact adjusted values exist. -/
theorem VerifiedLeastSquares.exists_adjusted (W : VerifiedLeastSquares) :
    ∃ u, W.Adjusted u := by
  obtain ⟨hμ, hK, hcol⟩ := stiffOk_sound W.stiff
  obtain ⟨u, hu⟩ := exists_solution one_pos hμ hK hcol (ofArray (rhs W.n W.measures))
  exact ⟨u, W.solves.mp hu⟩

/-- **What the certificate shows.** For any exact adjusted values `u`: they make the weighted sum of
squares least; each is within the tolerance of `x`; each claimed variance is at least that of the
quantity; and each residual is within the fit limit. -/
theorem VerifiedLeastSquares.sound (W : VerifiedLeastSquares) {u : Nat → Rat} (hu : W.Adjusted u) :
    (∀ y, cost W.measures u ≤ cost W.measures y) ∧
    (∀ i < W.n, |u i - ofArray W.x i| ≤ W.tolerance) ∧
    (∀ v ∈ W.variances, ∀ z : Nat → Rat,
      (∀ i < W.n, dotQ z ((matrix W.n W.measures).getD i []) = ofArray v.c i) →
        W.unit * pairing W.n z (ofArray v.c) ≤ v.atMost) ∧
    (∀ k, W.fit = some k → ∀ q ∈ W.measures,
      (q.weight : Rat) * (dotQ u q.terms - q.value) ^ 2 ≤ k * k * W.unit) := by
  have close : ∀ i < W.n, |u i - ofArray W.x i| ≤ W.error := fun i hi =>
    error_le W.stiff W.answer (W.solves.mpr hu) (by rwa [size_matrix])
  refine ⟨?_, fun i hi => (close i hi).trans W.close, ?_, ?_⟩
  · exact cost_le (fun q hq => (W.within q hq).1) hu
  · intro v hv z hz
    have h0 : 0 ≤ W.unit := W.unit_pos.le
    obtain ⟨hz', hval⟩ := W.variance v hv
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) hval
    have hzc : ∀ i < W.n, |z i - ofArray v.z i| ≤ v.error := fun i hi =>
      error_le W.stiff hz' (W.solves.mpr hz) (by rwa [size_matrix])
    unfold pairing
    rw [← List.sum_map_mul_left, ← sub_le_iff_le_add']
    have : ∀ l : List Nat, (∀ i ∈ l, i < W.n) →
        (l.map fun i => z i * ofArray v.c i).sum -
            (l.map fun i => ofArray v.z i * ofArray v.c i).sum ≤
          (l.map fun i => v.error * absQ (ofArray v.c i)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        intro hl
        have h1 : (z i - ofArray v.z i) * ofArray v.c i ≤ v.error * |ofArray v.c i| := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hzc i (hl i List.mem_cons_self)) (abs_nonneg _)
        have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
        simp only [List.map_cons, List.sum_cons, absQ_eq]
        simp only [absQ_eq] at h2
        linarith
    exact this _ fun i hi => List.mem_range.mp hi
  · intro k hk q hq
    have h := W.fitted k hk q hq
    simp only [residualFits, Bool.and_eq_true, decide_eq_true_eq] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h.2
    have hres : |dotQ u q.terms - q.value| ≤ residualBound (ofArray W.x) W.error q := by
      have hd : |dotQ u q.terms - dotQ (ofArray W.x) q.terms| ≤ measureSize q * W.error := by
        have : ∀ l : Row, (∀ p ∈ l, p.1 < W.n) →
            |dotQ u l - dotQ (ofArray W.x) l| ≤
              (l.map fun p => absQ (p.2 : Rat)).sum * W.error := by
          intro l
          induction l with
          | nil => simp [dotQ]
          | cons p l ih =>
            intro hl
            have h1 := close p.1 (hl p List.mem_cons_self)
            have h2 := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
            rw [dotQ_cons', dotQ_cons', List.map_cons, List.sum_cons, add_mul, absQ_eq]
            have split : (p.2 : Rat) * u p.1 + dotQ u l -
                ((p.2 : Rat) * ofArray W.x p.1 + dotQ (ofArray W.x) l) =
                (p.2 : Rat) * (u p.1 - ofArray W.x p.1) + (dotQ u l - dotQ (ofArray W.x) l) := by
              ring
            rw [split]
            refine (abs_add_le _ _).trans (add_le_add ?_ h2)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        exact this q.terms (W.within q hq).1
      unfold residualBound
      rw [absQ_eq]
      have split : dotQ u q.terms - q.value =
          (dotQ (ofArray W.x) q.terms - q.value) +
            (dotQ u q.terms - dotQ (ofArray W.x) q.terms) := by ring
      rw [split]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hd)
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul hres hres (abs_nonneg _) (le_trans (abs_nonneg _) hres)

end Englib.Cert
