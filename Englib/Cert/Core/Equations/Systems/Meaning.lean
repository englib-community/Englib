/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Equations.Systems
public import Englib.Core.Equations.Krawczyk
public import Englib.Cert.Core.Formula.Robust.Meaning

/-!
# Certificates: systems of equations with one solution in a box: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.inPar_set`.
* `Cert.piecesOk_spec`.
* `Cert.VerifiedEquations.existsUnique`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- The parameters (inputs `n`, `n + 1`, …) lie in the ranges `P`. -/
def InPar (n : ℕ) (P : Array (Interval ℚ)) (p : ℕ → ℝ) : Prop :=
  ∀ j (hj : j < P.size), Interval.Mem (p (n + j)) (Formula.toR P[j])

end Englib.Cert

namespace Englib.Cert


lemma inPar_set {n : ℕ} {P : Array (Interval ℚ)} {p : ℕ → ℝ} (hp : InPar n P p) {k : ℕ}
    (hk : k < P.size) {I : Interval ℚ} (hI : Interval.Mem (p (n + k)) (Formula.toR I)) :
    InPar n (P.set k I) p := by
  intro j hj
  rw [Array.getElem_set]
  split_ifs with h
  · subst h; exact hI
  · exact hp j (by simpa using hj)

end Englib.Cert

namespace Englib.Cert


/-- **For every value of the parameters in their ranges, the box of its piece holds exactly one
solution.** -/
theorem piecesOk_spec {n : ℕ} {fs : Array Formula} :
    ∀ (P : Array (Interval ℚ)) (t : Pieces), piecesOk n fs P t = true →
      ∀ {p : ℕ → ℝ}, InPar n P p → ∃ B : Array (Interval ℚ), B.size = n ∧
        ∃! x : Fin n → ℝ, (∀ i : Fin n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩))) ∧
          ∀ i : Fin n, (fs.getD i (.const 0)).eval (Krawczyk.System.pt x p) = 0
  | P, .box B c Y, h, p, hp => by
    simp only [piecesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hB, hc⟩ := h
    refine ⟨B, hB, ?_⟩
    have hInP : (sysOf n fs P B c Y).InP p := by
      intro i hi hni
      have hBi : B.size ≤ i := by omega
      simp only [sysOf]
      rw [Array.getElem_append_right hBi]
      have := hp (i - B.size) (by simp only [sysOf, Array.size_append] at hi; omega)
      rwa [show n + (i - B.size) = i by omega] at this
    have hX : ∀ i : Fin n, (sysOf n fs P B c Y).X i = B.getD i ⟨0, 0⟩ := by
      intro i
      have hi : i.val < B.size := by omega
      simp only [Krawczyk.System.X, sysOf, Array.getD_eq_getD_getElem?,
        Array.getElem?_append_left hi]
    have e : ∀ x : Fin n → ℝ, (sysOf n fs P B c Y).InX x ↔
        ∀ i : Fin n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩)) := fun x => by
      simp only [Krawczyk.System.InX, hX]
    obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := (sysOf n fs P B c Y).existsUnique_of_check
      (by rw [← Krawczyk.System.checkQ_eq]; exact hc) hInP
    exact ⟨x, ⟨(e x).1 hx1, hx2⟩, fun y ⟨hy1, hy2⟩ => huniq y ⟨(e y).2 hy1, hy2⟩⟩
  | P, .cut k a t1 t2, h, p, hp => by
    simp only [piecesOk] at h
    split_ifs at h with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha1, ha2⟩, h1⟩, h2⟩ := h
    obtain ⟨hlo, hhi⟩ := hp k hk
    by_cases hpa : p (n + k) ≤ a
    · exact piecesOk_spec _ t1 h1 (inPar_set hp hk ⟨hlo, hpa⟩)
    · exact piecesOk_spec _ t2 h2 (inPar_set hp hk ⟨(not_le.1 hpa).le, hhi⟩)

end Englib.Cert

namespace Englib.Cert


/-- **For every value of the parameters in their ranges, the box of its piece holds exactly one
solution.** -/
theorem VerifiedEquations.existsUnique (V : VerifiedEquations) {p : ℕ → ℝ}
    (hp : InPar V.n V.P p) : ∃ B : Array (Interval ℚ), B.size = V.n ∧
      ∃! x : Fin V.n → ℝ, (∀ i : Fin V.n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩))) ∧
        ∀ i : Fin V.n, (V.fs.getD i (.const 0)).eval (Krawczyk.System.pt x p) = 0 := by
  exact piecesOk_spec V.P V.t V.ok hp

end Englib.Cert
