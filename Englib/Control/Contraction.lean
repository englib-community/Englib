/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Englib.Control.Sector

/-!
# Contraction: every two motions converge to each other

A system is **contracting** when any two of its motions, driven by the same inputs, approach
each other exponentially, whatever their starting states (Lohmiller and Slotine). Then the
system forgets where it started: a motion converges to an equilibrium when there is one, to a
periodic motion when the input is periodic, and a disturbance that stops leaves no lasting
trace.

This module proves it for a Lur'e system `x[k+1] = A x[k] + B φ(C x[k]) + d[k]` whose
nonlinearities have **slopes within bounds**: for each channel `i` and all `u ≠ v`,
`(φᵢ(u) − φᵢ(v)) / (u − v)` lies in `[aᵢ, bᵢ]` (`SlopeIn`). A saturation has slopes in
`[0, 1]`, a smooth friction law in the range of its derivative. The difference of two motions,
`δ = x − y`, is then itself a Lur'e system whose nonlinearity `φ(C x) − φ(C y)` lies in the
sector `[aᵢ, bᵢ]` of `C δ`. So a **sector certificate** (`Lure.SectorCert`, the circle
criterion) with those bounds proves `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])`: the metric of
contraction is `V(δ) = δᵀ P δ`, the same for every state.

Slope bounds are a stronger condition than sector bounds: a sector certificate alone proves
that motions go to `0`; with slopes within the same bounds, it proves that they go to each
other, also with an input `d[k]` and around any motion.

## Main definitions

* `Contraction.SlopeIn a b f`: every slope of `f` is in `[a, b]`.

## Main statements

* `Contraction.slopeIn_of_deriv`: a differentiable `f : ℝ → ℝ` with `f'` in `[a, b]` everywhere
  has every slope in `[a, b]`.
* `Lure.SectorCert.Valid.contract`: two motions with the same input approach each other,
  `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])`.
* `Lure.SectorCert.Valid.contract_sq_le`: every state of the difference,
  `(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`.

## References

* [W. Lohmiller and J.-J. E. Slotine, *On contraction analysis for non-linear
  systems*][lohmiller1998]

## Tags

contraction, incremental stability, slope restriction, Lur'e system, circle criterion

## Summary

- Contents: contraction of Lur'e systems whose nonlinearities have slopes within bounds; the
  metric is a sector certificate's `P`
- Results: **any two motions with the same input approach each other exponentially**,
  `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])`, for every nonlinearity with slopes in the bounds (it may
  change with time); a derivative in `[a, b]` gives such slopes

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

namespace Contraction

/-- Every slope of `f` lies in `[a, b]`: for all `u`, `v`, `f u − f v` is in the sector
`[a, b]` of `u − v`, that is between `a (u − v)` and `b (u − v)`. -/
def SlopeIn {K : Type} [Field K] [LinearOrder K] (a b : K) (f : K → K) : Prop :=
  ∀ u v, InSector a b (u - v) (f u - f v)

/-- **A derivative within bounds gives slopes within bounds**: if `f : ℝ → ℝ` is differentiable
with `a ≤ f' ≤ b` everywhere, every slope of `f` is in `[a, b]` (mean value theorem). -/
theorem slopeIn_of_deriv {f : ℝ → ℝ} {a b : ℝ} (hf : Differentiable ℝ f)
    (ha : ∀ x, a ≤ deriv f x) (hb : ∀ x, deriv f x ≤ b) : SlopeIn a b f := by
  intro u v
  unfold InSector
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      (fun x _ => (hf x).differentiableWithinAt)
    have e : f u - f v = deriv f c * (u - v) := by
      rw [hc]; field_simp [sub_ne_zero.2 h.ne']
    rw [e]
    have key : (deriv f c * (u - v) - a * (u - v)) * (deriv f c * (u - v) - b * (u - v)) =
        (deriv f c - a) * (deriv f c - b) * (u - v) ^ 2 := by ring
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (ha c))
      (sub_nonpos.2 (hb c))) (sq_nonneg _)
  · subst h; simp
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      (fun x _ => (hf x).differentiableWithinAt)
    have e : f u - f v = deriv f c * (u - v) := by
      rw [hc]; field_simp [sub_ne_zero.2 h.ne]; ring
    rw [e]
    have key : (deriv f c * (u - v) - a * (u - v)) * (deriv f c * (u - v) - b * (u - v)) =
        (deriv f c - a) * (deriv f c - b) * (u - v) ^ 2 := by ring
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (ha c))
      (sub_nonpos.2 (hb c))) (sq_nonneg _)

end Contraction

namespace Lure

namespace SectorCert

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
variable {G : Lure K σ ι} {c : SectorCert σ ι K}

/-- **Contraction**: if every nonlinearity `f k i` (it may change with time) has its slopes in
`[aᵢ, bᵢ]` and two motions follow `x[k+1] = A x[k] + B f(C x[k]) + d[k]` with the same input
`d`, then `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])`. -/
theorem Valid.contract (h : c.Valid G) {f : ℕ → ι → K → K}
    (hf : ∀ k i, Contraction.SlopeIn (c.a i) (c.b i) (f k i)) {d : ℕ → σ → K}
    {x y : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = G.A *ᵥ x k + G.B *ᵥ (fun i => f k i ((G.C *ᵥ x k) i)) + d k)
    (hy : ∀ k, y (k + 1) = G.A *ᵥ y k + G.B *ᵥ (fun i => f k i ((G.C *ᵥ y k) i)) + d k)
    (k : ℕ) : quadForm c.P (x k - y k) ≤ c.rho ^ k * quadForm c.P (x 0 - y 0) := by
  refine h.decay (x := fun k => x k - y k)
    (φ := fun k i => f k i ((G.C *ᵥ x k) i) - f k i ((G.C *ᵥ y k) i)) (fun k => ?_)
    (fun k i => ?_) k
  · simp only [hx k, hy k, step, mulVec_sub]
    have : (fun i => f k i ((G.C *ᵥ x k) i) - f k i ((G.C *ᵥ y k) i)) =
        (fun i => f k i ((G.C *ᵥ x k) i)) - fun i => f k i ((G.C *ᵥ y k) i) := rfl
    rw [this, mulVec_sub]
    abel
  · simpa [mulVec_sub] using hf k i ((G.C *ᵥ x k) i) ((G.C *ᵥ y k) i)

/-- **Every state of the difference**: under the conditions of `contract`,
`(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`. -/
theorem Valid.contract_sq_le (h : c.Valid G) {f : ℕ → ι → K → K}
    (hf : ∀ k i, Contraction.SlopeIn (c.a i) (c.b i) (f k i)) {d : ℕ → σ → K}
    {x y : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = G.A *ᵥ x k + G.B *ᵥ (fun i => f k i ((G.C *ᵥ x k) i)) + d k)
    (hy : ∀ k, y (k + 1) = G.A *ᵥ y k + G.B *ᵥ (fun i => f k i ((G.C *ᵥ y k) i)) + d k)
    (k : ℕ) (i : σ) : (x k i - y k i) ^ 2 ≤ c.rho ^ k * quadForm c.P (x 0 - y 0) / c.eps := by
  have hsq : (x k - y k) i ^ 2 ≤ (x k - y k) ⬝ᵥ (x k - y k) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, (x k - y k) j * (x k - y k) j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    nlinarith
  rw [le_div_iff₀ h.1]
  calc (x k i - y k i) ^ 2 * c.eps ≤ c.eps * ((x k - y k) ⬝ᵥ (x k - y k)) := by
        simp only [Pi.sub_apply] at hsq; nlinarith [h.1]
    _ ≤ quadForm c.P (x k - y k) := h.lower _
    _ ≤ c.rho ^ k * quadForm c.P (x 0 - y 0) := h.contract hf hx hy k

end SectorCert

end Lure

end Englib
