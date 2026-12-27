/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Contact.Friction
public import Englib.Mechanical.Contact.Friction

/-!
# Contact with dry friction: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrictionContact.canHold`, `canHold_polytope`.
* `Cert.VerifiedFrictionContact.cannotHold`.
* `Cert.VerifiedFrictionContact.forceClosure`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.DryContact

namespace Englib.Cert

variable (V : VerifiedFrictionContact)

/-- **What `"balance"` proves**: for every sum of the load cases with factors `t` that are not
negative, and for every real friction coefficients at least those given, finitely many contact
forces inside the patches and the (round) friction cones balance every body. It does not say that
the bodies stay at rest. -/
theorem VerifiedFrictionContact.canHold {cases ne} (h : V.result = .balance cases ne)
    {μ : Fin V.k → ℝ} (hμ : ∀ j, ((V.P j).mu : ℝ) ≤ μ j) (t : Fin cases.length → ℝ)
    (ht : ∀ c, 0 ≤ t c) :
    CanHold V.P μ fun i => ∑ c, t c • loadTotal cases[c].val i := by
  have _ := h
  refine canHold_sum Finset.univ (fun c _ => ?_) fun c _ => ht c
  obtain ⟨S, hS⟩ := cases[c].property
  exact (canHold_of_balance V.valid hS).mono hμ

/-- **Every load in the polytope of the load cases**: the same for every load that is, body by
body, an average of the load cases with one set of weights. -/
theorem VerifiedFrictionContact.canHold_polytope {cases ne} (h : V.result = .balance cases ne)
    {μ : Fin V.k → ℝ} (hμ : ∀ j, ((V.P j).mu : ℝ) ≤ μ j) {L : Fin V.n → RPair}
    (hL : L ∈ convexHull ℝ (Set.range fun c : Fin cases.length =>
      fun i => loadTotal cases[c].val i)) : CanHold V.P μ L := by
  rw [convexHull_range_eq_exists_affineCombination] at hL
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hL
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  have key := canHold_sum (P := V.P) (μ := μ) s
    (L := fun c i => loadTotal cases[c].val i) (t := w) (fun c _ => by
      have := V.canHold h hμ (Pi.single c 1) (fun d => by
        by_cases hd : d = c
        · subst hd; simp
        · simp [hd])
      simpa [Pi.single_apply] using this) hw0
  convert key using 2 with i
  simp [Finset.sum_apply]

/-- **What `"no-balance"` proves**: for each load case and every real friction coefficients at most
those given, no finite set of contact forces anywhere on the patches and inside the friction cones
balances the bodies: they cannot be at rest under these loads. -/
theorem VerifiedFrictionContact.cannotHold {cases ne} (_h : V.result = .escape cases ne)
    {μ : Fin V.k → ℝ} (hμ : ∀ j, μ j ≤ ((V.P j).mu : ℝ)) (c : Fin cases.length) :
    ¬CanHold V.P μ (loadTotal cases[c].val) := by
  obtain ⟨m, hm⟩ := cases[c].property
  exact not_canHold_of_escapeQ V.valid hm hμ

/-- **What `"force-closure"` proves**: contact forces exist for every real force and couple on the
body (in the plane of the problem when it is plane), for every friction coefficients at least those
given. They may need to be large. -/
theorem VerifiedFrictionContact.forceClosure {b ok} (_h : V.result = .closure b ok)
    {μ : Fin V.k → ℝ} (hμ : ∀ j, ((V.P j).mu : ℝ) ≤ μ j) : ForceClosure V.P μ V.planar b :=
  (forceClosure_of_units fun l hl => by
    obtain ⟨S, hS⟩ := ok l hl
    exact canHold_of_balance V.valid hS).mono hμ

end Englib.Cert
