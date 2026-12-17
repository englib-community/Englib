/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.InvariantEllipsoid
public import Englib.Control.InvariantEllipsoid.Continuous
public import Englib.Control.InvariantEllipsoid.Switched

/-!
# Invariant-ellipsoid certificates: what they mean

The theorems about verified `dlti-invariant-ellipsoid`, `ctlti-invariant-ellipsoid` and
`dlti-switched-invariant-ellipsoid` certificates (`Englib.Cert.Control.InvariantEllipsoid`)
that need Mathlib. The checker's certificates over `Rat` are the model's
(`InvariantEllipsoidCertQ.valid_iff` and the like), so the model's theorems hold for them.

## Main statements

* `Cert.VerifiedInvariantEllipsoid.limit_le`, `Cert.VerifiedInvariantEllipsoid.hull_limit_le`:
  every limit holds at every step, from the ellipsoid or from the convex hull of the starts.
* `Cert.VerifiedCTInvariantEllipsoid.limit_le`, `Cert.VerifiedCTInvariantEllipsoid.hull_limit_le`:
  the same for the real continuous-time closed loop.
* `Cert.VerifiedSwitchedEllipsoid.limit_le`, `Cert.VerifiedSwitchedEllipsoid.robust_limit_le`,
  `Cert.VerifiedSwitchedEllipsoid.hull_limit_le`: for every switching sequence, and for
  parameters in the convex hull of the modes.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- The verified certificate is valid for the model. -/
theorem VerifiedInvariantEllipsoid.valid_model (V : VerifiedInvariantEllipsoid) :
    V.cert.toCert.Valid V.G.toDLTI :=
  InvariantEllipsoidCertQ.valid_iff.1 V.valid

/-- The given starts lie in the ellipsoid, for `Englib.quadForm`. -/
theorem VerifiedInvariantEllipsoid.hstarts_model (V : VerifiedInvariantEllipsoid) :
    ∀ s ∈ V.starts, quadForm (MatQ.asMat V.cert.P) s ≤ 1 := fun s hs => by
  rw [← MatQ.quad_eq]; exact V.hstarts s hs

/-- From `xᵀPx ≤ 1`, with `|w[k]|² ≤ μ` at every step, every limit holds at every step. -/
theorem VerifiedInvariantEllipsoid.limit_le (V : VerifiedInvariantEllipsoid)
    {x₀ : Fin V.n → ℚ} (h0 : quadForm V.cert.P x₀ ≤ 1) {w : ℕ → Fin V.m → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu) (j : Fin V.q) (k : ℕ) :
    (V.cert.H j ⬝ᵥ V.G.toDLTI.traj x₀ w k) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.limit_le h0 hw j k

/-- From every state in the convex hull of the `starts`, with `|w[k]|² ≤ μ` at every step,
every limit holds at every step. -/
theorem VerifiedInvariantEllipsoid.hull_limit_le (V : VerifiedInvariantEllipsoid)
    {x₀ : Fin V.n → ℚ} (hx : x₀ ∈ convexHull ℚ {s | s ∈ V.starts}) {w : ℕ → Fin V.m → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu) (j : Fin V.q) (k : ℕ) :
    (V.cert.H j ⬝ᵥ V.G.toDLTI.traj x₀ w k) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.limit_le_of_mem_convexHull V.hstarts_model hx hw j k

/-- The verified certificate is valid for the model. -/
theorem VerifiedCTInvariantEllipsoid.valid_model (V : VerifiedCTInvariantEllipsoid) :
    V.cert.toCert.Valid V.G.toDLTI :=
  CTInvariantEllipsoidCertQ.valid_iff.1 V.valid

/-- The given starts lie in the ellipsoid, for `Englib.quadForm`. -/
theorem VerifiedCTInvariantEllipsoid.hstarts_model (V : VerifiedCTInvariantEllipsoid) :
    ∀ s ∈ V.starts, quadForm (MatQ.asMat V.cert.P) s ≤ 1 := fun s hs => by
  rw [← MatQ.quad_eq]; exact V.hstarts s hs

/-- For the real closed loop, from `xᵀPx ≤ 1` at `t = 0`, with `|w(t)|² ≤ μ`, every limit
holds for every `t ≥ 0`. -/
theorem VerifiedCTInvariantEllipsoid.limit_le (V : VerifiedCTInvariantEllipsoid)
    {w : ℝ → Fin V.m → ℝ} {x : ℝ → Fin V.n → ℝ} (hx : V.G.toDLTI.castRat.IsSolution w x)
    (hw : ∀ t, w t ⬝ᵥ w t ≤ V.cert.mu) (h0 : quadForm V.cert.toCert.castRat.P (x 0) ≤ 1)
    (j : Fin V.q) {t : ℝ} (ht : 0 ≤ t) : (V.cert.toCert.castRat.H j ⬝ᵥ x t) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.map_rat.limit_le hx hw h0 j ht

/-- For the real closed loop, from every `x(0)` in the convex hull of the `starts` (cast to
`ℝ`), with `|w(t)|² ≤ μ`, every limit holds for every `t ≥ 0`. -/
theorem VerifiedCTInvariantEllipsoid.hull_limit_le (V : VerifiedCTInvariantEllipsoid)
    {w : ℝ → Fin V.m → ℝ} {x : ℝ → Fin V.n → ℝ} (hx : V.G.toDLTI.castRat.IsSolution w x)
    (hw : ∀ t, w t ⬝ᵥ w t ≤ V.cert.mu)
    (h0 : x 0 ∈ convexHull ℝ ((fun s i => (s i : ℝ)) '' {s | s ∈ V.starts}))
    (j : Fin V.q) {t : ℝ} (ht : 0 ≤ t) : (V.cert.toCert.castRat.H j ⬝ᵥ x t) ^ 2 ≤ V.cert.b2 j := by
  refine V.valid_model.map_rat.limit_le_of_mem_convexHull ?_ hx hw h0 j ht
  rintro _ ⟨s, hs, rfl⟩
  change quadForm ((MatQ.asMat V.cert.P).map Rat.cast) (fun i => (s i : ℝ)) ≤ 1
  rw [quadForm_map_ratCast]
  exact_mod_cast V.hstarts_model s hs

/-- The verified certificate is valid for the model. -/
theorem VerifiedSwitchedEllipsoid.valid_model (V : VerifiedSwitchedEllipsoid) :
    V.cert.toCert.Valid fun j => (V.G j).toDLTI :=
  SwitchedInvariantEllipsoidCertQ.valid_iff.1 V.valid

/-- The given starts lie in the ellipsoid, for `Englib.quadForm`. -/
theorem VerifiedSwitchedEllipsoid.hstarts_model (V : VerifiedSwitchedEllipsoid) :
    ∀ s ∈ V.starts, quadForm (MatQ.asMat V.cert.P) s ≤ 1 := fun s hs => by
  rw [← MatQ.quad_eq]; exact V.hstarts s hs

/-- From `xᵀPx ≤ 1`, for every switching sequence and every disturbance with `|w[k]|² ≤ μ`,
every limit holds at every step. -/
theorem VerifiedSwitchedEllipsoid.limit_le (V : VerifiedSwitchedEllipsoid) {s : ℕ → Fin V.r}
    {x : ℕ → Fin V.n → ℚ} {w : ℕ → Fin V.m → ℚ}
    (hx : ∀ k, x (k + 1) = (V.G (s k)).toDLTI.step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu)
    (h0 : quadForm V.cert.P (x 0) ≤ 1) (j : Fin V.q) (k : ℕ) :
    (V.cert.H j ⬝ᵥ x k) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.limit_le hx hw h0 j k

/-- **Bounded uncertain parameters**: if `x[k+1] = M[k] x[k] + N[k] w[k]` with every
`(M[k], N[k])` in the convex hull of the modes' pairs `(A, B)` (parameters within their bounds,
possibly changing at every step), `|w[k]|² ≤ μ` and `x[0]ᵀPx[0] ≤ 1`, every limit holds at
every step. -/
theorem VerifiedSwitchedEllipsoid.robust_limit_le (V : VerifiedSwitchedEllipsoid)
    {M : ℕ → Matrix (Fin V.n) (Fin V.n) ℚ} {N : ℕ → Matrix (Fin V.n) (Fin V.m) ℚ}
    (hMN : ∀ k, (M k, N k) ∈ convexHull ℚ (Set.range fun j => ((V.G j).toDLTI.A, (V.G j).toDLTI.B)))
    {x : ℕ → Fin V.n → ℚ} {w : ℕ → Fin V.m → ℚ} (hx : ∀ k, x (k + 1) = M k *ᵥ x k + N k *ᵥ w k)
    (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu) (h0 : quadForm V.cert.P (x 0) ≤ 1) (j : Fin V.q)
    (k : ℕ) : (V.cert.H j ⬝ᵥ x k) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.limit_le_of_mem_convexHull_modes hMN hx hw h0 j k

/-- From every `x[0]` in the convex hull of the `starts`, for every switching sequence and
every disturbance with `|w[k]|² ≤ μ`, every limit holds at every step. -/
theorem VerifiedSwitchedEllipsoid.hull_limit_le (V : VerifiedSwitchedEllipsoid)
    {s : ℕ → Fin V.r} {x : ℕ → Fin V.n → ℚ} {w : ℕ → Fin V.m → ℚ}
    (hx : ∀ k, x (k + 1) = (V.G (s k)).toDLTI.step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu)
    (h0 : x 0 ∈ convexHull ℚ {s | s ∈ V.starts}) (j : Fin V.q) (k : ℕ) :
    (V.cert.H j ⬝ᵥ x k) ^ 2 ≤ V.cert.b2 j :=
  V.valid_model.limit_le_of_mem_convexHull V.hstarts_model hx hw h0 j k

end Englib.Cert
