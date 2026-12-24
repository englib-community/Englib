/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.MeshQuality
public import Englib.Core.FiniteElement.Quality
public import Englib.Core.Elementary.CosPi
public import Englib.Core.Elementary.Exp

/-!
# What a verified `mesh-quality` certificate means

For every element of the mesh:
* its Jacobian determinants are positive (`VerifiedMesh.jac_pos`); for a quadrilateral, that
  of its bilinear map is positive at every point of the unit square (`VerifiedMesh.quad_pos`);
* every angle `θ` between the vectors `u`, `v` of `MeshQuality.anglePairs` has
  `u · v ≤ cos(minAngle) |u| |v|` and `u · v ≥ cos(maxAngle) |u| |v|`, so
  `minAngle ≤ θ ≤ maxAngle` (`VerifiedMesh.angle_ge`, `VerifiedMesh.angle_le`; angles in
  degrees, `π` exact);
* every edge is at most `maxEdge` long (`VerifiedMesh.edge_le`).
-/

@[expose] public section

namespace Englib.Cert

open Englib.MeshQuality Englib.TrigBounds Englib.ExpBounds

namespace VerifiedMesh

variable (V : VerifiedMesh)

/-- **Every Jacobian determinant is positive**: no element is inverted or flat. -/
theorem jac_pos : ∀ e ∈ V.elements, ∀ J ∈ jacs V.shape (corners V.nodes e), 0 < J :=
  fun _ he => elemOk_jac (meshOk_elem V.ok he)

/-- **A quadrilateral does not fold**: the Jacobian determinant of its bilinear map is positive
on the whole unit square. -/
theorem quad_pos (hs : V.shape = .quad) : ∀ e ∈ V.elements, ∀ ξ η : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ η →
    η ≤ 1 → 0 < quadJac (corners V.nodes e) ξ η := by
  intro e he ξ η a b c d
  have h := meshOk_elem V.ok he
  rw [hs] at h
  exact elemOk_quad h ξ η a b c d

/-- **Every angle is at least `minAngle`** (in degrees): its cosine is at most
`cos (π minAngle / 180)`. -/
theorem angle_ge {a : ℚ} (ha : V.minA = some a) : ∀ e ∈ V.elements,
    ∀ p ∈ anglePairs V.shape (corners V.nodes e), ((vdot p.1 p.2 : ℚ) : ℝ) ≤
      Real.cos (Real.pi * (a / 180 : ℚ)) *
        (√((vdot p.1 p.1 : ℚ) : ℝ) * √((vdot p.2 p.2 : ℚ) : ℝ)) := by
  intro e he p hp
  have h := elemOk_minCos (meshOk_elem V.ok he) (c := roundDown (cosPiLoQ (a / 180)))
    (by simp [meshClaims, ha]) p hp
  have hc : ((roundDown (cosPiLoQ (a / 180)) : ℚ) : ℝ) ≤ Real.cos (Real.pi * (a / 180 : ℚ)) := by
    refine le_trans ?_ (cosPiLo_le (a / 180))
    rw [← cosPiLoQ_eq]; exact_mod_cast roundDown_le _
  exact h.trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- **Every angle is at most `maxAngle`** (in degrees): its cosine is at least
`cos (π maxAngle / 180)`. -/
theorem angle_le {b : ℚ} (hb : V.maxA = some b) : ∀ e ∈ V.elements,
    ∀ p ∈ anglePairs V.shape (corners V.nodes e),
      Real.cos (Real.pi * (b / 180 : ℚ)) *
          (√((vdot p.1 p.1 : ℚ) : ℝ) * √((vdot p.2 p.2 : ℚ) : ℝ)) ≤ ((vdot p.1 p.2 : ℚ) : ℝ) := by
  intro e he p hp
  have h := elemOk_maxCos (meshOk_elem V.ok he) (c := roundUp (cosPiHiQ (b / 180)))
    (by simp [meshClaims, hb]) p hp
  have hc : Real.cos (Real.pi * (b / 180 : ℚ)) ≤ ((roundUp (cosPiHiQ (b / 180)) : ℚ) : ℝ) := by
    refine le_trans (le_cosPiHi (b / 180)) ?_
    rw [← cosPiHiQ_eq]; exact_mod_cast le_roundUp _
  exact (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans h

/-- **Every edge is at most `maxEdge` long.** -/
theorem edge_le {h : ℚ} (hh : V.hmax = some h) : ∀ e ∈ V.elements,
    ∀ v ∈ edgeVecs V.shape (corners V.nodes e), √((vdot v v : ℚ) : ℝ) ≤ h := by
  intro e he v hv
  have h1 := elemOk_edge (meshOk_elem V.ok he) (h2 := h * h) (by simp [meshClaims, hh]) v hv
  have h0 : (0 : ℝ) ≤ h := by exact_mod_cast (V.hpos h hh).le
  rw [Real.sqrt_le_left h0, sq]
  exact_mod_cast h1

end VerifiedMesh

end Englib.Cert
