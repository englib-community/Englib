/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.PolygonSection
public import Englib.Core.Structure.PolygonSection
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Cross-section certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPolygonSection.centred_eq`.
* `Cert.VerifiedPolygonSection.Iy_eq`.
* `Cert.VerifiedPolygonSection.Iz_eq`.
* `Cert.VerifiedPolygonSection.Iyz_eq`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

open PolygonSection

/-- The checker's `sectionMoments` is the outer ring's moments plus the holes'. -/
theorem sectionMoments_eq {n h : ℕ} (outer : Fin n → Pt) (holes : Fin h → Ring) :
    sectionMoments outer holes = ringMoments outer + ∑ a, ringMoments (holes a).2 := by
  simp only [sectionMoments, ringMomentsQ_eq, Fin.sum_ofFn]

namespace VerifiedPolygonSection

/-- The section moved so that its centroid is at the origin. -/
def centred (V : VerifiedPolygonSection) : Moments :=
  sectionMoments (shift V.outer (-V.cy, -V.cz)) fun a => ⟨_, shift (V.holes a).2 (-V.cy, -V.cz)⟩

/-- The moments of the centred section are the centroidal ones. -/
theorem centred_eq (V : VerifiedPolygonSection) :
    V.centred = (sectionMoments V.outer V.holes).centroidal := by
  have hA : (sectionMoments V.outer V.holes).A ≠ 0 := V.area_eq ▸ V.area_pos.ne'
  rw [← Moments.centroidal_eq _ hA, ← V.area_eq, ← V.cy_eq, ← V.cz_eq]
  unfold centred
  rw [sectionMoments_eq, sectionMoments_eq]
  simp only [fanMoments_translate]
  change shiftHom _ _ + ∑ x, shiftHom _ _ = shiftHom _ (_ + _)
  rw [map_add, map_sum]

/-- **`Iy` is `∫ z²` over the section moved so that its centroid is at the origin.** -/
theorem Iy_eq (V : VerifiedPolygonSection) : V.Iy = V.centred.ZZ := by
  rw [V.centred_eq]; exact V.moments_eq.1

/-- **`Iz` is `∫ y²` over the section moved so that its centroid is at the origin.** -/
theorem Iz_eq (V : VerifiedPolygonSection) : V.Iz = V.centred.YY := by
  rw [V.centred_eq]; exact V.moments_eq.2.1

/-- **`Iyz` is `∫ y z` over the section moved so that its centroid is at the origin.** -/
theorem Iyz_eq (V : VerifiedPolygonSection) : V.Iyz = V.centred.YZ := by
  rw [V.centred_eq]; exact V.moments_eq.2.2

end VerifiedPolygonSection

end Englib.Cert
