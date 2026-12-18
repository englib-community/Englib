/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Truss.Stability
public import Englib.Civil.Truss.Assembly

/-!
# Truss stability certificates: what they mean

The theorems about verified `truss-stability` certificates (`Englib.Cert.Civil.Truss.Stability`)
that need Mathlib. The checker's checks over `Rat` are the model's (`Mesh.AssemblyQ.valid_iff`,
`Mesh.RigidBaseQ.valid_iff`, `Boundary.isMechanismQ_iff`, `Boundary.staticsQ_eq`,
`Boundary.numRestraintsQ_eq`), so the model's theorems hold for them.

## Main statements

* `Cert.mul_eq_sum_support`: sparse matrix products only need the nonzero columns of each row.
* `Boundary.RightInvOk.loadCarrying`, `Boundary.StableQ.loadCarrying`: each of the three checked
  proofs shows that the truss carries every load.
* `Cert.VerifiedStable.loadCarrying`, `Cert.VerifiedStable.isDeterminate`,
  `Cert.VerifiedMechanism.not_loadCarrying`.
-/

@[expose] public section

open Matrix

namespace Englib

variable {n d : ℕ} {M : Mesh n d ℚ} {B : Boundary M}

/-- **Sparse products.** If row `i` of `X` vanishes outside `supp i`, the
product `X * Y` only needs the columns in `supp i`. -/
theorem Cert.mul_eq_sum_support {ι κ ν R : Type} [Fintype κ] [NonUnitalNonAssocSemiring R]
    (X : Matrix ι κ R) (Y : Matrix κ ν R) (supp : ι → Finset κ)
    (h : ∀ i c, c ∉ supp i → X i c = 0) :
    X * Y = fun i l => ∑ c ∈ supp i, X i c * Y c l := by
  ext i l
  rw [Matrix.mul_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by rw [h i c hc, zero_mul]).symm

/-- The listed directions are restrained, for every index. -/
theorem Boundary.ListedRestrained.all {r : ℕ} {rd : Fin r → Fin n × Fin d}
    (h : B.ListedRestrained rd) (t : Fin r) : B.Restrained (rd t).1 (rd t).2 :=
  h t (MatQ.LawfulEnum.complete t)

/-- **A checked sparse right inverse shows that the truss carries every load.** -/
theorem Boundary.RightInvOk.loadCarrying {r : ℕ} {rd : Fin r → Fin n × Fin d}
    {S : Fin n × Fin d → Fin M.numElements ⊕ Fin r → ℚ}
    {G : Fin M.numElements ⊕ Fin r → Fin n × Fin d → ℚ}
    {supp : Fin n × Fin d → List (Fin M.numElements ⊕ Fin r)}
    (h : B.RightInvOk rd S G supp) : B.LoadCarrying := by
  classical
  obtain ⟨hr, hS, hnd, hG⟩ := h
  have c := fun {ι : Type} [MatQ.Enum ι] [MatQ.LawfulEnum ι] (i : ι) =>
    MatQ.LawfulEnum.complete i
  refine B.loadCarrying_of_submatrix (Sum.map id fun t => ⟨rd t, hr.all t⟩) (MatQ.asMat G) ?_
  have hSe : B.staticsMatrix.submatrix id (Sum.map id fun t => ⟨rd t, hr.all t⟩) =
      MatQ.asMat S := by
    funext p c'
    exact ((hS p (c p) c' (c c')).1.trans (B.staticsQ_eq rd hr.all p c')).symm
  rw [hSe]
  ext p p'
  rw [Matrix.mul_apply, Matrix.one_apply, ← hG p (c p) p' (c p'),
    ← List.sum_toFinset _ (hnd p (c p))]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c' _ hc' => ?_).symm
  simp only [MatQ.asMat]
  rw [(hS p (c p) c' (c c')).2 (by simpa using hc'), zero_mul]

/-- **Each of the three checked proofs shows that the truss carries every load.** -/
theorem Boundary.StableQ.loadCarrying (h : B.StableQ) : B.LoadCarrying := by
  cases h with
  | rightInv rd S G supp h => exact h.loadCarrying
  | ground A h => exact Boundary.loadCarrying_of_assembly (A.valid_iff.1 h)
  | rigid F A rd L hF hA hL =>
    obtain ⟨hr, hL⟩ := hL
    have h3 := MatQ.same_iff.1 hL
    rw [MatQ.mul_eq, MatQ.one_eq] at h3
    exact Boundary.loadCarrying_of_rigidBase_rows (F.valid_iff.1 hF) (A.valid_iff.1 hA)
      (fun t => ⟨rd t, hr.all t⟩) (L := MatQ.asMat L) h3

end Englib

namespace Englib.Cert

/-- **A verified stable truss carries every load.** -/
theorem VerifiedStable.loadCarrying (V : VerifiedStable) : V.bc.LoadCarrying :=
  V.carries.loadCarrying

/-- A verified-determinate truss is statically determinate. -/
theorem VerifiedStable.isDeterminate (V : VerifiedStable) (h : V.determinate = true) :
    V.bc.Determinate :=
  V.bc.determinate_of_loadCarrying_of_count V.loadCarrying
    (V.bc.numRestraintsQ_eq ▸ V.determinate_spec h)

/-- The mechanism, in the model's words. -/
theorem VerifiedMechanism.isMechanism' (V : VerifiedMechanism) : V.bc.IsMechanism V.u :=
  (V.bc.isMechanismQ_iff V.u).1 V.isMechanism

/-- The mechanism is not zero. -/
theorem VerifiedMechanism.nonzero' (V : VerifiedMechanism) : V.u ≠ 0 := by
  obtain ⟨i, _, k, _, h⟩ := V.nonzero
  intro hu
  exact h (by simp [hu])

/-- A verified mechanism shows that some load cannot be carried. -/
theorem VerifiedMechanism.not_loadCarrying (V : VerifiedMechanism) : ¬ V.bc.LoadCarrying :=
  V.bc.not_loadCarrying_of_mechanism V.isMechanism' V.nonzero'

end Englib.Cert
