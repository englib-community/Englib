/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Controllability
public import Englib.Core.Dynamics.Controllability

/-!
# Controllability certificates: what they prove

The theorems about `Englib.Cert.Core.Dynamics.Controllability`, kept apart so that the checker
runs without Mathlib: the stored arrays read as Mathlib matrices (`toM`, `castM`), the checks
give the input and state formulas, and the meaning of a verified certificate.

## Main statements

* `Cert.CtrlOk.inputFormula`, `Cert.ObsOk.stateFormula`: the checker's proofs give the input
  formula `Σ A^k B K k = I` and the state formula `Σ L k C A^k = I`.
* `Cert.VerifiedControllability.reach`, `Cert.VerifiedControllability.recover`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Finset

namespace Englib.Cert

/-- A matrix stored as an array of rows, read as a Mathlib matrix (missing entries are 0). -/
def toM {α : Type} [Zero α] {r c : ℕ} (a : Array (Array α)) : Matrix (Fin r) (Fin c) α :=
  Matrix.of fun i j => getE a i.val j.val

/-- A stored matrix of whole numbers, read modulo `q`. -/
def castM (q : ℕ) {r c : ℕ} (a : Array (Array ℕ)) : Matrix (Fin r) (Fin c) (ZMod q) :=
  Matrix.of fun i j => ((a.getD i.val #[]).getD j.val 0 : ZMod q)

instance : Fact (1 < modulus) := ⟨by norm_num [modulus]⟩

/-- Reading an array made by `Array.ofFn` gives the function's value. -/
theorem getD_ofFn {β : Type} {r : ℕ} (f : Fin r → β) (i : Fin r) (d : β) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD]


/-- **The stored product is the matrix product.** -/
theorem toM_mulA (r k c : ℕ) (a b : Array (Array ℚ)) :
    (toM (mulA r k c a b) : Matrix (Fin r) (Fin c) ℚ) =
      toM (r := r) (c := k) a * toM (r := k) (c := c) b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  simp only [toM, mulA, Matrix.of_apply, getE, getD_ofFn]


theorem toM_eq_of_eqA {r c : ℕ} {a b : Array (Array ℚ)} (h : eqA r c a b = true) :
    (toM a : Matrix (Fin r) (Fin c) ℚ) = toM b := by
  ext i j
  simp only [eqA, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h i j


/-- **The sum check is the matrix identity.** -/
theorem sum_eq_one_of_sumIsId {n s c : ℕ} {X Y : Array (Array (Array ℚ))}
    (h : sumIsId n c s X Y = true) :
    ∑ k ∈ range n, (toM (X.getD k #[]) : Matrix (Fin c) (Fin s) ℚ) *
      (toM (Y.getD k #[]) : Matrix (Fin s) (Fin c) ℚ) = 1 := by
  ext i j
  simp only [sumIsId, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  rw [Matrix.sum_apply, Matrix.one_apply, ← h i j, Finset.sum_eq_multiset_sum, Finset.range_val,
    Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  congr 1


/-- **The chain gives the powers**: `P k = A^k B` for `k < n`. -/
theorem ctrlChain_pow {n m : ℕ} {A B : Array (Array ℚ)} {P : Array (Array (Array ℚ))}
    (h : ctrlChainB n m A B P = true) :
    ∀ k < n, (toM (P.getD k #[]) : Matrix (Fin n) (Fin m) ℚ) =
      (toM A : Matrix (Fin n) (Fin n) ℚ) ^ k * toM B := by
  simp only [ctrlChainB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h0, hs⟩ := h
  intro k
  induction k with
  | zero => intro _; rw [toM_eq_of_eqA h0, pow_zero, Matrix.one_mul]
  | succ k ih =>
    intro hk
    rcases hs k (by omega) with h1 | h1
    · exact absurd hk h1
    · rw [toM_eq_of_eqA h1, toM_mulA, ih (by omega), pow_succ', Matrix.mul_assoc]


/-- **The chain gives the powers**: `Q k = C A^k` for `k < n`. -/
theorem obsChain_pow {n p : ℕ} {A C : Array (Array ℚ)} {Q : Array (Array (Array ℚ))}
    (h : obsChainB n p A C Q = true) :
    ∀ k < n, (toM (Q.getD k #[]) : Matrix (Fin p) (Fin n) ℚ) =
      toM C * (toM A : Matrix (Fin n) (Fin n) ℚ) ^ k := by
  simp only [obsChainB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h0, hs⟩ := h
  intro k
  induction k with
  | zero => intro _; rw [toM_eq_of_eqA h0, pow_zero, Matrix.mul_one]
  | succ k ih =>
    intro hk
    rcases hs k (by omega) with h1 | h1
    · exact absurd hk h1
    · rw [toM_eq_of_eqA h1, toM_mulA, ih (by omega), pow_succ, Matrix.mul_assoc]


theorem inputFormula_of_ctrlB {n m : ℕ} {A B : Array (Array ℚ)} {P Ks : Array (Array (Array ℚ))}
    (h : ctrlB n m A B P Ks = true) :
    StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ) (toM B : Matrix (Fin n) (Fin m) ℚ)
      (fun k => toM (Ks.getD k #[])) := by
  simp only [ctrlB, Bool.and_eq_true] at h
  have hp := ctrlChain_pow h.1
  rw [StateSpace.InputFormula, ← sum_eq_one_of_sumIsId h.2]
  exact sum_congr rfl fun k hk => by rw [hp k (mem_range.1 hk)]


theorem stateFormula_of_obsB {n p : ℕ} {A C : Array (Array ℚ)} {Q Ls : Array (Array (Array ℚ))}
    (h : obsB n p A C Q Ls = true) :
    StateSpace.StateFormula (toM A : Matrix (Fin n) (Fin n) ℚ) (toM C : Matrix (Fin p) (Fin n) ℚ)
      (fun k => toM (Ls.getD k #[])) := by
  simp only [obsB, Bool.and_eq_true] at h
  have hq := obsChain_pow h.1
  rw [StateSpace.StateFormula, ← sum_eq_one_of_sumIsId h.2]
  exact sum_congr rfl fun k hk => by rw [hq k (mem_range.1 hk)]


theorem stuck_of_stuckB {n m : ℕ} {A B : Array (Array ℚ)} {P : Array (Array (Array ℚ))}
    {w : Array ℚ} (h : stuckB n m A B P w = true) :
    toV (n := n) w ≠ 0 ∧ ∀ k < n, toV w ᵥ* ((toM A : Matrix (Fin n) (Fin n) ℚ) ^ k *
      (toM B : Matrix (Fin n) (Fin m) ℚ)) = 0 := by
  simp only [stuckB, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨i, hi⟩, hc⟩, hz⟩ := h
  refine ⟨fun h0 => hi (by rw [h0]; rfl), fun k hk => ?_⟩
  rw [← ctrlChain_pow hc k hk]
  funext l
  rw [vecMul, dotProduct, ← List.sum_ofFn, List.ofFn_eq_map]
  exact hz k hk l trivial


theorem blind_of_blindB {n p : ℕ} {A C : Array (Array ℚ)} {Q : Array (Array (Array ℚ))}
    {v : Array ℚ} (h : blindB n p A C Q v = true) :
    toV (n := n) v ≠ 0 ∧ ∀ k < n, ((toM C : Matrix (Fin p) (Fin n) ℚ) *
      (toM A : Matrix (Fin n) (Fin n) ℚ) ^ k) *ᵥ toV v = 0 := by
  simp only [blindB, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨i, hi⟩, hc⟩, hz⟩ := h
  refine ⟨fun h0 => hi (by rw [h0]; rfl), fun k hk => ?_⟩
  rw [← obsChain_pow hc k hk]
  funext l
  rw [mulVec, dotProduct, ← List.sum_ofFn, List.ofFn_eq_map]
  exact hz k hk l trivial


theorem map_of_scaledB {r c : ℕ} {d : ℚ} {a : Array (Array ℚ)} {z : Array (Array ℤ)}
    (h : scaledB r c d a z = true) :
    (toM z : Matrix (Fin r) (Fin c) ℤ).map (Int.castRingHom ℚ) = d • (toM a) := by
  ext i j
  simp only [scaledB, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  simpa [toM] using h i j


theorem cast_dotN (q : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    ((dotN q f g k : ℕ) : ZMod q) = ∑ l ∈ range k, (f l : ZMod q) * g l := by
  induction k with
  | zero => simp [dotN]
  | succ k ih =>
    rw [dotN, List.range_succ, List.foldl_append, ← dotN, Finset.sum_range_succ, ← ih]
    simp


theorem castM_mulN (q r k c : ℕ) (a b : Array (Array ℕ)) :
    (castM q (mulN q r k c a b) : Matrix (Fin r) (Fin c) (ZMod q)) =
      castM q (r := r) (c := k) a * castM q (r := k) (c := c) b := by
  ext i j
  simp only [castM, mulN, Matrix.of_apply, getD_ofFn, Matrix.mul_apply, cast_dotN]
  exact (Fin.sum_univ_eq_sum_range (fun l => ((a.getD i.val #[]).getD l 0 : ZMod q) *
    ((b.getD l #[]).getD j.val 0 : ZMod q)) k).symm


theorem castM_addN (q r c : ℕ) (a b : Array (Array ℕ)) :
    (castM q (addN q r c a b) : Matrix (Fin r) (Fin c) (ZMod q)) = castM q a + castM q b := by
  ext i j
  simp [castM, addN]


theorem castM_zeroN (q r c : ℕ) : (castM q (zeroN r c) : Matrix (Fin r) (Fin c) (ZMod q)) = 0 := by
  ext i j
  simp [castM, zeroN, Array.getD]


theorem accN_spec (q n m : ℕ) (A B : Array (Array ℕ)) (Ks : Array (Array (Array ℕ))) (k : ℕ) :
    (castM q (accN q n m A B Ks k).1 : Matrix (Fin n) (Fin m) (ZMod q)) =
        (castM q A : Matrix (Fin n) (Fin n) (ZMod q)) ^ k * castM q B ∧
      (castM q (accN q n m A B Ks k).2 : Matrix (Fin n) (Fin n) (ZMod q)) =
        ∑ j ∈ range k, (castM q A : Matrix (Fin n) (Fin n) (ZMod q)) ^ j *
          (castM q B : Matrix (Fin n) (Fin m) (ZMod q)) * castM q (Ks.getD j #[]) := by
  induction k with
  | zero => simp [accN, castM_zeroN]
  | succ k ih =>
    simp only [accN, castM_mulN, castM_addN, ih.1, ih.2, Finset.sum_range_succ, pow_succ',
      Matrix.mul_assoc]
    exact ⟨trivial, trivial⟩


theorem castM_eq_one_of_isIdN (q : ℕ) {n : ℕ} {a : Array (Array ℕ)} (h : isIdN n a = true) :
    (castM q a : Matrix (Fin n) (Fin n) (ZMod q)) = 1 := by
  ext i j
  simp only [isIdN, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rw [castM, Matrix.of_apply, h i j, Matrix.one_apply]
  split_ifs <;> simp


theorem inputFormula_of_ctrlModB (q : ℕ) {n m : ℕ} {A B : Array (Array ℕ)}
    {Ks : Array (Array (Array ℕ))} (h : ctrlModB q n m A B Ks = true) :
    StateSpace.InputFormula (castM q A : Matrix (Fin n) (Fin n) (ZMod q))
      (castM q B : Matrix (Fin n) (Fin m) (ZMod q)) (fun k => castM q (Ks.getD k #[])) := by
  unfold StateSpace.InputFormula
  rw [← (accN_spec q n m A B Ks n).2]
  exact castM_eq_one_of_isIdN q h


theorem castM_natRep (q : ℕ) [NeZero q] {r c : ℕ} (z : Array (Array ℤ)) :
    (castM q (natRep q z) : Matrix (Fin r) (Fin c) (ZMod q)) =
      (toM z : Matrix (Fin r) (Fin c) ℤ).map (Int.castRingHom (ZMod q)) := by
  have key : ∀ x : ℤ, (((x % q).toNat : ℕ) : ZMod q) = (x : ZMod q) := fun x => by
    have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, ZMod.intCast_mod]
  ext i j
  simp only [castM, natRep, toM, getE, Matrix.of_apply, Matrix.map_apply, eq_intCast]
  rcases Nat.lt_or_ge i.val z.size with hi | hi
  · simp only [Array.getD, Array.size_map, hi, dite_true]
    rcases Nat.lt_or_ge j.val z[i.val].size with hj | hj
    · simp [hj, key]
    · simp [Nat.not_lt.2 hj]
  · simp [Array.getD, Nat.not_lt.2 hi]


theorem toM_transA {β : Type} [CommRing β] (r c : ℕ) (a : Array (Array β)) :
    (toM (transA r c a) : Matrix (Fin c) (Fin r) β) = (toM a : Matrix (Fin r) (Fin c) β)ᵀ := by
  ext j i
  simp only [toM, transA, Matrix.of_apply, Matrix.transpose_apply, getE, getD_ofFn]


/-- **The fast proof of controllability**: the input formula modulo `modulus`, for `d A` and
`d B` as whole numbers, gives an input formula for `A`, `B` over `ℚ`. -/
theorem ctrl_of_mod {n m : ℕ} {A B : Array (Array ℚ)} {d : ℚ} {Az Bz : Array (Array ℤ)}
    {Ks : Array (Array (Array ℕ))} (hA : scaledB n n d A Az = true)
    (hB : scaledB n m d B Bz = true)
    (h : ctrlModB modulus n m (natRep modulus Az) (natRep modulus Bz) Ks = true) :
    ∃ Kf, StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM B : Matrix (Fin n) (Fin m) ℚ) Kf := by
  have : NeZero modulus := ⟨by norm_num [modulus]⟩
  have h1 := inputFormula_of_ctrlModB modulus h
  rw [castM_natRep, castM_natRep] at h1
  obtain ⟨Kf, hK⟩ := StateSpace.inputFormula_of_mod _ _ h1
  rw [map_of_scaledB hA, map_of_scaledB hB] at hK
  exact ⟨_, StateSpace.inputFormula_of_smul d hK⟩


/-- **Observability from the transposed system**: an input formula for `(Aᵀ, Cᵀ)` gives a
state formula for `(A, C)`. -/
theorem obs_of_transpose {n p : ℕ} {A C : Array (Array ℚ)}
    (h : ∃ Kf, StateSpace.InputFormula (toM (transA n n A) : Matrix (Fin n) (Fin n) ℚ)
      (toM (transA p n C) : Matrix (Fin n) (Fin p) ℚ) Kf) :
    ∃ L, StateSpace.StateFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM C : Matrix (Fin p) (Fin n) ℚ) L := by
  obtain ⟨Kf, hK⟩ := h
  rw [toM_transA, toM_transA] at hK
  exact ⟨_, StateSpace.stateFormula_of_transpose hK⟩


/-- **The fast proof gives an input formula** over `ℚ`. -/
theorem CtrlModOk.inputFormula {n m : ℕ} {A B : Array (Array ℚ)} (h : CtrlModOk n m A B) :
    ∃ Kf, StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM B : Matrix (Fin n) (Fin m) ℚ) Kf :=
  let ⟨_, _, _, _, hA, hB, hK⟩ := h
  ctrl_of_mod hA hB hK

/-- **The checker's proof of controllability gives an input formula.** -/
theorem CtrlOk.inputFormula {n m : ℕ} {A B : Array (Array ℚ)} (h : CtrlOk n m A B) :
    ∃ Kf, StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM B : Matrix (Fin n) (Fin m) ℚ) Kf := by
  rcases h with h | ⟨_, _, h⟩
  · exact h.inputFormula
  · exact ⟨_, inputFormula_of_ctrlB h⟩

/-- **The checker's proof of observability gives a state formula.** -/
theorem ObsOk.stateFormula {n p : ℕ} {A C : Array (Array ℚ)} (h : ObsOk n p A C) :
    ∃ L, StateSpace.StateFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM C : Matrix (Fin p) (Fin n) ℚ) L := by
  rcases h with h | ⟨_, _, h⟩
  · exact obs_of_transpose h.inputFormula
  · exact ⟨_, stateFormula_of_obsB h⟩

/-- **The inputs bring the system from rest to any state `x` in `n` steps.** -/
theorem VerifiedControllability.reach (V : VerifiedControllability) {P : CtrlProof V.n V.A}
    (_ : V.ctrl = some P) (x : Fin V.n → ℚ) :
    ∃ u, (⟨toM V.A, toM P.B, 0, 0⟩ : DLTI ℚ V.n P.m 0).traj 0 u V.n = x :=
  let ⟨_, hK⟩ := P.ok.inputFormula
  StateSpace.controllable (G := ⟨toM V.A, toM P.B, 0, 0⟩) hK x

/-- **The first `n` outputs give the starting state** (no input), by a fixed formula. -/
theorem VerifiedControllability.recover (V : VerifiedControllability) {P : ObsProof V.n V.A}
    (_ : V.obs = some P) : ∃ L : ℕ → Matrix (Fin V.n) (Fin P.p) ℚ, ∀ x₀,
      ∑ k ∈ range V.n, L k *ᵥ (⟨toM V.A, 0, toM P.C, 0⟩ : DLTI ℚ V.n 0 P.p).outputs x₀ 0 k = x₀ :=
  let ⟨L, hL⟩ := P.ok.stateFormula
  ⟨L, StateSpace.recover (G := ⟨toM V.A, 0, toM P.C, 0⟩) hL⟩

end Englib.Cert
