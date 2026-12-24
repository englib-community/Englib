/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Residual.Defs
public import Englib.Core.Dynamics.CentralDifference
public import Englib.Core.Modes.Shape
public import Englib.Core.Modes.Basis
public import Englib.Core.Modes

/-!
# Natural frequencies from computed modes, by their residuals

An eigenvalue solver in floating point returns mode shapes `v` and values `μ` with
`K v ≈ μ M v`. How close is a true natural frequency? If `r = K v − μ M v` is the residual and
`w` solves `M w = r`, then **some mode has `(λ − μ)² vᵀ M v ≤ wᵀ M w`** (Weinstein's bound;
`exists_near`): write `v` as a sum of modes, each part is multiplied by `λᵢ − μ` in `w`. With
lumped (diagonal) masses, `wᵀ M w = Σ rᵢ² / mᵢ`, so the test needs one product `K v` and no
factorisation: its cost grows linearly with the size of the model.

The bound says that some natural frequency lies in a range, not which one (its number). With
`Core.Modes.Count` (`mode-frequencies`) the number can be proved too, at the cost of a
factorisation.

## Main statements

* `ModeResidual.exists_near`: Weinstein's bound, for any full set of modes.
* `ModeResidual.exists_basis_lumped`: a full set of modes exists for lumped masses.
* `ModeResidual.nearOk_sound`: **the checker's test proves a natural frequency in
  `[lo, hi]` hertz**.

## Summary

- Contents: natural frequencies enclosed from computed mode shapes and their residuals, for
  sparse models with lumped masses
- Results: **some mode has `(λ − μ)² vᵀ M v ≤ rᵀ M⁻¹ r`**

## Field

400299 (Numerical and computational mathematics not elsewhere classified)
-/

@[expose] public section

namespace Englib

namespace ModeResidual

open Matrix CentralDiff ModeCount ModeShape

variable {n : ℕ}

/-- **Weinstein's bound**: if `M w = K v − μ M v`, some mode of any full set has
`(λ − μ)² vᵀ M v ≤ wᵀ M w`. -/
theorem exists_near {K M : Matrix (Fin n) (Fin n) ℝ} (B : ModeBasis K M) (hK : Kᵀ = K)
    (hM : Mᵀ = M) {v w : Fin n → ℝ} {μ : ℝ} (hw : M *ᵥ w = K *ᵥ v - μ • (M *ᵥ v))
    (hv : 0 < v ⬝ᵥ (M *ᵥ v)) :
    ∃ i, (B.lam i - μ) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) ≤ w ⬝ᵥ (M *ᵥ w) := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso; simp [dotProduct] at hv
    · exact ⟨⟨0, h⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => (B.lam i - μ) ^ 2) hn
  refine ⟨i, ?_⟩
  rw [← sum_coef_sq B v, ← sum_coef_sq B w, Finset.mul_sum]
  simp only [coef_w B hK hM hw, mul_pow]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (sq_nonneg _)

/-- **A full set of modes exists for lumped masses** (any symmetric `K`, positive masses). -/
theorem exists_basis_lumped {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = K) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) : Nonempty (ModeBasis K (lumped m)) :=
  exists_modeBasis hK (L := 1) (D := m)
    ⟨by simp [lumped], hm, fun i j h => Matrix.one_apply_ne h.ne, fun i => Matrix.one_apply_eq i⟩

/-- The computed shape as a real vector. -/
noncomputable def vecR (v : Array ℚ) : Fin n → ℝ := fun a => ((v.getD a.val 0 : ℚ) : ℝ)

/-- The share of one entry in row `k` of `K v`, as the checker adds it. -/
def kvPart (v : Array ℚ) (e : Entry) (k : ℕ) : ℚ :=
  (if e.1 = k then e.2.2 * v.getD e.2.1 0 else 0) +
    (if e.2.1 = k then (if e.1 ≠ e.2.1 then e.2.2 * v.getD e.1 0 else 0) else 0)

/-- After a list of entries, each row of the product is its start value plus the shares. -/
theorem foldl_addKv (v : Array ℚ) (L : List Entry) :
    ∀ (A : Array ℚ) (k : ℕ), k < A.size → (L.foldl (addKv v) A).size = A.size ∧
      (L.foldl (addKv v) A).getD k 0 = A.getD k 0 + (L.map fun e => kvPart v e k).sum := by
  induction L with
  | nil => intro A k _; simp
  | cons e t ih =>
    intro A k hk
    have hs : (addKv v A e).size = A.size := by
      simp only [addKv]; split_ifs <;> simp
    have hv : (addKv v A e).getD k 0 = A.getD k 0 + kvPart v e k := by
      have hk' : k < (A.modify e.1 (· + e.2.2 * v.getD e.2.1 0)).size := by simpa using hk
      unfold addKv kvPart
      by_cases h1 : e.1 = e.2.1
      · simp only [h1, ↓reduceIte, getD_modify _ _ _ _ hk, ne_eq, not_true_eq_false]
        split_ifs <;> ring
      · simp only [h1, ↓reduceIte, getD_modify _ _ _ _ hk', getD_modify _ _ _ _ hk, ne_eq,
          not_false_eq_true]
        split_ifs <;> ring
    obtain ⟨h1, h2⟩ := ih (addKv v A e) k (hs ▸ hk)
    refine ⟨by rw [List.foldl_cons, h1, hs], ?_⟩
    rw [List.foldl_cons, h2, hv, List.map_cons, List.sum_cons]
    ring

/-- A coordinate of a unit vector, by an index of `ℕ`. -/
theorem xe_single (k : Fin n) (i : ℕ) :
    xe (Pi.single k (1 : ℝ)) i = if i = k.val then 1 else 0 := by
  unfold xe
  split_ifs with h1 h2 h2
  · subst h2; simp
  · simp [Fin.ext_iff, h2]
  · exact absurd (h2 ▸ k.isLt) h1
  · rfl

/-- A coordinate of the computed shape, by an index of `ℕ` in range. -/
theorem xe_vecR (v : Array ℚ) {i : ℕ} (hi : i < n) :
    xe (vecR (n := n) v) i = ((v.getD i 0 : ℚ) : ℝ) := by
  simp [xe, hi, vecR]

/-- The checker's share is the entry's share in `(K v)ₖ`. -/
theorem kvPart_cast (v : Array ℚ) (e : Entry) (he : e.1 < n ∧ e.2.1 < n) (k : Fin n) :
    ((kvPart v e k.val : ℚ) : ℝ) =
      (e.2.2 : ℝ) * xe (Pi.single k 1) e.1 * xe (vecR (n := n) v) e.2.1 +
      (if e.1 ≠ e.2.1 then (e.2.2 : ℝ) * xe (Pi.single k 1) e.2.1 *
        xe (vecR (n := n) v) e.1 else 0) := by
  rw [xe_single, xe_single, xe_vecR v he.1, xe_vecR v he.2]
  unfold kvPart
  split_ifs <;> push_cast <;> ring

/-- **The checker's one-pass product is `K v`** (entries in range). -/
theorem kmul_eq (E : List Entry) (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (v : Array ℚ)
    (k : Fin n) : (((kmul n E v).getD k.val 0 : ℚ) : ℝ) = (stiff E *ᵥ vecR (n := n) v) k := by
  obtain ⟨-, h⟩ := foldl_addKv v E (Array.replicate n 0) k.val (by simp)
  have h0 : (Array.replicate n (0 : ℚ)).getD k.val 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, k.isLt]
  have hb : (stiff E *ᵥ vecR (n := n) v) k = bil (stiff E) (Pi.single k 1) (vecR v) := by
    simp [bil]
  rw [kmul, h, h0, zero_add, hb, bil_stiff]
  clear h hb
  induction E with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    rw [kvPart_cast v e (hE e (by simp)) k, ih fun e he => hE e (by simp [he])]

/-- A fold of two running sums over `0, …, n − 1` gives the two sums. -/
theorem foldl_pair (f g : ℕ → ℚ) (N : ℕ) :
    (List.range N).foldl (fun acc i => (acc.1 + f i, acc.2 + g i)) ((0 : ℚ), (0 : ℚ)) =
      (∑ i ∈ Finset.range N, f i, ∑ i ∈ Finset.range N, g i) := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldl_append, ih]; simp [Finset.sum_range_succ]

/-- Row `i` of the residual `r = K v − μ M v`, as the checker computes it. -/
def residQ (m : Array ℚ) (E : List Entry) (v : Array ℚ) (μ : ℚ) (i : ℕ) : ℚ :=
  (kmul m.size E v).getD i 0 - μ * m.getD i 0 * v.getD i 0

/-- `w = M⁻¹ r`, as real numbers. -/
noncomputable def wR (m : Array ℚ) (E : List Entry) (v : Array ℚ) (μ : ℚ) : Fin m.size → ℝ :=
  fun i => ((residQ m E v μ i : ℚ) : ℝ) / massR m i

/-- The checker's two sums, written as sums over the unknowns. -/
theorem residSums_eq (m : Array ℚ) (E : List Entry) (v : Array ℚ) (μ : ℚ) :
    residSums m E v μ = (∑ i ∈ Finset.range m.size, residQ m E v μ i * residQ m E v μ i /
      m.getD i 0, ∑ i ∈ Finset.range m.size, m.getD i 0 * v.getD i 0 * v.getD i 0) := by
  rw [← foldl_pair]; rfl

/-- **What the checker's test proves**, for `λ`: if the model is well formed and `nearOk` holds,
then every full set of modes of the stiffness `K` of the entries and the lumped masses has a
mode with `(2 π⁺ lo)² ≤ λ ≤ (2 π⁻ hi)²`. -/
theorem nearOk_lam {m : Array ℚ} {E : List Entry} {v : Array ℚ} {μ lo hi : ℚ}
    (hm : modelOk m E = true) (h : nearOk m E v μ lo hi = true)
    (B : ModeBasis (stiff (n := m.size) E) (lumped (massR m))) :
    ∃ i, (((2 * Modes.piHi * lo) * (2 * Modes.piHi * lo) : ℚ) : ℝ) ≤ B.lam i ∧
      B.lam i ≤ (((2 * Modes.piLo * hi) * (2 * Modes.piLo * hi) : ℚ) : ℝ) := by
  simp only [modelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    at hm
  obtain ⟨hE, hpos⟩ := hm
  simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs2, -⟩, -⟩, ha⟩, hb⟩, h1⟩, h2⟩ := h
  have hmpos : ∀ i : Fin m.size, 0 < massR m i := fun i => by
    simp only [massR]; exact_mod_cast hpos i.val i.isLt
  have hw : lumped (massR m) *ᵥ wR m E v μ =
      stiff E *ᵥ vecR v - (μ : ℝ) • (lumped (massR m) *ᵥ vecR v) := by
    funext i
    have hk := kmul_eq E hE v i
    simp only [lumped, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wR]
    rw [mul_div_cancel₀ _ (hmpos i).ne', ← hk]
    simp only [residQ, massR, vecR]
    push_cast; ring
  have hww : wR m E v μ ⬝ᵥ (lumped (massR m) *ᵥ wR m E v μ) =
      (((residSums m E v μ).1 : ℚ) : ℝ) := by
    rw [residSums_eq]
    push_cast
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hmpos i).ne'
    simp only [massR] at this
    simp only [lumped, Matrix.mulVec_diagonal, wR, massR]
    field_simp
  have hxx : vecR v ⬝ᵥ (lumped (massR m) *ᵥ vecR v) = (((residSums m E v μ).2 : ℚ) : ℝ) := by
    rw [residSums_eq]
    push_cast
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lumped, Matrix.mulVec_diagonal, vecR, massR]
    ring
  have hs2' : (0 : ℝ) < (((residSums m E v μ).2 : ℚ) : ℝ) := by exact_mod_cast hs2
  obtain ⟨i, hl⟩ := exists_near B (stiff_symm E) (lumped_symm _) hw (hxx ▸ hs2')
  rw [hww, hxx] at hl
  refine ⟨i, ?_, ?_⟩
  · have h1' : (((residSums m E v μ).1 : ℚ) : ℝ) ≤ ((μ : ℝ) - ((2 * Modes.piHi * lo) *
        (2 * Modes.piHi * lo) : ℚ)) ^ 2 * (((residSums m E v μ).2 : ℚ) : ℝ) := by
      rw [sq]; exact_mod_cast h1
    have ha' : (((2 * Modes.piHi * lo) * (2 * Modes.piHi * lo) : ℚ) : ℝ) ≤ μ := by
      exact_mod_cast ha
    have hA := le_of_mul_le_mul_right (hl.trans h1') hs2'
    by_contra hc
    nlinarith
  · have h2' : (((residSums m E v μ).1 : ℚ) : ℝ) ≤ ((((2 * Modes.piLo * hi) *
        (2 * Modes.piLo * hi) : ℚ) : ℝ) - μ) ^ 2 * (((residSums m E v μ).2 : ℚ) : ℝ) := by
      rw [sq]; exact_mod_cast h2
    have hb' : (μ : ℝ) ≤ (((2 * Modes.piLo * hi) * (2 * Modes.piLo * hi) : ℚ) : ℝ) := by
      exact_mod_cast hb
    have hB := le_of_mul_le_mul_right (hl.trans h2') hs2'
    by_contra hc
    nlinarith

/-- **What the checker's test proves**: if the model is well formed and `nearOk` holds for a
computed shape, then every full set of modes of the stiffness `K` of the entries and the lumped
masses has a mode whose frequency `√λ / 2π` lies in `[lo, hi]` (hertz if the model's units are
coherent, for example newtons, metres, kilograms and seconds). -/
theorem nearOk_sound {m : Array ℚ} {E : List Entry} {v : Array ℚ} {μ lo hi : ℚ}
    (hm : modelOk m E = true) (h : nearOk m E v μ lo hi = true)
    (B : ModeBasis (stiff (n := m.size) E) (lumped (massR m))) :
    ∃ i, (lo : ℝ) ≤ Real.sqrt (B.lam i) / (2 * Real.pi) ∧
      Real.sqrt (B.lam i) / (2 * Real.pi) ≤ hi := by
  have hlo : (0 : ℝ) ≤ lo := by
    have h' := h
    simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact_mod_cast h'.1.1.1.1.1.2
  have hhi : (lo : ℝ) ≤ hi := by
    have h' := h
    simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact_mod_cast h'.1.1.1.1.2
  obtain ⟨i, ha, hb⟩ := nearOk_lam hm h B
  push_cast at ha hb
  have hπ := Real.pi_pos
  have h1 := Modes.piLo_lt
  have h2 := Modes.lt_piHi
  have hpl : (0 : ℝ) < Modes.piLo := by simp only [Modes.piLo]; norm_num
  refine ⟨i, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hsq : (lo * (2 * Real.pi)) ^ 2 ≤ B.lam i := by
      have : lo * (2 * Real.pi) ≤ 2 * Modes.piHi * lo := by nlinarith
      nlinarith [mul_nonneg hlo hπ.le]
    calc (lo : ℝ) * (2 * Real.pi) = Real.sqrt ((lo * (2 * Real.pi)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (B.lam i) := Real.sqrt_le_sqrt hsq
  · rw [div_le_iff₀ (by positivity)]
    have hsq : B.lam i ≤ (hi * (2 * Real.pi)) ^ 2 := by
      have : 2 * Modes.piLo * hi ≤ hi * (2 * Real.pi) := by nlinarith
      nlinarith [mul_nonneg (hlo.trans hhi) hpl.le]
    calc Real.sqrt (B.lam i) ≤ Real.sqrt ((hi * (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = hi * (2 * Real.pi) := Real.sqrt_sq (by nlinarith)

end ModeResidual

end Englib
