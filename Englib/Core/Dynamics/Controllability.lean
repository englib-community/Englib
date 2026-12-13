/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.StateSpace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Controllability and observability, with proofs both ways

A discrete-time system `x (k+1) = A x k + B u k`, `y k = C x k + D u k` has `n` states.

* **Controllable**: the inputs can bring the state from rest to any target in `n` steps. The
  proof is a formula for the inputs: matrices `K₀, …, K_{n−1}` with
  `B K₀ + A B K₁ + … + A^{n−1} B K_{n−1} = I`. Then the inputs `u t = K_{n−1−t} x` reach `x`.
* **Not controllable**: a direction `w ≠ 0` with `w A^k B = 0` for `k < n`. Then, starting from
  rest, the combination `w · x` stays at 0 forever, whatever the inputs.
* **Observable**: the starting state can be computed from the first `n` outputs. The proof is
  a formula: matrices `L₀, …, L_{n−1}` with `L₀ C + L₁ C A + … + L_{n−1} C A^{n−1} = I`. Then
  `x₀ = L₀ y₀ + … + L_{n−1} y_{n−1}` (no input).
* **Not observable**: a direction `v ≠ 0` with `C A^k v = 0` for `k < n`. Then the starting
  states `x₀` and `x₀ + v` give exactly the same outputs forever, whatever the inputs.

The "forever" parts use the Cayley–Hamilton theorem: every power `A^k` is a combination of
`I, A, …, A^{n−1}`.

## Main definitions

* `StateSpace.InputFormula`, `StateSpace.StateFormula`: the two formulas (the checks).

## Checking modulo a number

`StateSpace.inputFormula_of_mod`: if the formula holds for whole-number matrices read modulo
some `q > 1`, a formula holds over `ℚ`. Computing modulo `q` keeps every number small, where
exact fractions in `A^k B` grow to thousands of digits. `inputFormula_of_smul` clears
denominators and `stateFormula_of_transpose` turns observability into controllability.

## Main statements

* `StateSpace.traj_from_rest`: from rest, `x N = Σ_{t<N} A^{N−1−t} B u t`.
* `StateSpace.pow_eq_sum`: Cayley–Hamilton, `A^k = Σ_{j<n} c j • A^j`.
* `StateSpace.reach`: **with the input formula, every target is reached in `n` steps.**
* `StateSpace.stuck`: **along a direction `w` with `w A^k B = 0` (`k < n`), the inputs never
  move the state.**
* `StateSpace.recover`: **with the state formula, the first `n` outputs give the starting
  state.**
* `StateSpace.same_outputs`: **starting states that differ by `v` with `C A^k v = 0` (`k < n`)
  give the same outputs forever.**

## Implementation notes

Over any field (`ℚ` for certificates). The meaning proved is the discrete-time one. For a
continuous-time model `ẋ = A x + B u` the same matrices give the usual (Kalman) rank test, but
its continuous-time meaning is not proved here.

## Tags

controllability, observability, reachability, Kalman rank test, Cayley–Hamilton, state space

## Summary

- Contents: controllability and observability (rank tests), checked modulo a prime
- Results: **the inputs reach any state in `n` steps**, **the first `n` readings give the starting
  state**; otherwise **a combination the inputs never change**, **a change the sensors never see**
-/

@[expose] public section

open Matrix Finset Polynomial

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] {n m p : ℕ}

/-- **The input formula** (the check for controllability):
`Σ_{k<n} A^k B K k = I`. Over any commutative ring. -/
def InputFormula {K : Type} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K)
    (Kf : ℕ → Matrix (Fin m) (Fin n) K) : Prop :=
  ∑ k ∈ range n, A ^ k * B * Kf k = 1

/-- **The state formula** (the check for observability): `Σ_{k<n} L k C A^k = I`. Over any
commutative ring. -/
def StateFormula {K : Type} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K)
    (L : ℕ → Matrix (Fin n) (Fin p) K) : Prop :=
  ∑ k ∈ range n, L k * (C * A ^ k) = 1

/-- **Observability is controllability of the transposed system**: the input formula for
`(Aᵀ, Cᵀ)` gives the state formula for `(A, C)`. -/
theorem stateFormula_of_transpose {R : Type} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin p) (Fin n) R} {Kf : ℕ → Matrix (Fin p) (Fin n) R}
    (h : InputFormula Aᵀ Cᵀ Kf) : StateFormula A C (fun k => (Kf k)ᵀ) := by
  unfold StateFormula
  unfold InputFormula at h
  apply Matrix.transpose_injective
  rw [Matrix.transpose_sum, Matrix.transpose_one, ← h]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_pow, Matrix.mul_assoc]

/-- **Scaling**: the input formula for `(d A, d B)` gives one for `(A, B)`. This lets a check
work with whole numbers (`d` clears the denominators). -/
theorem inputFormula_of_smul {R : Type} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    {B : Matrix (Fin n) (Fin m) R} (d : R) {Kf : ℕ → Matrix (Fin m) (Fin n) R}
    (h : InputFormula (d • A) (d • B) Kf) : InputFormula A B (fun k => d ^ (k + 1) • Kf k) := by
  unfold InputFormula at h ⊢
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  simp only [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
  rw [mul_comm d]

/-- The sum `Σ A^k B K k`, mapped by a ring map, is the same sum of the mapped matrices. -/
theorem map_inputSum {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (Kf : ℕ → Matrix (Fin m) (Fin n) R) :
    (∑ k ∈ range n, A ^ k * B * Kf k).map f =
      ∑ k ∈ range n, A.map f ^ k * B.map f * (Kf k).map f := by
  rw [← RingHom.mapMatrix_apply, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, ← RingHom.mapMatrix_apply,
    map_pow, RingHom.mapMatrix_apply]

/-- **Full rank modulo `q` gives full rank over `ℚ`.** If the input formula holds for whole-number
matrices `A`, `B` read modulo `q > 1`, then an input formula holds for them over `ℚ`.
Reason: `N = Σ A^k B K̃ k` (with `K̃` whole numbers) is `I` modulo `q`, so `det N ≡ 1 (mod q)` and
`det N ≠ 0`; then `K̃ k N⁻¹` works over `ℚ`. `q` need not be prime. -/
theorem inputFormula_of_mod {q : ℕ} [Fact (1 < q)] (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) {Kq : ℕ → Matrix (Fin m) (Fin n) (ZMod q)}
    (h : InputFormula (A.map (Int.castRingHom (ZMod q))) (B.map (Int.castRingHom (ZMod q))) Kq) :
    ∃ Kf, InputFormula (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) Kf := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  let Kz : ℕ → Matrix (Fin m) (Fin n) ℤ := fun k => (Kq k).map fun x => (x.val : ℤ)
  let N := ∑ k ∈ range n, A ^ k * B * Kz k
  have hKz : ∀ k, (Kz k).map (Int.castRingHom (ZMod q)) = Kq k := fun k => by
    ext i j; simp [Kz]
  have hN : N.map (Int.castRingHom (ZMod q)) = 1 := by
    rw [map_inputSum]; simp_rw [hKz]; exact h
  have hdet : N.det ≠ 0 := by
    intro h0
    have := (Int.castRingHom (ZMod q)).map_det N
    rw [h0, map_zero, RingHom.mapMatrix_apply, hN, Matrix.det_one] at this
    exact zero_ne_one this
  let g := Int.castRingHom ℚ
  have hu : IsUnit (N.map g).det := by
    rw [← RingHom.mapMatrix_apply, ← g.map_det]
    exact isUnit_iff_ne_zero.2 (by simpa [g] using hdet)
  refine ⟨fun k => (Kz k).map g * (N.map g)⁻¹, ?_⟩
  unfold InputFormula
  simp_rw [← Matrix.mul_assoc]
  rw [← Finset.sum_mul, ← map_inputSum, Matrix.mul_nonsing_inv _ hu]

variable (G : DLTI K n m p)

/-- **From rest**, the state after `N` steps is `Σ_{t<N} A^{N−1−t} B u t`. -/
theorem traj_from_rest (u : ℕ → Fin m → K) (N : ℕ) :
    G.traj 0 u N = ∑ t ∈ range N, (G.A ^ (N - 1 - t) * G.B) *ᵥ u t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [traj_succ, ih, step, sum_range_succ, mulVec_sum]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.1 ht
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
        show N - 1 - t + 1 = N + 1 - 1 - t by omega]
    · simp

/-- **Cayley–Hamilton**: every power of `A` is a combination of `I, A, …, A^{n−1}`. -/
theorem pow_eq_sum (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    ∃ c : ℕ → K, A ^ k = ∑ j ∈ range n, c j • A ^ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨fun j => (X ^ k %ₘ A.charpoly).coeff j, ?_⟩
    rw [Matrix.pow_eq_aeval_mod_charpoly]
    apply aeval_eq_sum_range'
    have hdeg := A.charpoly_natDegree_eq_dim
    rw [Fintype.card_fin] at hdeg
    have hne : A.charpoly ≠ 1 := by
      intro h1
      rw [h1, natDegree_one] at hdeg
      omega
    have := natDegree_modByMonic_lt (X ^ k) A.charpoly_monic hne
    omega

/-- **With the input formula, every target is reached in `n` steps from rest**: the inputs
`u t = K (n − 1 − t) x` bring the state to `x`. -/
theorem reach {Kf : ℕ → Matrix (Fin m) (Fin n) K} (h : InputFormula G.A G.B Kf)
    (x : Fin n → K) : G.traj 0 (fun t => Kf (n - 1 - t) *ᵥ x) n = x := by
  rw [traj_from_rest]
  have : ∑ t ∈ range n, (G.A ^ (n - 1 - t) * G.B) *ᵥ (Kf (n - 1 - t) *ᵥ x) =
      ∑ k ∈ range n, (G.A ^ k * G.B * Kf k) *ᵥ x := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show n - 1 - (n - 1 - k) = k by omega, mulVec_mulVec]
  rw [this, ← Matrix.sum_mulVec, h, one_mulVec]

/-- **The inputs can bring the system to any state**, in `n` steps from rest. -/
theorem controllable {Kf : ℕ → Matrix (Fin m) (Fin n) K} (h : InputFormula G.A G.B Kf)
    (x : Fin n → K) : ∃ u : ℕ → Fin m → K, G.traj 0 u n = x :=
  ⟨_, G.reach h x⟩

/-- If `w A^k B = 0` for `k < n`, then `w A^k B = 0` for every `k` (Cayley–Hamilton). -/
theorem vecMul_pow_mul_eq_zero {w : Fin n → K}
    (hw : ∀ k < n, w ᵥ* (G.A ^ k * G.B) = 0) (k : ℕ) : w ᵥ* (G.A ^ k * G.B) = 0 := by
  obtain ⟨c, hc⟩ := pow_eq_sum G.A k
  rw [hc, Matrix.sum_mul, Matrix.vecMul_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [Matrix.smul_mul, Matrix.vecMul_smul, hw j (mem_range.1 hj), smul_zero]

/-- **The inputs never move the state along `w`**: if `w A^k B = 0` for `k < n`, then from rest
`w · x = 0` at every step, whatever the inputs. -/
theorem stuck {w : Fin n → K} (hw : ∀ k < n, w ᵥ* (G.A ^ k * G.B) = 0)
    (u : ℕ → Fin m → K) (N : ℕ) : w ⬝ᵥ G.traj 0 u N = 0 := by
  rw [traj_from_rest, dotProduct_sum]
  refine sum_eq_zero fun t _ => ?_
  rw [dotProduct_mulVec, G.vecMul_pow_mul_eq_zero hw, zero_dotProduct]

/-- **With the state formula, the first `n` outputs give the starting state** (no input):
`x₀ = Σ_{k<n} L k y k`. -/
theorem recover {L : ℕ → Matrix (Fin n) (Fin p) K} (h : StateFormula G.A G.C L)
    (x₀ : Fin n → K) : ∑ k ∈ range n, L k *ᵥ G.outputs x₀ 0 k = x₀ := by
  have : ∀ k, G.outputs x₀ 0 k = (G.C * G.A ^ k) *ᵥ x₀ := by
    intro k
    simp [outputs, output, traj_zero_input, mulVec_mulVec]
  simp_rw [this, mulVec_mulVec]
  rw [← Matrix.sum_mulVec, h, one_mulVec]

/-- If `C A^k v = 0` for `k < n`, then `C A^k v = 0` for every `k` (Cayley–Hamilton). -/
theorem pow_mulVec_eq_zero {v : Fin n → K}
    (hv : ∀ k < n, (G.C * G.A ^ k) *ᵥ v = 0) (k : ℕ) : (G.C * G.A ^ k) *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := pow_eq_sum G.A k
  rw [hc, Matrix.mul_sum, Matrix.sum_mulVec]
  refine sum_eq_zero fun j hj => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec, hv j (mem_range.1 hj), smul_zero]

/-- **The sensors cannot tell `x₀` from `x₀ + v`**: if `C A^k v = 0` for `k < n`, the two
starting states give exactly the same outputs at every step, whatever the inputs. -/
theorem same_outputs {v : Fin n → K} (hv : ∀ k < n, (G.C * G.A ^ k) *ᵥ v = 0)
    (x₀ : Fin n → K) (u : ℕ → Fin m → K) (k : ℕ) :
    G.outputs (x₀ + v) u k = G.outputs x₀ u k := by
  have ht : G.traj (x₀ + v) u k = G.traj x₀ u k + (G.A ^ k) *ᵥ v := by
    have := G.traj_add x₀ v u 0 k
    rw [add_zero] at this
    rw [this, traj_zero_input]
  simp only [outputs, output, ht, mulVec_add, mulVec_mulVec]
  rw [G.pow_mulVec_eq_zero hv k, add_zero]

end StateSpace

end Englib
