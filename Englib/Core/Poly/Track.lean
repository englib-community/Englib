/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Track.Defs
public import Englib.Core.Equations.Tube
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity

/-!
# Quantities followed by polynomials with an error

A quantity `x(s)` that varies with `s` in `[−1, 1]` is written as a polynomial in `s` plus an error:
`|x(s) − p(s)| ≤ e`. Sums and products of such quantities are followed in the same way; the
rounding of the coefficients and the terms of high degree go into the error. This is a Taylor model
with whole numbers: unlike an interval, it keeps how two quantities vary together, so that what
cancels in a sum cancels in its bound.

A system of linear equations `A(s) u(s) = b(s)`, with coefficients followed in this way, is solved
in the same form from an approximate inverse and an approximate solution.

## Main definitions

* `Track.Mem`: the quantity `x` is followed by the track at `s`.

## Main statements

* `Track.mem_add`, `Track.mem_mul`, `Track.mem_scale`, `Track.mem_ofRat`, `Track.mem_ofPoly`,
  `Track.mem_sum`: the operations are sound.
* `Track.below_spec`, `Track.above_spec`: a bound for every `s` in `[−1, 1]`.
* `Track.solve_spec`: **the solution of linear equations**: the matrix has an inverse at every `s`,
  and the solution is followed by the result.

## Tags

Taylor model, polynomial, interval, linear system, rigorous numerics

## Summary

- Listed as: `Core.Poly.Track`
- Contents: quantities followed by a polynomial and an error (Taylor models) in whole numbers
- Results: sums, products, bounds and **solutions of linear equations with varying coefficients**,
  for every value of the variable
-/

@[expose] public section

open Matrix

namespace Englib

namespace Track

/-- The value of a polynomial at `s`, in units of `2⁻⁶⁰`. -/
noncomputable def evalR (s : ℝ) : Coefs → ℝ
  | [] => 0
  | a :: p => a + s * evalR s p

/-- `1`, as a real number. -/
noncomputable def oneR : ℝ := ((one : ℤ) : ℝ)

lemma oneR_pos : 0 < oneR := by simp [oneR, one, places]

/-- **The quantity `x` is followed at `s`**: it differs from the polynomial by at most the error. -/
def Mem (s x : ℝ) (t : Track) : Prop := |x * oneR - evalR s t.c| ≤ t.e

variable {s x y : ℝ} {a b : Track}

lemma evalR_addC (s : ℝ) : ∀ p q : Coefs, evalR s (addC p q) = evalR s p + evalR s q
  | [], q => by simp [addC, evalR]
  | a :: p, [] => by simp [addC, evalR]
  | a :: p, b :: q => by
    simp only [addC, evalR, evalR_addC s p q]
    push_cast
    ring

lemma evalR_map_mul (s : ℝ) (k : ℤ) : ∀ p : Coefs, evalR s (p.map (k * ·)) = k * evalR s p
  | [] => by simp [evalR]
  | a :: p => by
    simp only [List.map_cons, evalR, evalR_map_mul s k p]
    push_cast
    ring

lemma evalR_mulC (s : ℝ) : ∀ p q : Coefs, evalR s (mulC p q) = evalR s p * evalR s q
  | [], q => by simp [mulC, evalR]
  | a :: p, q => by
    simp only [mulC, evalR_addC, evalR_map_mul, evalR, evalR_mulC s p q]
    push_cast
    ring

lemma size_nonneg : ∀ p : Coefs, 0 ≤ size p
  | [] => le_rfl
  | _ :: p => add_nonneg (Int.natCast_nonneg _) (size_nonneg p)

lemma abs_evalR_le (hs : |s| ≤ 1) : ∀ p : Coefs, |evalR s p| ≤ ((size p : ℤ) : ℝ)
  | [] => by simp [evalR, size]
  | a :: p => by
    have ih := abs_evalR_le hs p
    have h0 : (0 : ℝ) ≤ size p := by exact_mod_cast size_nonneg p
    calc |(a : ℝ) + s * evalR s p| ≤ |(a : ℝ)| + |s| * |evalR s p| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℝ)| + 1 * size p :=
        add_le_add le_rfl (mul_le_mul hs ih (abs_nonneg _) zero_le_one)
      _ = ((size (a :: p) : ℤ) : ℝ) := by
        rw [size, Int.cast_add, Int.natCast_natAbs, Int.cast_abs, one_mul]

/-- Rounding down changes a number by less than one unit. -/
lemma div_one_err (z : ℤ) : |(z : ℝ) / oneR - ((z / one : ℤ) : ℝ)| ≤ 1 := by
  have h1 : (0 : ℤ) < one := by simp [one, places]
  have e := Int.emod_add_mul_ediv z one
  have h2 := Int.emod_nonneg z h1.ne'
  have h3 := Int.emod_lt_of_pos z h1
  have e' : (z : ℝ) = ((z % one : ℤ) : ℝ) + oneR * ((z / one : ℤ) : ℝ) := by
    rw [oneR]; exact_mod_cast e.symm
  have h2' : (0 : ℝ) ≤ ((z % one : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((z % one : ℤ) : ℝ) < oneR := by rw [oneR]; exact_mod_cast h3
  have e2 : (z : ℝ) / oneR - ((z / one : ℤ) : ℝ) = ((z % one : ℤ) : ℝ) / oneR := by
    rw [e']
    field_simp [oneR_pos.ne']
    ring
  rw [e2, abs_of_nonneg (div_nonneg h2' oneR_pos.le), div_le_one oneR_pos]
  exact h3'.le

lemma down_err (hs : |s| ≤ 1) :
    ∀ p : Coefs, |evalR s p / oneR - evalR s (down p)| ≤ (p.length : ℝ)
  | [] => by simp [evalR, down]
  | a :: p => by
    have ih := down_err hs p
    have e : evalR s (a :: p) / oneR - evalR s (down (a :: p)) =
        ((a : ℝ) / oneR - ((a / one : ℤ) : ℝ)) + s * (evalR s p / oneR - evalR s (down p)) := by
      simp only [down, List.map_cons, evalR]
      ring
    rw [e]
    calc _ ≤ |(a : ℝ) / oneR - ((a / one : ℤ) : ℝ)| +
          |s| * |evalR s p / oneR - evalR s (down p)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 1 * (p.length : ℝ) :=
        add_le_add (div_one_err a) (mul_le_mul hs ih (abs_nonneg _) zero_le_one)
      _ = (((a :: p).length : ℕ) : ℝ) := by
        rw [List.length_cons]; push_cast; ring

/-- A bound rounded up. -/
lemma le_div_one (z : ℤ) : (z : ℝ) / oneR ≤ ((z / one : ℤ) : ℝ) + 1 := by
  linarith [(abs_le.1 (div_one_err z)).2]

lemma Mem.e_nonneg (h : Mem s x a) : (0 : ℝ) ≤ a.e := (abs_nonneg _).trans h

lemma isZero_iff : a.isZero = true ↔ a = zero := by
  cases a with
  | mk c e =>
    simp only [isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, zero, mk.injEq]

lemma mem_zero_iff : Mem s x zero ↔ x = 0 := by
  simp only [Mem, zero, evalR, sub_zero, Int.cast_zero]
  constructor
  · intro h
    have := abs_nonpos_iff.1 h
    exact (mul_eq_zero.1 this).resolve_right oneR_pos.ne'
  · rintro rfl; simp

theorem mem_add (ha : Mem s x a) (hb : Mem s y b) : Mem s (x + y) (a.add b) := by
  simp only [Mem, add, evalR_addC] at *
  have e : (x + y) * oneR - (evalR s a.c + evalR s b.c) =
      (x * oneR - evalR s a.c) + (y * oneR - evalR s b.c) := by ring
  rw [e]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem mem_times (k : ℤ) (ha : Mem s x a) : Mem s (k * x) (a.times k) := by
  simp only [Mem, times, evalR_map_mul] at *
  have e : (k : ℝ) * x * oneR - k * evalR s a.c = k * (x * oneR - evalR s a.c) := by ring
  rw [e, abs_mul, Int.cast_mul, Int.natCast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem mem_sub (ha : Mem s x a) (hb : Mem s y b) : Mem s (x - y) (a.sub b) := by
  have := mem_add ha (mem_times (-1) hb)
  simpa [sub, sub_eq_add_neg] using this

theorem mem_scale (hs : |s| ≤ 1) (k : ℤ) (ha : Mem s x a) : Mem s (k / oneR * x) (a.scale k) := by
  unfold scale
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rw [mem_zero_iff]
    rcases h with h | h
    · simp [h]
    · rw [isZero_iff.1 h, mem_zero_iff] at ha
      simp [ha]
  · simp only [Mem] at *
    have h1 := down_err hs (a.c.map (k * ·))
    rw [evalR_map_mul, List.length_map] at h1
    have e : (k : ℝ) / oneR * x * oneR - evalR s (down (a.c.map (k * ·))) =
        k * (x * oneR - evalR s a.c) / oneR +
          (k * evalR s a.c / oneR - evalR s (down (a.c.map (k * ·)))) := by ring
    rw [e]
    have h2 : |(k : ℝ) * (x * oneR - evalR s a.c) / oneR| ≤
        ((k.natAbs * a.e / one : ℤ) : ℝ) + 1 := by
      refine le_trans ?_ (le_div_one _)
      rw [abs_div, abs_mul, abs_of_pos oneR_pos, Int.cast_mul, Int.natCast_natAbs, Int.cast_abs]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) oneR_pos.le
    push_cast at h2 ⊢
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

lemma evalR_take_drop (s : ℝ) : ∀ (k : ℕ) (p : Coefs),
    evalR s p = evalR s (p.take k) + s ^ k * evalR s (p.drop k)
  | 0, p => by simp [evalR]
  | _ + 1, [] => by simp [evalR]
  | k + 1, a :: p => by
    simp only [List.take_succ_cons, List.drop_succ_cons, evalR]
    rw [evalR_take_drop s k p]
    ring

theorem mem_mul (hs : |s| ≤ 1) (ha : Mem s x a) (hb : Mem s y b) :
    Mem s (x * y) (a.mul b) := by
  unfold mul
  split_ifs with h
  · rw [mem_zero_iff]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [isZero_iff.1 h, mem_zero_iff] at ha; simp [ha]
    · rw [isZero_iff.1 h, mem_zero_iff] at hb; simp [hb]
  · have ea := ha.e_nonneg
    have eb := hb.e_nonneg
    simp only [Mem] at *
    set A := evalR s a.c
    set B := evalR s b.c
    set p := mulC a.c b.c with hp
    have h1 := down_err hs (p.take keep)
    have h2 := evalR_take_drop s keep p
    have h3 : evalR s p = A * B := evalR_mulC s a.c b.c
    have hA := abs_evalR_le hs a.c
    have hB := abs_evalR_le hs b.c
    have hD := abs_evalR_le hs (p.drop keep)
    have hs' : |s ^ keep| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
    have e : x * y * oneR - evalR s (down (p.take keep)) =
        (A * (y * oneR - B) + (x * oneR - A) * B + (x * oneR - A) * (y * oneR - B) +
          s ^ keep * evalR s (p.drop keep)) / oneR +
          (evalR s (p.take keep) / oneR - evalR s (down (p.take keep))) := by
      have : evalR s (p.take keep) = A * B - s ^ keep * evalR s (p.drop keep) := by linarith
      rw [this]
      field_simp [oneR_pos.ne']
      ring
    rw [e]
    have h4 : |(A * (y * oneR - B) + (x * oneR - A) * B + (x * oneR - A) * (y * oneR - B) +
        s ^ keep * evalR s (p.drop keep)) / oneR| ≤ (((size a.c * b.e + a.e * size b.c + a.e * b.e +
          size (p.drop keep)) / one : ℤ) : ℝ) + 1 := by
      refine le_trans ?_ (le_div_one _)
      rw [abs_div, abs_of_pos oneR_pos]
      refine div_le_div_of_nonneg_right ?_ oneR_pos.le
      push_cast
      have t1 : |A * (y * oneR - B)| ≤ size a.c * b.e := by
        rw [abs_mul]; exact mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
      have t2 : |(x * oneR - A) * B| ≤ a.e * size b.c := by
        rw [abs_mul]; exact mul_le_mul ha hB (abs_nonneg _) ea
      have t3 : |(x * oneR - A) * (y * oneR - B)| ≤ a.e * b.e := by
        rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ea
      have t4 : |s ^ keep * evalR s (p.drop keep)| ≤ size (p.drop keep) := by
        rw [abs_mul]
        exact (mul_le_mul hs' hD (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    push_cast at h4 ⊢
    exact (abs_add_le _ _).trans (add_le_add h4 h1)

lemma floor_err (q : ℚ) : |(q : ℝ) - ((q.floor : ℤ) : ℝ)| ≤ 1 := by
  have h1 : (q.floor : ℚ) ≤ q := Rat.floor_le q
  have h2 : q < (q.floor : ℚ) + 1 := by exact_mod_cast Rat.lt_floor_add_one q
  have h1' : ((q.floor : ℤ) : ℝ) ≤ q := by exact_mod_cast h1
  have h2' : (q : ℝ) < ((q.floor : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

lemma le_ceil (q : ℚ) : (q : ℝ) ≤ ((-(-q).floor : ℤ) : ℝ) := by
  have h1 : ((-q).floor : ℚ) ≤ -q := Rat.floor_le _
  have h1' : (((-q).floor : ℤ) : ℝ) ≤ -q := by exact_mod_cast h1
  push_cast
  linarith

theorem mem_ofRat (s : ℝ) (q : ℚ) : Mem s q (ofRat q) := by
  unfold ofRat
  split_ifs with h
  · rw [mem_zero_iff, h, Rat.cast_zero]
  · simp only [Mem, evalR, mul_zero, add_zero, Int.cast_one]
    have := floor_err (q * one)
    rw [Rat.cast_mul, Rat.cast_intCast] at this
    exact this

/-- The value at `δ` of a polynomial with fractions as coefficients. -/
noncomputable def evalQR (δ : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: p => a + δ * evalQR δ p

theorem mem_ofPoly (hs : |s| ≤ 1) {h : ℚ} {p : List ℚ} {err : ℚ}
    (hx : |x - evalQR (h * s) p| ≤ err) : Mem s x (ofPoly h p err) := by
  have key : ∀ (p : List ℚ) (r : ℚ),
      |r * evalQR (h * s) p * oneR - evalR s (ofPoly.go h r p)| ≤ (p.length : ℝ) := by
    intro p
    induction p with
    | nil => intro r; simp [evalQR, ofPoly.go, evalR]
    | cons a p ih =>
      intro r
      have h1 := floor_err (a * r * one)
      have h2 := ih (r * h)
      have e : (r : ℝ) * evalQR (h * s) (a :: p) * oneR - evalR s (ofPoly.go h r (a :: p)) =
          (((a * r * one : ℚ) : ℝ) - (((a * r * one).floor : ℤ) : ℝ)) +
            s * (((r * h : ℚ) : ℝ) * evalQR (h * s) p * oneR -
              evalR s (ofPoly.go h (r * h) p)) := by
        simp only [evalQR, ofPoly.go, evalR, oneR]
        push_cast
        ring
      rw [e]
      calc _ ≤ |((a * r * one : ℚ) : ℝ) - (((a * r * one).floor : ℤ) : ℝ)| +
            |s| * |((r * h : ℚ) : ℝ) * evalQR (h * s) p * oneR -
              evalR s (ofPoly.go h (r * h) p)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 + 1 * (p.length : ℝ) :=
          add_le_add h1 (mul_le_mul hs h2 (abs_nonneg _) zero_le_one)
        _ = (((a :: p).length : ℕ) : ℝ) := by rw [List.length_cons]; push_cast; ring
  have h1 := key p 1
  rw [Rat.cast_one, one_mul] at h1
  have h2 := le_ceil (err * one)
  rw [Rat.cast_mul, Rat.cast_intCast] at h2
  simp only [Mem, ofPoly]
  have e : x * oneR - evalR s (ofPoly.go h 1 p) =
      (evalQR (h * s) p * oneR - evalR s (ofPoly.go h 1 p)) + (x - evalQR (h * s) p) * oneR := by
    ring
  rw [e, Int.cast_add, Int.cast_natCast]
  refine (abs_add_le _ _).trans (add_le_add h1 (le_trans ?_ h2))
  rw [abs_mul, abs_of_pos oneR_pos]
  exact mul_le_mul_of_nonneg_right hx oneR_pos.le

theorem mem_sum {n : ℕ} {f : Fin n → Track} {x : Fin n → ℝ} (h : ∀ i, Mem s (x i) (f i)) :
    Mem s (∑ i, x i) (sum f) := by
  have key : ∀ l : List (Fin n), Mem s (l.map x).sum
      (l.foldr (fun j acc => (f j).add acc) zero) := by
    intro l
    induction l with
    | nil => simp [mem_zero_iff]
    | cons j l ih => simpa using mem_add (h j) ih
  rw [Fin.sum_univ_def]
  exact key _

theorem abs_le_bound (hs : |s| ≤ 1) (h : Mem s x a) : |x| * oneR ≤ ((a.bound : ℤ) : ℝ) := by
  have h1 := abs_evalR_le hs a.c
  simp only [Mem] at h
  have e : |x| * oneR = |x * oneR| := by rw [abs_mul, abs_of_pos oneR_pos]
  rw [e, bound, Int.cast_add]
  calc |x * oneR| = |evalR s a.c + (x * oneR - evalR s a.c)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h)

lemma evalR_split (s : ℝ) (p : Coefs) :
    evalR s p = (p.getD 0 0 : ℤ) + s * (p.getD 1 0 : ℤ) + s ^ 2 * (p.getD 2 0 : ℤ) +
      s ^ 3 * (p.getD 3 0 : ℤ) + s ^ 4 * evalR s (p.drop 4) := by
  match p with
  | [] => simp [evalR]
  | [a] => simp [evalR]
  | [a, b] => simp [evalR]
  | [a, b, c] => simp [evalR]; ring
  | a :: b :: c :: d :: r => simp [evalR]; ring

/-- **A bound for every `s`** in `[−1, 1]`. -/
theorem below_spec (hs : |s| ≤ 1) {L : ℚ} (hc : a.below L = true) (h : Mem s x a) : x ≤ L := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := hc
  have hf : (((3 * L * one).floor : ℤ) : ℝ) ≤ 3 * L * oneR := by
    have : ((3 * L * one).floor : ℚ) ≤ 3 * L * one := Rat.floor_le _
    rw [oneR]
    exact_mod_cast this
  have n0 := Int.cast_le (R := ℝ).2 c0
  have n1 := Int.cast_le (R := ℝ).2 c1
  have n2 := Int.cast_le (R := ℝ).2 c2
  have n3 := Int.cast_le (R := ℝ).2 c3
  push_cast at n0 n1 n2 n3
  have tail : s ^ 4 * evalR s (a.c.drop 4) ≤ size (a.c.drop 4) := by
    have h1 := abs_evalR_le hs (a.c.drop 4)
    have h2 : |s ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  obtain ⟨hl, hu⟩ := abs_le.1 hs
  have a1 : 0 ≤ 1 - s := by linarith
  have a2 : 0 ≤ 1 + s := by linarith
  have hx := (abs_le.1 h).2
  rw [evalR_split] at hx
  set u := ((a.c.getD 0 0 : ℤ) : ℝ)
  set v := ((a.c.getD 1 0 : ℤ) : ℝ)
  set w := ((a.c.getD 2 0 : ℤ) : ℝ)
  set z := ((a.c.getD 3 0 : ℤ) : ℝ)
  have m0 := mul_le_mul_of_nonneg_left n0 (by positivity : 0 ≤ (1 - s) ^ 3 / 8)
  have m1 := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ 3 * (1 - s) ^ 2 * (1 + s) / 8)
  have m2 := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ 3 * (1 - s) * (1 + s) ^ 2 / 8)
  have m3 := mul_le_mul_of_nonneg_left n3 (by positivity : 0 ≤ (1 + s) ^ 3 / 8)
  have e : 3 * (u + s * v + s ^ 2 * w + s ^ 3 * z) =
      (1 - s) ^ 3 / 8 * (3 * (u - v + w - z)) +
      3 * (1 - s) ^ 2 * (1 + s) / 8 * (3 * u - v - w + 3 * z) +
      3 * (1 - s) * (1 + s) ^ 2 / 8 * (3 * u + v - w - 3 * z) +
      (1 + s) ^ 3 / 8 * (3 * (u + v + w + z)) := by ring
  have key : 3 * (x * oneR) ≤ 3 * L * oneR := by nlinarith
  have := oneR_pos
  nlinarith

theorem above_spec (hs : |s| ≤ 1) {L : ℚ} (hc : a.above L = true) (h : Mem s x a) :
    (L : ℝ) ≤ x := by
  have := below_spec hs hc (mem_times (-1) h)
  push_cast at this
  linarith

/-! ### Linear equations -/

variable {m : ℕ}

lemma le_maxOver (f : Fin m → ℚ) (i : Fin m) : f i ≤ maxOver f := by
  have h : ∀ l : List (Fin m), i ∈ l → f i ≤ l.foldr (fun i a => max (f i) a) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro hi
      rcases List.mem_cons.1 hi with rfl | h'
      · exact le_max_left _ _
      · exact (ih h').trans (le_max_right _ _)
  exact h _ (List.mem_finRange i)

lemma cast_sumZ (f : Fin m → ℤ) : ((sumZ f : ℤ) : ℝ) = ∑ i, ((f i : ℤ) : ℝ) := by
  rw [sumZ, ← Fin.sum_univ_def]
  push_cast
  rfl

/-- **The solution of linear equations with varying coefficients.** When `Guess.solve` gives an
answer, the matrix has an inverse at `s`, and every solution of `A u = b` is followed by it. -/
theorem solve_spec (hs : |s| ≤ 1) {g : Guess m} {A : Fin m → Fin m → Track} {b : Fin m → Track}
    {t : Vector Track m} (h : g.solve A b = some t) {Ar : Matrix (Fin m) (Fin m) ℝ}
    {br : Fin m → ℝ} (hA : ∀ i j, Mem s (Ar i j) (A i j)) (hb : ∀ i, Mem s (br i) (b i)) :
    Ar.det ≠ 0 ∧ ∀ u, Ar *ᵥ u = br → ∀ i : Fin m, Mem s (u i) t[i] := by
  unfold Guess.solve at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at hc
  obtain ⟨hw, hq⟩ := hc
  have h1 := oneR_pos
  have hwR : ∀ i : Fin m, (0 : ℝ) < (g.w[i] : ℝ) := fun i => by exact_mod_cast hw i
  let Yr : Matrix (Fin m) (Fin m) ℝ := fun i k => (g.Y[i][k] : ℝ) / oneR
  -- Corrections shrink errors.
  have hfac : ∀ i, ∑ j, |(1 - Yr * Ar) i j| * (g.w[j] : ℝ) ≤
      ((g.factor A : ℚ) : ℝ) * (g.w[i] : ℝ) := by
    intro i
    have h2 := le_maxOver (fun i : Fin m => ((sumZ fun j : Fin m =>
      (Track.sub (if i = j then ⟨[one], 0⟩ else zero)
        (sum fun k : Fin m => (A k j).scale g.Y[i][k])).bound * g.w[j] : ℤ) : ℚ) /
          ((one * g.w[i] : ℤ) : ℚ)) i
    have hp : (0 : ℚ) < ((one * g.w[i] : ℤ) : ℚ) := by
      exact_mod_cast mul_pos (by simp [one, places]) (hw i)
    rw [← Guess.factor, div_le_iff₀ hp] at h2
    have h3 := Rat.cast_le (K := ℝ).2 h2
    rw [Rat.cast_intCast, cast_sumZ] at h3
    push_cast at h3
    have h4 : ∑ j, |(1 - Yr * Ar) i j| * (g.w[j] : ℝ) * oneR ≤
        ∑ j : Fin m, (((Track.sub (if i = j then ⟨[one], 0⟩ else zero)
          (sum fun k : Fin m => (A k j).scale g.Y[i][k])).bound : ℤ) : ℝ) * (g.w[j] : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have e1 : Mem s ((1 : Matrix (Fin m) (Fin m) ℝ) i j)
          (if i = j then ⟨[one], 0⟩ else zero) := by
        rw [Matrix.one_apply]
        split_ifs
        · simp [Mem, evalR, oneR]
        · rw [mem_zero_iff]
      have e2 : Mem s ((Yr * Ar) i j) (sum fun k : Fin m => (A k j).scale g.Y[i][k]) := by
        rw [Matrix.mul_apply]
        exact mem_sum fun k => mem_scale hs _ (hA k j)
      have := abs_le_bound hs (mem_sub e1 e2)
      rw [Matrix.sub_apply]
      calc _ = |(1 : Matrix (Fin m) (Fin m) ℝ) i j - (Yr * Ar) i j| * oneR * (g.w[j] : ℝ) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (hwR j).le
    rw [← Finset.sum_mul] at h4
    have h5 := h4.trans h3
    have e3 : ((one : ℤ) : ℝ) = oneR := rfl
    rw [e3] at h5
    have : (∑ j, |(1 - Yr * Ar) i j| * (g.w[j] : ℝ)) * oneR ≤
        ((g.factor A : ℚ) : ℝ) * (g.w[i] : ℝ) * oneR := by linarith
    exact le_of_mul_le_mul_right this h1
  have hq' : ((g.factor A : ℚ) : ℝ) < 1 := by exact_mod_cast hq
  refine ⟨(Tube.isUnit_of_size hwR hq' hfac).1.ne_zero, fun u hu i => ?_⟩
  -- The size of the correction of the approximate solution.
  let e : Fin m → ℝ := fun j => u j * oneR - evalR s g.u[j]
  have hst : ∀ i, |(Yr *ᵥ (Ar *ᵥ e)) i| ≤ ((g.start A b : ℚ) : ℝ) * (g.w[i] : ℝ) := by
    intro i
    have h2 := le_maxOver (fun i : Fin m => (((sum fun k : Fin m =>
      ((b k).sub (sum fun j : Fin m => (A k j).mul ⟨g.u[j], 0⟩)).scale g.Y[i][k]).bound : ℤ) : ℚ) /
        (g.w[i] : ℚ)) i
    have e0 : g.start A b = maxOver fun i : Fin m => (((sum fun k : Fin m =>
        ((b k).sub (sum fun j : Fin m => (A k j).mul ⟨g.u[j], 0⟩)).scale g.Y[i][k]).bound : ℤ) :
          ℚ) / (g.w[i] : ℚ) := by
      simp [Guess.start]
    have hp : (0 : ℚ) < (g.w[i] : ℚ) := by exact_mod_cast hw i
    rw [← e0, div_le_iff₀ hp] at h2
    have h3 := Rat.cast_le (K := ℝ).2 h2
    push_cast at h3
    refine le_trans ?_ h3
    have hz : ∀ j : Fin m, Mem s (evalR s g.u[j] / oneR) ⟨g.u[j], 0⟩ := fun j => by
      simp [Mem, div_mul_cancel₀ _ h1.ne']
    have hr : ∀ k, Mem s (br k - ∑ j, Ar k j * (evalR s g.u[j] / oneR))
        ((b k).sub (sum fun j : Fin m => (A k j).mul ⟨g.u[j], 0⟩)) := fun k =>
      mem_sub (hb k) (mem_sum fun j => mem_mul hs (hA k j) (hz j))
    have := abs_le_bound hs (mem_sum fun k => mem_scale hs g.Y[i][k] (hr k))
    refine le_trans (le_of_eq ?_) this
    rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : br k = ∑ j, Ar k j * u j := by rw [← hu]; rfl
    rw [hk, ← Finset.sum_sub_distrib]
    simp only [Yr, e, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [h1.ne']
  have h2 := Tube.size_le hwR hq' hfac hst i
  have ht : t[i] = ⟨g.u[i], -(-(g.start A b / (1 - g.factor A) * g.w[i])).floor⟩ := by
    rw [← Option.some_inj.1 h]; simp
  rw [ht, Mem]
  have h3 := le_ceil (g.start A b / (1 - g.factor A) * g.w[i])
  push_cast at h3 ⊢
  exact h2.trans h3

end Track

end Englib
