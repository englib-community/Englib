/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Lanes.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Many integers in one

`Σ_r a_r 2^(K r)` holds the integers `a_r`, each in a *lane* of `K` bits. A sum of two such numbers,
or the product by an integer, is the sum or the product in each lane, whatever the signs: that needs
no condition (`pk_add`, `pk_smul`). To read the lanes again, each `|a_r|` must be below `2^(K − 1)`:
the program that uses this keeps a bound of the lanes. The arithmetic of large integers handles
machine words, so a lane costs a few processor cycles in place of an operation on a separate
integer.

## Main definitions

* `Lanes.pk`: the number that holds given lanes.
* `Lanes.split`: `⌊x / 2^w⌋` of every lane, as positive parts and negative parts, by shifts and
  masks.
* `Lanes.capOf`: a bound of every lane. `Lanes.lanes`: the lanes read back.

## Main statements

* `Lanes.split_spec`: **what `split` gives, lane by lane**.
* `Lanes.capOf_spec`, `Lanes.lanes_spec`, `Lanes.pk_eq_zero`.

## Tags

large integers, Kronecker substitution, packed arithmetic

## Summary

- Contents: many small integers side by side in one large integer, added, scaled and split together
- Results: **each operation does what it says in every lane**, for lanes within their bounds
-/

@[expose] public section

namespace Englib

namespace Lanes

/-- **The integer that holds the lanes** `a 0, …, a (R − 1)`: `Σ_{r < R} a r · 2^(K r)`. -/
def pk (K : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | R + 1, a => a 0 + 2 ^ K * pk K R fun r => a (r + 1)

/-- The same for natural numbers. -/
def pkN (K : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | R + 1, a => a 0 + 2 ^ K * pkN K R fun r => a (r + 1)

variable {K : ℕ}

lemma pk_congr : ∀ {R : ℕ} {a b : ℕ → ℤ}, (∀ r < R, a r = b r) → pk K R a = pk K R b
  | 0, _, _, _ => rfl
  | R + 1, a, b, h => by
    rw [pk, pk, h 0 (by omega), pk_congr fun r hr => h (r + 1) (by omega)]

lemma pk_add : ∀ (R : ℕ) (a b : ℕ → ℤ), pk K R (fun r => a r + b r) = pk K R a + pk K R b
  | 0, _, _ => by simp [pk]
  | R + 1, a, b => by
    rw [pk, pk, pk, pk_add R (fun r => a (r + 1)) fun r => b (r + 1)]; ring

lemma pk_smul (c : ℤ) : ∀ (R : ℕ) (a : ℕ → ℤ), pk K R (fun r => c * a r) = c * pk K R a
  | 0, _ => by simp [pk]
  | R + 1, a => by rw [pk, pk, pk_smul c R fun r => a (r + 1)]; ring

lemma pk_zero (R : ℕ) : pk K R (fun _ => 0) = 0 := by
  have := pk_smul (K := K) 0 R fun _ => 0
  simpa using this

lemma pk_cast : ∀ (R : ℕ) (a : ℕ → ℕ), (pkN K R a : ℤ) = pk K R fun r => (a r : ℤ)
  | 0, _ => rfl
  | R + 1, a => by rw [pkN, pk, ← pk_cast R fun r => a (r + 1)]; push_cast; ring

lemma pkN_congr : ∀ {R : ℕ} {a b : ℕ → ℕ}, (∀ r < R, a r = b r) → pkN K R a = pkN K R b
  | 0, _, _, _ => rfl
  | R + 1, a, b, h => by
    rw [pkN, pkN, h 0 (by omega), pkN_congr fun r hr => h (r + 1) (by omega)]

lemma pkN_add : ∀ (R : ℕ) (a b : ℕ → ℕ), pkN K R (fun r => a r + b r) = pkN K R a + pkN K R b
  | 0, _, _ => by simp [pkN]
  | R + 1, a, b => by
    rw [pkN, pkN, pkN, pkN_add R (fun r => a (r + 1)) fun r => b (r + 1)]; ring

lemma pkN_mul (c : ℕ) : ∀ (R : ℕ) (a : ℕ → ℕ), pkN K R (fun r => a r * c) = pkN K R a * c
  | 0, _ => by simp [pkN]
  | R + 1, a => by rw [pkN, pkN, pkN_mul c R fun r => a (r + 1)]; ring

lemma ones_eq : ∀ R : ℕ, ones K R = pkN K R fun _ => 1
  | 0 => rfl
  | R + 1 => by rw [ones, pkN, ones_eq R]

/-- The same number in each lane. -/
lemma ones_mul (R c : ℕ) : ones K R * c = pkN K R fun _ => c := by
  rw [ones_eq, ← pkN_mul]; simp

lemma pkN_sub {R : ℕ} {a b : ℕ → ℕ} (h : ∀ r < R, b r ≤ a r) :
    pkN K R a - pkN K R b = pkN K R fun r => a r - b r := by
  have : pkN K R a = pkN K R (fun r => a r - b r) + pkN K R b := by
    rw [← pkN_add]; exact pkN_congr fun r hr => (Nat.sub_add_cancel (h r hr)).symm
  omega

/-- If the sum is 0, so is every lane. -/
lemma pkN_eq_zero : ∀ {R : ℕ} {a : ℕ → ℕ}, pkN K R a = 0 → ∀ r < R, a r = 0
  | 0, _, _, r, hr => absurd hr (by omega)
  | R + 1, a, h, r, hr => by
    rw [pkN, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h
    have h2 : pkN K R (fun r => a (r + 1)) = 0 :=
      h.2.resolve_left (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos K))
    cases r with
    | zero => exact h.1
    | succ r => exact pkN_eq_zero h2 r (by omega)

/-! ### Shifts and masks, lane by lane -/

/-- A bit of a number cut in two. -/
lemma testBit_cut {a : ℕ} (ha : a < 2 ^ K) (b j : ℕ) :
    (a + 2 ^ K * b).testBit j = if j < K then a.testBit j else b.testBit (j - K) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add b ha j

/-- **A shift by `s < K` followed by a mask that keeps what stays in its lane.** -/
lemma shift_land {s m : ℕ} (hs : s ≤ K) (hm : m < 2 ^ (K - s)) : ∀ {R : ℕ} {a : ℕ → ℕ},
    (∀ r < R, a r < 2 ^ K) →
      (pkN K R a >>> s) &&& (pkN K R fun _ => m) = pkN K R fun r => (a r >>> s) &&& m
  | 0, _, _ => by simp [pkN]
  | R + 1, a, h => by
    have ih := shift_land hs hm (R := R) (a := fun r => a (r + 1)) fun r hr => h (r + 1) (by omega)
    have h0 := h 0 (by omega)
    have hmK : m < 2 ^ K := hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hl : (a 0 >>> s) &&& m < 2 ^ K := Nat.and_lt_two_pow _ hmK
    rw [pkN, pkN, pkN, ← ih]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_cut h0, testBit_cut hmK, testBit_cut hl,
      Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hj : j < K
    · simp only [hj, ite_true]
      by_cases hj' : s + j < K
      · simp only [hj', ite_true]
      · have : m.testBit j = false := Nat.testBit_lt_two_pow
          (hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [this]
    · simp only [hj, ite_false, show ¬ s + j < K by omega, show s + j - K = s + (j - K) by omega]

/-- A mask in each lane. -/
lemma pkN_land : ∀ {R : ℕ} {a b : ℕ → ℕ}, (∀ r < R, a r < 2 ^ K) → (∀ r < R, b r < 2 ^ K) →
    pkN K R a &&& pkN K R b = pkN K R fun r => a r &&& b r
  | 0, _, _, _, _ => by simp [pkN]
  | R + 1, a, b, ha, hb => by
    have ih := pkN_land (R := R) (a := fun r => a (r + 1)) (b := fun r => b (r + 1))
      (fun r hr => ha (r + 1) (by omega)) fun r hr => hb (r + 1) (by omega)
    have h0 := ha 0 (by omega)
    have h1 := hb 0 (by omega)
    rw [pkN, pkN, pkN, ← ih]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, testBit_cut h0, testBit_cut h1, testBit_cut (Nat.and_lt_two_pow _ h1),
      Nat.testBit_and, Nat.testBit_and]
    split_ifs <;> rfl

/-! ### Positive and negative parts -/

/-- The lanes with `2^(K − 1)` added are natural numbers. -/
lemma shifted {R : ℕ} {a : ℕ → ℤ} (h : ∀ r < R, |a r| < 2 ^ (K - 1)) (w : ℕ) (ts : List ℕ) :
    (pk K R a + (masks K w ts R).half).toNat = pkN K R fun r => (a r + 2 ^ (K - 1)).toNat := by
  have : pk K R a + (masks K w ts R).half =
      (pkN K R (fun r => (a r + 2 ^ (K - 1)).toNat) : ℤ) := by
    simp only [masks]
    rw [ones_mul, pk_cast, pk_cast, ← pk_add]
    refine pk_congr fun r hr => ?_
    have := abs_lt.1 (h r hr)
    push_cast
    rw [Int.toNat_of_nonneg (by linarith)]
  rw [this, Int.toNat_natCast]

/-- What `split` does in one lane. -/
lemma split_lane {h v : ℕ} (hv : v < 2 ^ (h + 1)) :
    v &&& (((v >>> h) &&& 1) * 2 ^ h - ((v >>> h) &&& 1)) = v - 2 ^ h := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases hc : 2 ^ h ≤ v
  · have : v / 2 ^ h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
    simp only [Nat.one_mod, one_mul]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.div_eq_of_lt (by omega)]; simp; omega

/-- **What `split` gives**: with every lane below `2^(K − 1)` in size, the positive and the negative
part of `⌊a_r / 2^w⌋`, lane by lane. -/
theorem split_spec {R w : ℕ} {ts : List ℕ} (hw : w + 1 ≤ K) {a : ℕ → ℤ}
    (h : ∀ r < R, |a r| < 2 ^ (K - 1)) :
    split (masks K w ts R) (pk K R a) =
      (pkN K R fun r => (a r / 2 ^ w).toNat, pkN K R fun r => (-(a r / 2 ^ w)).toNat) := by
  set k := K - 1 - w with hk
  -- the lanes after the shift
  let v : ℕ → ℕ := fun r => (a r + 2 ^ (K - 1)).toNat >>> w
  have hK : K - 1 = k + w := by omega
  have hv : ∀ r < R, ((v r : ℕ) : ℤ) = a r / 2 ^ w + 2 ^ k ∧ v r < 2 ^ (k + 1) := by
    intro r hr
    have h1 := abs_lt.1 (h r hr)
    have h2 : ((v r : ℕ) : ℤ) = a r / 2 ^ w + 2 ^ k := by
      simp only [v, Nat.shiftRight_eq_div_pow]
      push_cast
      rw [Int.toNat_of_nonneg (by linarith), hK, pow_add,
        Int.add_mul_ediv_right _ _ (by positivity)]
    refine ⟨h2, ?_⟩
    have h3 : a r / 2 ^ w < 2 ^ k := by
      refine Int.ediv_lt_of_lt_mul (by positivity) ?_
      rw [← pow_add, ← hK]; exact h1.2
    have : ((v r : ℕ) : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [h2]; push_cast; rw [pow_succ]; linarith
    exact_mod_cast this
  have hlt : ∀ r < R, v r < 2 ^ K := fun r hr =>
    (hv r hr).2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have e1 : ((pk K R a + (masks K w ts R).half).toNat >>> w) &&& (masks K w ts R).low =
      pkN K R v := by
    rw [shifted h]
    simp only [masks]
    rw [ones_mul, shift_land (by omega) (by have := Nat.two_pow_pos (K - w); omega)]
    · refine pkN_congr fun r hr => ?_
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt ((hv r hr).2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro r hr
      have h1 := abs_lt.1 (h r hr)
      have : (((a r + 2 ^ (K - 1)).toNat : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by linarith)]
        push_cast
        rw [show K = K - 1 + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        linarith
      exact_mod_cast this
  have e2 : (pkN K R v >>> k) &&& (masks K w ts R).one = pkN K R fun r => (v r >>> k) &&& 1 := by
    simp only [masks]
    rw [ones_eq, shift_land (by omega) ?_ hlt]
    exact Nat.one_lt_two_pow (by omega)
  have e3 : pkN K R v &&& (pkN K R (fun r => (v r >>> k) &&& 1) * 2 ^ k -
      pkN K R fun r => (v r >>> k) &&& 1) = pkN K R fun r => v r - 2 ^ k := by
    have h1 : ∀ r < R, (v r >>> k) &&& 1 ≤ ((v r >>> k) &&& 1) * 2 ^ k := fun r _ =>
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    rw [← pkN_mul, pkN_sub h1, pkN_land hlt]
    · exact pkN_congr fun r hr => split_lane (hv r hr).2
    · intro r _
      have h2 : (v r >>> k) &&& 1 ≤ 1 := Nat.and_le_right
      have h3 : ((v r >>> k) &&& 1) * 2 ^ k ≤ 2 ^ k := by
        simpa using Nat.mul_le_mul_right (2 ^ k) h2
      have h4 : 2 ^ k < 2 ^ K := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  unfold split
  dsimp only
  rw [show (masks K w ts R).w = w from rfl, show (masks K w ts R).K - 1 - w = k from rfl, e1, e2,
    e3]
  refine Prod.ext ?_ ?_
  · refine pkN_congr fun r hr => ?_
    have := (hv r hr).1
    have h2 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
    omega
  · simp only [masks]
    rw [← hk, ones_mul, ← pkN_add, pkN_sub (fun r _ => by omega)]
    refine pkN_congr fun r hr => ?_
    have := (hv r hr).1
    have h2 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
    omega

/-- **What `capOf` gives is a bound of every lane.** -/
theorem capOf_spec {R b : ℕ} {ts : List ℕ} (ht : ∀ t ∈ ts, t ≤ K) {p : ℕ → ℕ}
    (hp : ∀ r < R, p r < 2 ^ K) (hb : ∀ r < R, p r ≤ b) :
    ∀ r < R, p r ≤ capOf (pkN K R p) b (ts.map fun t => (t, ones K R * (2 ^ (K - t) - 1))) := by
  induction ts with
  | nil => exact hb
  | cons t ts ih =>
    intro r hr
    have ht' := ht t (by simp)
    rw [List.map_cons, capOf]
    dsimp only
    split_ifs with h
    · refine le_min (hb r hr) ?_
      rw [beq_iff_eq, ones_mul, shift_land ht' (by have := Nat.two_pow_pos (K - t); omega) hp] at h
      have h1 := pkN_eq_zero h r hr
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt] at h1
      · exact ((Nat.div_eq_zero_iff.1 h1).resolve_left
          (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos t))).le
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← pow_add, Nat.sub_add_cancel ht']
        exact hp r hr
    · exact ih (fun t h => ht t (by simp [h])) r hr

/-- The bits of either number, lane by lane. -/
lemma pkN_lor : ∀ {R : ℕ} {a b : ℕ → ℕ}, (∀ r < R, a r < 2 ^ K) → (∀ r < R, b r < 2 ^ K) →
    pkN K R a ||| pkN K R b = pkN K R fun r => a r ||| b r
  | 0, _, _, _, _ => by simp [pkN]
  | R + 1, a, b, ha, hb => by
    have ih := pkN_lor (R := R) (a := fun r => a (r + 1)) (b := fun r => b (r + 1))
      (fun r hr => ha (r + 1) (by omega)) fun r hr => hb (r + 1) (by omega)
    have h0 := ha 0 (by omega)
    have h1 := hb 0 (by omega)
    rw [pkN, pkN, pkN, ← ih]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_or, testBit_cut h0, testBit_cut h1, testBit_cut (Nat.or_lt_two_pow h0 h1),
      Nat.testBit_or, Nat.testBit_or]
    split_ifs <;> rfl

lemma lanesN_spec : ∀ {R : ℕ} {a : ℕ → ℕ}, (∀ r < R, a r < 2 ^ K) →
    lanesN K R (pkN K R a) = (List.range R).map a
  | 0, _, _ => rfl
  | R + 1, a, h => by
    have h0 := h 0 (by omega)
    rw [lanesN, List.range_succ_eq_map, List.map_cons, List.map_map, pkN,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0, Nat.add_mul_div_left _ _ (Nat.two_pow_pos K), Nat.div_eq_of_lt h0,
      Nat.zero_add, lanesN_spec fun r hr => h (r + 1) (by omega)]
    rfl

/-- **The lanes read back.** -/
theorem lanes_spec {R w : ℕ} {ts : List ℕ} (hK : 0 < K) {a : ℕ → ℤ}
    (h : ∀ r < R, |a r| < 2 ^ (K - 1)) :
    lanes (masks K w ts R) R (pk K R a) = (List.range R).map a := by
  unfold lanes
  rw [shifted h, show (masks K w ts R).K = K from rfl, lanesN_spec, List.map_map]
  · refine List.map_congr_left fun r hr => ?_
    have := abs_lt.1 (h r (List.mem_range.1 hr))
    simp only [Function.comp_apply]
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  · intro r hr
    have h1 := abs_lt.1 (h r hr)
    have : (((a r + 2 ^ (K - 1)).toNat : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      rw [show K = K - 1 + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      linarith
    exact_mod_cast this

/-- If the number is 0, so is every lane, when each is below half of `2^K`. -/
lemma pk_eq_zero (hK : 0 < K) {R : ℕ} {a : ℕ → ℤ} (h : ∀ r < R, |a r| < 2 ^ (K - 1))
    (h0 : pk K R a = 0) : ∀ r < R, a r = 0 := by
  have h1 := lanes_spec (w := 0) (ts := []) hK h
  have h2 := lanes_spec (K := K) (w := 0) (ts := []) (R := R) (a := fun _ => 0) hK
    fun r _ => by simp
  rw [h0, ← pk_zero (K := K) R, h2] at h1
  intro r hr
  exact (List.map_inj_left.1 h1 r (List.mem_range.2 hr)).symm

/-- The lanes of a list. -/
lemma join_eq : ∀ l : List ℤ, join K l = pk K l.length fun r => l.getD r 0
  | [] => rfl
  | a :: l => by rw [join, List.length_cons, pk, join_eq l]; simp

end Lanes

end Englib
