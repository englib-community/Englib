/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Faster fractions

Lean's fractions are simplified after every operation, with a greatest common divisor. The compiled
`Nat.gcd` builds large-number objects even for small numbers, and this was most of the running time
of checkers that work with fractions.

This module gives other programs for the same functions: `+`, `-`, `*` and `/` on `Rat`, and
`Nat.gcd`. Each comes with a **proof that it is the same function**, marked `@[csimp]`: the
compiler then uses it in every module that imports this one, directly or not. Nothing changes in
statements and proofs, and nothing new has to be trusted.

## Main definitions

* `FastRat.gcd`: Euclid's algorithm on small numbers, `Nat.gcd` on large ones.
* `FastRat.add`, `FastRat.sub`, `FastRat.mul`, `FastRat.div`: whole numbers are not simplified.

## Main statements

* `FastRat.gcd_eq`, `FastRat.add_eq`, `FastRat.sub_eq`, `FastRat.mul_eq`, `FastRat.div_eq`:
  **the same functions as Lean's**.

## Summary

- Contents: faster programs for the arithmetic of fractions
- Results: **the same functions as Lean's own**
-/

@[expose] public section

namespace Englib

namespace FastRat

/-- Euclid's algorithm. -/
def euclid (m n : Nat) : Nat :=
  if _ : m = 0 then n else euclid (n % m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)

theorem euclid_eq (m n : Nat) : euclid m n = Nat.gcd m n := by
  induction m, n using euclid.induct with
  | case1 n => rw [euclid]; simp
  | case2 m n h ih => rw [euclid, dite_eq_right h, ih, ← Nat.gcd_rec]

/-- Numbers below this one fit in a machine word, where Lean computes without allocating. -/
def small : Nat := 0x4000000000000000

/-- The greatest common divisor: Euclid's algorithm on small numbers. -/
def gcd (m n : Nat) : Nat :=
  if n = 1 then 1 else if m < small && n < small then euclid m n else Nat.gcd m n

/-- **`FastRat.gcd` is `Nat.gcd`.** -/
@[csimp] theorem gcd_eq : @Nat.gcd = @gcd := by
  funext m n
  unfold gcd
  split
  · next h => rw [h, Nat.gcd_one_right]
  · split
    · rw [euclid_eq]
    · rfl

theorem whole {a : Rat} (h : a.den = 1) : a = (a.num : Rat) := Rat.ext rfl h

/-- The product: no simplification for whole numbers. -/
def mul (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then Rat.ofInt (a.num * b.num) else
  let g1 := Nat.gcd a.num.natAbs b.den
  let g2 := Nat.gcd b.num.natAbs a.den
  { num := a.num.divExact g1 (Rat.normalize.dvd_num rfl) *
      b.num.divExact g2 (Rat.normalize.dvd_num rfl)
    den := a.den.divExact g2 (Rat.normalize.dvd_den rfl) *
      b.den.divExact g1 (Rat.normalize.dvd_den rfl)
    den_nz := by have := (Rat.mul a b).den_nz; unfold Rat.mul at this; exact this
    reduced := by have := (Rat.mul a b).reduced; unfold Rat.mul at this; exact this }

/-- **`FastRat.mul` is the product of `Rat`.** -/
@[csimp] theorem mul_eq : @Rat.mul = @mul := by
  funext a b
  unfold mul
  split
  · next h =>
    exact (congr (congrArg _ (whole h.1)) (whole h.2)).trans
      (Rat.intCast_mul a.num b.num).symm
  · unfold Rat.mul; rfl

/-- The sum: no simplification for whole numbers. -/
def add (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then Rat.ofInt (a.num + b.num) else
  let g := a.den.gcd b.den
  if hg : g = 1 then
    have den_nz := Nat.ne_of_gt <| Nat.mul_pos a.den_pos b.den_pos
    have reduced := Rat.add.aux a b hg.symm (Nat.div_one _).symm (Nat.div_one _).symm
      |>.symm.trans (Nat.gcd_one_right _)
    { num := a.num * b.den + b.num * a.den, den := a.den * b.den, den_nz, reduced }
  else
    let den := (a.den / g) * b.den
    let num := a.num * ↑(b.den / g) + b.num * ↑(a.den / g)
    let g1  := num.natAbs.gcd g
    have den_nz := Nat.ne_of_gt <| Nat.mul_pos (Nat.div_gcd_pos_of_pos_left _ a.den_pos) b.den_pos
    have e : g1 = num.natAbs.gcd den := Rat.add.aux a b rfl rfl rfl
    Rat.maybeNormalize num den g1 (Rat.normalize.dvd_num e) (Rat.normalize.dvd_den e)
      (Rat.normalize.den_nz den_nz e) (Rat.normalize.reduced den_nz e)

/-- **`FastRat.add` is the sum of `Rat`.** -/
@[csimp] theorem add_eq : @Rat.add = @add := by
  funext a b
  unfold add
  split
  · next h =>
    exact (congr (congrArg _ (whole h.1)) (whole h.2)).trans
      (Rat.intCast_add a.num b.num).symm
  · unfold Rat.add; rfl

/-- The difference: no simplification for whole numbers. -/
def sub (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then Rat.ofInt (a.num - b.num) else
  let g := a.den.gcd b.den
  if hg : g = 1 then
    have den_nz := Nat.ne_of_gt <| Nat.mul_pos a.den_pos b.den_pos
    have reduced := Rat.sub.aux a b hg.symm (Nat.div_one _).symm (Nat.div_one _).symm
      |>.symm.trans (Nat.gcd_one_right _)
    { num := a.num * b.den - b.num * a.den, den := a.den * b.den, den_nz, reduced }
  else
    let den := (a.den / g) * b.den
    let num := a.num * ↑(b.den / g) - b.num * ↑(a.den / g)
    let g1  := num.natAbs.gcd g
    have den_nz := Nat.ne_of_gt <| Nat.mul_pos (Nat.div_gcd_pos_of_pos_left _ a.den_pos) b.den_pos
    have e : g1 = num.natAbs.gcd den := Rat.sub.aux a b rfl rfl rfl
    Rat.maybeNormalize num den g1 (Rat.normalize.dvd_num e) (Rat.normalize.dvd_den e)
      (Rat.normalize.den_nz den_nz e) (Rat.normalize.reduced den_nz e)

/-- **`FastRat.sub` is the difference of `Rat`.** -/
@[csimp] theorem sub_eq : @Rat.sub = @sub := by
  funext a b
  unfold sub
  split
  · next h =>
    exact (congr (congrArg _ (whole h.1)) (whole h.2)).trans
      (Rat.intCast_sub a.num b.num).symm
  · unfold Rat.sub; rfl

/-- The quotient (0 when `b = 0`, as in Lean). -/
def div (a b : Rat) : Rat := mul a b.inv

/-- **`FastRat.div` is the quotient of `Rat`.** -/
@[csimp] theorem div_eq : @Rat.div = @div := by
  funext a b
  unfold div
  rw [← mul_eq]
  rfl

/-- `*` on fractions, for the compiler. -/
@[inline, instance_reducible] def instMul : Mul Rat := ⟨mul⟩

/-- `+` on fractions, for the compiler. -/
@[inline, instance_reducible] def instAdd : Add Rat := ⟨add⟩

/-- `-` on fractions, for the compiler. -/
@[inline, instance_reducible] def instSub : Sub Rat := ⟨sub⟩

/-- `/` on fractions, for the compiler. -/
@[inline, instance_reducible] def instDiv : Div Rat := ⟨div⟩

@[csimp] theorem instMul_eq : @Rat.instMul = @instMul := by
  unfold instMul; rw [← mul_eq]; rfl

@[csimp] theorem instAdd_eq : @Rat.instAdd = @instAdd := by
  unfold instAdd; rw [← add_eq]; rfl

@[csimp] theorem instSub_eq : @Rat.instSub = @instSub := by
  unfold instSub; rw [← sub_eq]; rfl

@[csimp] theorem instDiv_eq : @Rat.instDiv = @instDiv := by
  unfold instDiv; rw [← div_eq]; rfl

end FastRat

end Englib
