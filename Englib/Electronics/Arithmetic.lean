/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Netlist
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Arithmetic circuits: the outputs compute a formula, proved by algebra

A logic netlist that should add or multiply (an adder, a multiplier, a multiply-add unit) is
checked against a formula over words of bits, for example

  `Σ 2^i · p_i = (Σ 2^i · a_i) · (Σ 2^j · b_j)`

for an unsigned multiplier. SAT solvers find this hard for multipliers. Algebra does not: every
gate is an equation between polynomials with integer coefficients that holds on 0/1 values
(`y = a·b` for AND, `y = a + b − 2·a·b` for XOR, …). Starting from the formula
`left side − right side`, the checker replaces each gate's output by its polynomial, from the
outputs back to the inputs (*backward rewriting*, as in the AMulet tools). Each replacement
keeps the value on every set of net values that obeys the gates. If the result is the zero
polynomial, the formula holds for every input. With a modulus `M`, it is enough that every
coefficient of the result is a multiple of `M`: then the formula holds modulo `M` (an `n`-bit
adder without carry out works modulo `2^n`).

Polynomials are kept multilinear (a net times itself is the net, on 0/1 values), each monomial
a sorted list of nets and each polynomial a sorted list of terms, so equal terms meet and
cancel. Only the soundness of each step is proved; the sorting only makes the check fast.

## Main definitions

* `Netlist.Arith.Poly`, `pval`, `gatePoly`, `subst`, `Word`, `Term`, `specPoly`.
* `Netlist.Arith.arithOk`: the check.

## Main statements

* `Netlist.Arith.pval_gatePoly`: a gate's polynomial has the gate's value.
* `Netlist.Arith.pval_subst`: replacing a net by a polynomial with the same value keeps the
  value.
* `Netlist.Arith.arith_sound`: a netlist that passes the check computes the formula, for every
  input and state.

## Limits

The check proves the formula; it says nothing on timing or on what the netlist does outside the
formula. The polynomials can grow large for some designs (the check then runs long; it never
accepts a wrong formula). Wide OR and XOR gates give `2^k` terms for `k` inputs.

## Tags

multiplier verification, algebraic verification, backward rewriting, Gröbner basis

## Summary

- Contents: arithmetic circuits (multipliers, adders)
- Results: **the outputs compute the formula (for example `p = a · b`) for every input**, by
  algebra: gate polynomials rewritten from the outputs to the inputs, with adder rules checked on
  small cones

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

namespace Arith

/-- A product of nets (a monomial): its value is 1 when every net in it is on, else 0. -/
abbrev Mono := List ℕ

/-- A polynomial with integer coefficients over the nets: a list of terms (coefficient,
monomial), added together. -/
abbrev Poly := List (ℤ × Mono)

/-- 1 for on, 0 for off. -/
def bv (b : Bool) : ℤ := if b then 1 else 0

/-- The value of a monomial for the net values `w`. -/
def mval (w : ℕ → Bool) (m : Mono) : ℤ := bv (m.all w)

/-- The value of a polynomial for the net values `w`. -/
def pval (w : ℕ → Bool) (p : Poly) : ℤ := (p.map fun t => t.1 * mval w t.2).sum

variable {w : ℕ → Bool}

/-- The empty polynomial is 0. -/
@[simp] theorem pval_nil : pval w [] = 0 := rfl

/-- The value of a polynomial with one more term. -/
@[simp] theorem pval_cons (t : ℤ × Mono) (p : Poly) :
    pval w (t :: p) = t.1 * mval w t.2 + pval w p := by simp [pval]

/-- The value of two lists of terms put together. -/
@[simp] theorem pval_append (p q : Poly) : pval w (p ++ q) = pval w p + pval w q := by
  simp [pval]

/-- `bv` of an AND is a product. -/
theorem bv_and (a b : Bool) : bv (a && b) = bv a * bv b := by cases a <;> cases b <;> rfl

/-- `bv` of an OR. -/
theorem bv_or (a b : Bool) : bv (a || b) = bv a + bv b - bv a * bv b := by
  cases a <;> cases b <;> rfl

/-- `bv` of an XOR. -/
theorem bv_xor (a b : Bool) : bv (Bool.xor a b) = bv a + bv b - 2 * bv a * bv b := by
  cases a <;> cases b <;> rfl

/-- `bv` of a NOT. -/
theorem bv_not (a : Bool) : bv (!a) = 1 - bv a := by cases a <;> rfl

/-! ### Monomials -/

/-- The product of two monomials: the merge of two sorted lists, each net once. -/
def munion : Mono → Mono → Mono
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b =>
    if x < y then x :: munion a (y :: b)
    else if y < x then y :: munion (x :: a) b
    else x :: munion a b
termination_by a b => a.length + b.length

/-- The nets of a product are those of the two factors. -/
theorem mem_munion (a b : Mono) (z : ℕ) : z ∈ munion a b ↔ z ∈ a ∨ z ∈ b := by
  fun_induction munion a b with
  | case1 b => simp
  | case2 x a => simp
  | case3 x a y b h ih => simp only [List.mem_cons, ih]; tauto
  | case4 x a y b h1 h2 ih => simp only [List.mem_cons, ih]; tauto
  | case5 x a y b h1 h2 ih =>
    have : x = y := by omega
    subst this; simp only [List.mem_cons, ih]; tauto

/-- `all` on a product. -/
theorem all_munion (a b : Mono) : (munion a b).all w = (a.all w && b.all w) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, mem_munion]
  exact ⟨fun h => ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz)⟩,
    fun h z hz => hz.elim (h.1 z) (h.2 z)⟩

/-- The value of a product of monomials. -/
theorem mval_munion (a b : Mono) : mval w (munion a b) = mval w a * mval w b := by
  simp only [mval, all_munion, bv_and]

/-- The order of monomials (lexicographic), used to sort the terms. -/
def mlt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: a, y :: b => x < y || (x == y && mlt a b)

/-! ### Sums -/

/-- The merge of two sorted polynomials, `acc` holding (reversed) the terms already placed.
Terms with the same monomial are added; a zero coefficient drops the term. -/
def paddGo : Poly → Poly → Poly → Poly
  | acc, [], q => acc.reverseAux q
  | acc, s :: p, [] => acc.reverseAux (s :: p)
  | acc, s :: p, t :: q =>
    if mlt s.2 t.2 then paddGo (s :: acc) p (t :: q)
    else if mlt t.2 s.2 then paddGo (t :: acc) (s :: p) q
    else if s.2 == t.2 then
      if s.1 + t.1 = 0 then paddGo acc p q else paddGo ((s.1 + t.1, s.2) :: acc) p q
    else paddGo (t :: s :: acc) p q
termination_by _ p q => p.length + q.length

/-- Reversing keeps the value. -/
@[simp] theorem pval_reverse (a : Poly) : pval w a.reverse = pval w a := by
  simp [pval, List.map_reverse, List.sum_reverse]

/-- The value of a reversed list. -/
theorem pval_reverseAux (a b : Poly) : pval w (a.reverseAux b) = pval w a + pval w b := by
  rw [List.reverseAux_eq, pval_append, pval_reverse]

/-- The merge adds. -/
theorem pval_paddGo (acc p q : Poly) :
    pval w (paddGo acc p q) = pval w acc + pval w p + pval w q := by
  fun_induction paddGo acc p q with
  | case1 acc q => simp
  | case2 acc s p => simp
  | case3 acc s p t q h ih => rw [ih]; simp only [pval_cons]; ring
  | case4 acc s p t q h1 h2 ih => rw [ih]; simp only [pval_cons]; ring
  | case5 acc s p t q h1 h2 h3 h4 ih =>
    rw [ih]; simp only [pval_cons, beq_iff_eq] at *; rw [h3]
    linear_combination (-mval w t.2) * h4
  | case6 acc s p t q h1 h2 h3 h4 ih =>
    rw [ih]; simp only [pval_cons, beq_iff_eq] at *; rw [h3]; ring
  | case7 acc s p t q h1 h2 h3 ih => rw [ih]; simp only [pval_cons]; ring

/-- The sum of two polynomials. -/
def padd (p q : Poly) : Poly := paddGo [] p q

/-- The value of a sum. -/
@[simp] theorem pval_padd (p q : Poly) : pval w (padd p q) = pval w p + pval w q := by
  simp [padd, pval_paddGo]

/-- A polynomial with its terms sorted and equal terms added (merge sort with `padd`). -/
def pnorm : Poly → Poly
  | [] => []
  | [t] => if t.1 = 0 then [] else [t]
  | t :: u :: r =>
    padd (pnorm ((t :: u :: r).take ((r.length + 2) / 2)))
      (pnorm ((t :: u :: r).drop ((r.length + 2) / 2)))
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Sorting keeps the value. -/
@[simp] theorem pval_pnorm (p : Poly) : pval w (pnorm p) = pval w p := by
  fun_induction pnorm p with
  | case1 => rfl
  | case2 t h => simp [h]
  | case3 t h => rfl
  | case4 t u r ih1 ih2 =>
    rw [pval_padd, ih1, ih2, ← pval_append, List.take_append_drop]

/-- A constant. -/
def pconst (c : ℤ) : Poly := if c = 0 then [] else [(c, [])]

/-- The value of a constant. -/
@[simp] theorem pval_pconst (c : ℤ) : pval w (pconst c) = c := by
  unfold pconst; split <;> simp_all [mval, bv]

/-- A net. -/
def pvar (x : ℕ) : Poly := [(1, [x])]

/-- The value of a net. -/
@[simp] theorem pval_pvar (x : ℕ) : pval w (pvar x) = bv (w x) := by simp [pvar, mval]

/-- Minus a polynomial. -/
def pneg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)

/-- The value of minus a polynomial. -/
@[simp] theorem pval_pneg (p : Poly) : pval w (pneg p) = -pval w p := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [pneg, List.map_cons, pval_cons] at *; rw [ih]; ring

/-- A difference. -/
def psub (p q : Poly) : Poly := padd p (pneg q)

/-- The value of a difference. -/
@[simp] theorem pval_psub (p q : Poly) : pval w (psub p q) = pval w p - pval w q := by
  simp [psub, sub_eq_add_neg]

/-- A polynomial times a constant (terms that become zero are dropped). -/
def pscale (c : ℤ) (p : Poly) : Poly := if c = 0 then [] else p.map fun t => (c * t.1, t.2)

/-- The value of a polynomial times a constant. -/
@[simp] theorem pval_pscale (c : ℤ) (p : Poly) : pval w (pscale c p) = c * pval w p := by
  unfold pscale; split
  · simp_all
  · induction p with
    | nil => simp
    | cons t p ih => simp only [List.map_cons, pval_cons] at *; rw [ih]; ring

/-- The product of two polynomials, before sorting. -/
def pmulRaw (p q : Poly) : Poly := p.flatMap fun s => q.map fun t => (s.1 * t.1, munion s.2 t.2)

/-- A term times a polynomial. -/
theorem pval_mulTerm (s : ℤ × Mono) (q : Poly) :
    pval w (q.map fun t => (s.1 * t.1, munion s.2 t.2)) = s.1 * mval w s.2 * pval w q := by
  induction q with
  | nil => simp
  | cons t q ih => simp only [List.map_cons, pval_cons, mval_munion]; rw [ih]; ring

/-- The product, before sorting, has the product value. -/
theorem pval_pmulRaw (p q : Poly) : pval w (pmulRaw p q) = pval w p * pval w q := by
  induction p with
  | nil => simp [pmulRaw]
  | cons s p ih =>
    simp only [pmulRaw, List.flatMap_cons, pval_append, pval_cons] at *
    rw [ih, pval_mulTerm]; ring

/-- The product of two polynomials. -/
def pmul (p q : Poly) : Poly := pnorm (pmulRaw p q)

/-- The value of a product. -/
@[simp] theorem pval_pmul (p q : Poly) : pval w (pmul p q) = pval w p * pval w q := by
  simp [pmul, pval_pmulRaw]

/-! ### Gates -/

/-- The net read at position `i` of a gate (0 if there is none, as `Op.eval` reads it). -/
def pnet (xs : List ℕ) (i : ℕ) : Poly := match xs[i]? with
  | some x => pvar x
  | none => []

/-- The net at a position has the value `Op.eval` reads there. -/
theorem pval_pnet (xs : List ℕ) (i : ℕ) :
    pval w (pnet xs i) = bv ((xs.map w).getD i false) := by
  unfold pnet; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> simp [bv]

/-- `1 − p`. -/
def pnot (p : Poly) : Poly := psub (pconst 1) p

/-- The AND of several nets: their product. -/
def pandL (xs : List ℕ) : Poly := xs.foldl (fun p x => pmul p (pvar x)) (pconst 1)

/-- The OR of several nets, folded with `p + q − p·q`. -/
def porL (xs : List ℕ) : Poly :=
  xs.foldl (fun p x => psub (padd p (pvar x)) (pmul p (pvar x))) []

/-- The XOR of several nets, folded with `p + q − 2·p·q`. -/
def pxorL (xs : List ℕ) : Poly :=
  xs.foldl (fun p x => psub (padd p (pvar x)) (pscale 2 (pmul p (pvar x)))) []

/-- The AND fold: the value is the AND of the nets. -/
theorem pval_pandL_go (xs : List ℕ) (p : Poly) (b : Bool) (hp : pval w p = bv b) :
    pval w (xs.foldl (fun p x => pmul p (pvar x)) p) = bv (b && xs.all w) := by
  induction xs generalizing p b with
  | nil => simp [hp]
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (b && w x) (by rw [pval_pmul, hp, pval_pvar, bv_and])]
    simp [Bool.and_assoc]

/-- The OR fold: the value is the OR of the nets. -/
theorem pval_porL_go (xs : List ℕ) (p : Poly) (b : Bool) (hp : pval w p = bv b) :
    pval w (xs.foldl (fun p x => psub (padd p (pvar x)) (pmul p (pvar x))) p) =
      bv (b || xs.any w) := by
  induction xs generalizing p b with
  | nil => simp [hp]
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (b || w x) (by simp [hp, bv_or])]
    simp [Bool.or_assoc]

/-- The XOR fold: the value is the XOR of the nets. -/
theorem pval_pxorL_go (xs : List ℕ) (p : Poly) (b : Bool) (hp : pval w p = bv b) :
    pval w (xs.foldl (fun p x => psub (padd p (pvar x)) (pscale 2 (pmul p (pvar x)))) p) =
      bv ((xs.map w).foldl Bool.xor b) := by
  induction xs generalizing p b with
  | nil => simp [hp]
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (Bool.xor b (w x)) (by simp [hp, bv_xor]; ring)]
    simp

/-- The polynomial of a gate: on 0/1 values, it equals the gate's output. -/
def gatePoly : Op → List ℕ → Poly
  | .and, xs => pandL xs
  | .or, xs => porL xs
  | .nand, xs => pnot (pandL xs)
  | .nor, xs => pnot (porL xs)
  | .xor, xs => pxorL xs
  | .xnor, xs => pnot (pxorL xs)
  | .not, xs => pnot (pnet xs 0)
  | .buf, xs => pnet xs 0
  | .mux, xs =>
    padd (pnet xs 0) (psub (pmul (pnet xs 2) (pnet xs 1)) (pmul (pnet xs 2) (pnet xs 0)))
  | .zero, _ => []
  | .one, _ => pconst 1

/-- **A gate's polynomial has the gate's value.** -/
theorem pval_gatePoly (op : Op) (xs : List ℕ) :
    pval w (gatePoly op xs) = bv (op.eval (xs.map w)) := by
  have hand : pval w (pandL xs) = bv ((xs.map w).all id) := by
    rw [pandL, pval_pandL_go xs _ true (by simp [bv])]; simp [List.all_map]
  have hor : pval w (porL xs) = bv ((xs.map w).any id) := by
    rw [porL, pval_porL_go xs _ false (by simp [bv])]; simp [List.any_map]
  have hxor : pval w (pxorL xs) = bv ((xs.map w).foldl Bool.xor false) :=
    pval_pxorL_go xs _ false (by simp [bv])
  cases op with
  | and => exact hand
  | or => exact hor
  | nand => simp [gatePoly, pnot, hand, Op.eval, bv_not]
  | nor => simp [gatePoly, pnot, hor, Op.eval, bv_not]
  | xor => exact hxor
  | xnor => simp [gatePoly, pnot, hxor, Op.eval, bv_not]
  | not =>
    simp only [gatePoly, pnot, pval_psub, pval_pconst, pval_pnet, Op.eval, ← bv_not]
    cases xs <;> rfl
  | buf => cases xs <;> simp [gatePoly, pval_pnet, Op.eval]
  | mux =>
    simp only [gatePoly, pval_padd, pval_psub, pval_pmul, pval_pnet, Op.eval]
    cases (xs.map w).getD 2 false <;> simp [bv]
  | zero => simp [gatePoly, Op.eval, bv]
  | one => simp [gatePoly, Op.eval, bv]

/-! ### Replacing a net by its gate -/

/-- The terms that hold `y`, with `y` replaced by `g`, before sorting. -/
def substRaw (y : ℕ) (g r : Poly) : Poly :=
  r.flatMap fun s => g.map fun t => (s.1 * t.1, munion (s.2.filter (· != y)) t.2)

/-- `r` with the net `y` replaced by the polynomial `g` (`r` sorted: the terms without `y` stay
in place, the new ones are sorted and merged in). When no term holds `y`, `r` is returned
as it is, without copying. -/
def subst (y : ℕ) (g r : Poly) : Poly :=
  if r.any fun s => s.2.contains y then
    padd (r.filter fun s => !s.2.contains y)
      (pnorm (substRaw y g (r.filter fun s => s.2.contains y)))
  else r

/-- Splitting a polynomial in two by a test keeps the total value. -/
theorem pval_filter (r : Poly) (f : ℤ × Mono → Bool) :
    pval w (r.filter f) + pval w (r.filter fun s => !f s) = pval w r := by
  induction r with
  | nil => rfl
  | cons s r ih => cases h : f s <;> simp [h, ← ih] <;> ring

/-- A monomial that holds `y` is `y` times the monomial without it. -/
theorem mval_erase {m : Mono} {y : ℕ} (hy : m.contains y = true) :
    mval w (m.filter (· != y)) * bv (w y) = mval w m := by
  unfold mval; rw [← bv_and]; congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, bne_iff_ne, ne_eq]
  have hm : y ∈ m := by simpa using hy
  refine ⟨fun h z hz => ?_, fun h => ⟨fun z hz => h z hz.1, h y hm⟩⟩
  by_cases hzy : z = y
  · subst hzy; exact h.2
  · exact h.1 z ⟨hz, by simpa using hzy⟩

/-- **Replacing a net by a polynomial with the same value keeps the value.** -/
theorem pval_subst {y : ℕ} {g : Poly} (hg : pval w g = bv (w y)) (r : Poly) :
    pval w (subst y g r) = pval w r := by
  unfold subst
  split
  swap
  · rfl
  rw [pval_padd, pval_pnorm, ← pval_filter r (fun s => !s.2.contains y)]
  simp only [Bool.not_not]
  congr 1
  have hall : ∀ s ∈ r.filter (fun s => s.2.contains y), s.2.contains y = true :=
    fun s hs => (List.mem_filter.1 hs).2
  generalize r.filter (fun s => s.2.contains y) = l at hall
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [substRaw, List.flatMap_cons, pval_append, pval_cons] at *
    rw [ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))]
    have := pval_mulTerm (w := w) (s.1, s.2.filter (· != y)) g
    simp only at this
    rw [this, hg, mul_assoc, mval_erase (hall s List.mem_cons_self)]

/-! ### Words and the formula -/

/-- A word of bits: its nets, least significant first, and whether it is signed (two's
complement: the last bit weighs `−2^(n−1)`). -/
structure Word where
  /-- The nets, least significant first. -/
  nets : List ℕ
  /-- Two's complement. -/
  signed : Bool
  deriving Inhabited

/-- The unsigned value of bits, least significant first. -/
def uval (w : ℕ → Bool) : List ℕ → ℤ
  | [] => 0
  | x :: xs => bv (w x) + 2 * uval w xs

/-- The value of a word. -/
def Word.val (w : ℕ → Bool) (W : Word) : ℤ :=
  uval w W.nets - match W.signed, W.nets.getLast? with
    | true, some x => 2 ^ W.nets.length * bv (w x)
    | _, _ => 0

/-- The polynomial of unsigned bits. -/
def upoly : List ℕ → Poly
  | [] => []
  | x :: xs => padd (pvar x) (pscale 2 (upoly xs))

/-- The polynomial of bits has the unsigned value. -/
theorem pval_upoly (xs : List ℕ) : pval w (upoly xs) = uval w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [upoly, uval, ih]

/-- The polynomial of a word. -/
def Word.poly (W : Word) : Poly :=
  psub (upoly W.nets) (match W.signed, W.nets.getLast? with
    | true, some x => pscale (2 ^ W.nets.length) (pvar x)
    | _, _ => [])

/-- The polynomial of a word has its value. -/
theorem Word.pval_poly (W : Word) : pval w W.poly = W.val w := by
  unfold Word.poly Word.val
  rw [pval_psub, pval_upoly]
  congr 1
  split <;> simp

/-- A term of the formula: a constant times a product of words. -/
structure Term where
  /-- The constant. -/
  coeff : ℤ
  /-- The words multiplied together. -/
  words : List Word
  deriving Inhabited

/-- The value of a term. -/
def Term.val (w : ℕ → Bool) (t : Term) : ℤ := t.coeff * (t.words.map (Word.val w)).prod

/-- The polynomial of a term. -/
def Term.poly (t : Term) : Poly := t.words.foldl (fun p W => pmul p W.poly) (pconst t.coeff)

/-- The polynomial of a term has its value. -/
theorem Term.pval_poly (t : Term) : pval w t.poly = t.val w := by
  unfold Term.poly Term.val
  suffices ∀ (ws : List Word) (p : Poly),
      pval w (ws.foldl (fun p W => pmul p W.poly) p) = pval w p * (ws.map (Word.val w)).prod by
    rw [this]; simp
  intro ws
  induction ws with
  | nil => simp
  | cons W ws ih => intro p; rw [List.foldl_cons, ih]; simp [Word.pval_poly]; ring

/-- The polynomial of a sum of terms. -/
def sumPoly (ts : List Term) : Poly := ts.foldl (fun p t => padd p t.poly) []

/-- The polynomial of a sum has its value. -/
theorem pval_sumPoly (ts : List Term) : pval w (sumPoly ts) = (ts.map (Term.val w)).sum := by
  unfold sumPoly
  suffices ∀ p, pval w (ts.foldl (fun p t => padd p t.poly) p) =
      pval w p + (ts.map (Term.val w)).sum by simpa using this []
  induction ts with
  | nil => simp
  | cons t ts ih => intro p; rw [List.foldl_cons, ih]; simp [Term.pval_poly]; ring

/-- The formula `left side − right side`, as a polynomial. -/
def specPoly (lhs rhs : List Term) : Poly := psub (sumPoly lhs) (sumPoly rhs)

/-! ### Rules: a net equals a polynomial, checked on a small cone of gates -/

/-- A rule (untrusted until checked): the net `net` equals the polynomial `poly`, whenever the
gates `cone` (indices, in the order they are evaluated) obey their equations, whatever the
values of the nets `leaves`. Example: a full adder with inputs `a, b, c`, sum `s` and carry
`k` gives the rule `s = a + b + c − 2·k`. -/
structure Rule where
  /-- The net replaced. -/
  net : ℕ
  /-- Its polynomial. -/
  poly : Poly
  /-- The nets the cone starts from. -/
  leaves : List ℕ
  /-- The gates of the cone (indices), in the order they are evaluated. -/
  cone : List ℕ
  deriving Inhabited

/-- One gate evaluated on the values `v`: gate `k` sets its own net, the others are kept. -/
def evalStep (ga : Array (Op × List ℕ)) (base : ℕ) (v : ℕ → Bool) (k : ℕ) :
    ℕ → Bool :=
  fun n => if n == base + k then (ga.getD k default).1.eval ((ga.getD k default).2.map v)
    else v n

/-- The values on the cone, from the values `bits` of the leaves. -/
def coneEval (ga : Array (Op × List ℕ)) (base : ℕ) (leaves : List ℕ) (bits : List Bool)
    (cone : List ℕ) : ℕ → Bool :=
  cone.foldl (evalStep ga base) fun n => bits.getD (leaves.idxOf n) false

/-- Each cone gate exists and reads only nets already known (the leaves, or earlier cone
gates). Returns the nets known at the end, or `none`. -/
def coneKnown (ga : Array (Op × List ℕ)) (base : ℕ) :
    List ℕ → List ℕ → Option (List ℕ)
  | known, [] => some known
  | known, k :: ks =>
    if k < ga.size && (ga.getD k default).2.all known.contains then
      coneKnown ga base ((base + k) :: known) ks
    else none

/-- **The rule check**: the cone is well formed, the rule's net and the nets of its polynomial
are known, and for every value of the leaves the polynomial has the net's value. -/
def ruleOk (ga : Array (Op × List ℕ)) (base : ℕ) (r : Rule) : Bool :=
  match coneKnown ga base r.leaves r.cone with
  | none => false
  | some known =>
    known.contains r.net && r.poly.all (fun t => t.2.all known.contains) &&
      (Circuit.allBits r.leaves.length).all fun bits =>
        pval (coneEval ga base r.leaves bits r.cone) r.poly ==
          bv (coneEval ga base r.leaves bits r.cone r.net)

/-- The value of a polynomial depends only on the values of its nets. -/
theorem pval_congr {v : ℕ → Bool} {p : Poly} (h : ∀ t ∈ p, ∀ n ∈ t.2, v n = w n) :
    pval v p = pval w p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [pval_cons]
    rw [ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]
    have hall : t.2.all v = t.2.all w := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro h' n hn
      · rw [← h t List.mem_cons_self n hn]; exact h' n hn
      · rw [h t List.mem_cons_self n hn]; exact h' n hn
    simp only [mval, hall]

/-- The gates as an array hold the same gates. -/
theorem getD_toArray (l : List (Op × List ℕ)) (k : ℕ) :
    l.toArray.getD k default = l.getD k default := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

/-- Evaluating a well formed cone gives the values of any net values that obey the gates. -/
theorem coneEval_agrees {C : Circuit} {x st : ℕ → Bool} (hw : C.Consistent x st w) :
    ∀ (cone known known' : List ℕ) (v : ℕ → Bool),
      coneKnown C.gates.toArray C.base known cone = some known' →
      (∀ n ∈ known, v n = w n) →
      ∀ n ∈ known', cone.foldl (evalStep C.gates.toArray C.base) v n = w n := by
  intro cone
  induction cone with
  | nil =>
    intro known known' v h hv n hn
    simp only [coneKnown, Option.some.injEq] at h
    subst h; exact hv n hn
  | cons k ks ih =>
    intro known known' v h hv
    simp only [coneKnown] at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.contains_iff_mem] at hk
      apply ih _ _ _ h
      intro n hn
      simp only [evalStep, beq_iff_eq]
      split
      · rename_i hnk
        have hlt : k < C.gates.length := by simpa using hk.1
        rw [hnk, hw.2.2 k hlt, getD_toArray]
        congr 1
        refine List.map_congr_left fun i hi => hv i (hk.2 i ?_)
        rw [getD_toArray]; exact hi
      · rcases List.mem_cons.1 hn with h1 | h1
        · contradiction
        · exact hv n h1
    · exact absurd h (by simp)

/-- **A rule that passes the check holds**: on net values that obey every gate, the polynomial
has the value of the net. -/
theorem rule_sound {C : Circuit} {x st : ℕ → Bool} (hw : C.Consistent x st w) {r : Rule}
    (h : ruleOk C.gates.toArray C.base r = true) : pval w r.poly = bv (w r.net) := by
  unfold ruleOk at h
  split at h
  · exact absurd h (by simp)
  · rename_i known hk
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨hnet, hpoly⟩, hall⟩ := h
    have hb := hall (r.leaves.map w) (by simpa using Circuit.mem_allBits (r.leaves.map w))
    have h0 : ∀ n ∈ r.leaves, (r.leaves.map w).getD (r.leaves.idxOf n) false = w n := by
      intro n hn
      have hi := List.idxOf_lt_length_of_mem hn
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp [List.getElem_idxOf hi]
    have hag := coneEval_agrees hw r.cone r.leaves known _ hk h0
    unfold coneEval at hb
    rw [hag r.net hnet, pval_congr (fun t ht n hn => hag n (hpoly t ht n hn))] at hb
    exact hb

/-! ### The check -/

/-- One step: replace the net `y` by its rule's polynomial if a rule is given, else by its
gate's polynomial (a net that no gate drives is left alone). -/
def step (C : Circuit) (ga : Array (Op × List ℕ)) (r : Poly) (s : ℕ × Option Rule) : Poly :=
  match s.2 with
  | some rule => subst rule.net rule.poly r
  | none =>
    if C.base ≤ s.1 ∧ s.1 < C.base + ga.size then
      let g := ga.getD (s.1 - C.base) default
      subst s.1 (gatePoly g.1 g.2) r
    else r

/-- The formula after replacing every gate's output by the gate's polynomial, from the last
gate back to the first. -/
def reduce (C : Circuit) (r : Poly) : Poly :=
  C.gates.zipIdx.reverse.foldl (fun r e => subst (C.base + e.2) (gatePoly e.1.1 e.1.2) r) r

/-- Drop the terms whose coefficient is a multiple of `M`: they count for nothing modulo `M`.
With `M = 0`, only the terms with coefficient 0 are dropped. -/
def pmod (M : ℕ) (r : Poly) : Poly := r.filter fun t => !decide ((M : ℤ) ∣ t.1)

/-- Dropping the multiples of `M` changes the value by a multiple of `M`. -/
theorem dvd_pval_sub_pmod (M : ℕ) (r : Poly) : (M : ℤ) ∣ pval w r - pval w (pmod M r) := by
  rw [← pval_filter r (fun t => !decide ((M : ℤ) ∣ t.1)), pmod, add_sub_cancel_left]
  apply List.dvd_sum
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  have := (List.mem_filter.1 ht).2
  simp only [Bool.not_not, decide_eq_true_eq] at this
  exact Dvd.dvd.mul_right this _

/-- **The check**: every rule passes its check; then, after the given steps (in their order),
dropping the terms that are multiples of `M`, and a last pass over every gate, each
coefficient is a multiple of `M` (with `M = 0`: the polynomial is zero). The steps only make
the check fast; any order is sound. Dropping the multiples of `M` first keeps a carry that
falls off the top of an `n`-bit adder from being expanded through the whole carry chain. -/
def arithOk (C : Circuit) (lhs rhs : List Term) (M : ℕ) (steps : List (ℕ × Option Rule)) :
    Bool :=
  let ga := C.gates.toArray
  steps.all (fun s => match s.2 with
    | some rule => ruleOk ga C.base rule
    | none => true) &&
  (reduce C (pmod M (steps.foldl (step C ga) (specPoly lhs rhs)))).all fun t =>
    decide ((M : ℤ) ∣ t.1)

/-- Replacing every gate keeps the value, on net values that obey every gate. -/
theorem pval_reduce {C : Circuit} {x st : ℕ → Bool} (hw : C.Consistent x st w) (r : Poly) :
    pval w (reduce C r) = pval w r := by
  unfold reduce
  have key : ∀ e ∈ C.gates.zipIdx.reverse, ∀ r : Poly,
      pval w (subst (C.base + e.2) (gatePoly e.1.1 e.1.2) r) = pval w r := by
    intro e he r
    obtain ⟨g, k⟩ := e
    have hm := List.mem_reverse.1 he
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
    have hg : C.gates.getD k default = g := by simp only at hgk; rw [← hgk]; simp [hk]
    apply pval_subst
    rw [pval_gatePoly, hw.2.2 k hk, hg]
  generalize C.gates.zipIdx.reverse = l at key
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih _ (fun e he => key e (List.mem_cons_of_mem _ he)), key e (by simp)]

/-- A step keeps the value, when its rule (if any) passes its check. -/
theorem pval_step {C : Circuit} {x st : ℕ → Bool} (hw : C.Consistent x st w) {r : Poly}
    {s : ℕ × Option Rule}
    (hs : (match s.2 with
      | some rule => ruleOk C.gates.toArray C.base rule
      | none => true) = true) :
    pval w (step C C.gates.toArray r s) = pval w r := by
  unfold step
  split
  · rename_i rule hr
    rw [hr] at hs
    exact pval_subst (rule_sound hw hs) r
  · split
    · rename_i hy
      apply pval_subst
      have hk : s.1 - C.base < C.gates.length := by simp at hy; omega
      rw [pval_gatePoly, getD_toArray, ← hw.2.2 _ hk]
      congr 2; omega
    · rfl

/-- **Soundness**: if the check passes, then for every input and state, and any values on the
nets that obey every gate, the formula holds modulo `M` (exactly when `M = 0`):
`M` divides `Σ left terms − Σ right terms`. -/
theorem arith_sound {C : Circuit} {lhs rhs : List Term} {M : ℕ}
    {steps : List (ℕ × Option Rule)}
    (h : arithOk C lhs rhs M steps = true) {x st : ℕ → Bool} (hw : C.Consistent x st w) :
    (M : ℤ) ∣ (lhs.map (Term.val w)).sum - (rhs.map (Term.val w)).sum := by
  rw [← pval_sumPoly, ← pval_sumPoly, ← pval_psub, ← specPoly]
  unfold arithOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hrules, hcoef⟩ := h
  have hfold : ∀ (l : List (ℕ × Option Rule)) (r : Poly), (∀ s ∈ l, s ∈ steps) →
      pval w (l.foldl (step C C.gates.toArray) r) = pval w r := by
    intro l
    induction l with
    | nil => intro r _; rfl
    | cons s l ih =>
      intro r hl
      rw [List.foldl_cons, ih _ (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')),
        pval_step hw (hrules s (hl s List.mem_cons_self))]
  rw [← hfold steps _ (fun s hs => hs)]
  have hlast : (M : ℤ) ∣ pval w (pmod M (steps.foldl (step C C.gates.toArray)
      (specPoly lhs rhs))) := by
    rw [← pval_reduce hw]
    apply List.dvd_sum
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact Dvd.dvd.mul_right (of_decide_eq_true (hcoef t ht)) _
  have := dvd_pval_sub_pmod (w := w) M (steps.foldl (step C C.gates.toArray) (specPoly lhs rhs))
  simpa using dvd_add this hlast

/-! ### From "modulo `M`" to "exactly": the ranges of the two sides -/

/-- A range of whole numbers `[lo, hi]`, as a pair. -/
abbrev Range := ℤ × ℤ

/-- The range of a word's value: `[0, 2^n − 1]` unsigned, `[−2^(n−1), 2^(n−1) − 1]` in two's
complement (`n` bits). -/
def Word.range (W : Word) : Range :=
  match W.signed, W.nets.getLast? with
  | true, some _ => (-2 ^ (W.nets.length - 1), 2 ^ (W.nets.length - 1) - 1)
  | _, _ => (0, 2 ^ W.nets.length - 1)

/-- The range of a product: the least and the largest of the four corner products. -/
def rmul (a b : Range) : Range :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

/-- The range of a term: its constant times the ranges of its words. -/
def Term.range (t : Term) : Range := t.words.foldl (fun r W => rmul r W.range) (t.coeff, t.coeff)

/-- The range of a sum of terms. -/
def sumRange (ts : List Term) : Range := ts.foldl (fun r t => (r.1 + t.range.1, r.2 + t.range.2))
  (0, 0)

/-- **The exactness check**: `left side − right side` always lies strictly between `−M` and `M`
(computed from the ranges), and `M > 0`. Then a multiple of `M` there can only be 0. -/
def exactOk (lhs rhs : List Term) (M : ℕ) : Bool :=
  0 < M && decide ((sumRange lhs).2 - (sumRange rhs).1 < M) &&
    decide (-(M : ℤ) < (sumRange lhs).1 - (sumRange rhs).2)

/-- A bit's value is at least 0. -/
theorem bv_nonneg (b : Bool) : 0 ≤ bv b := by cases b <;> decide

/-- A bit's value is at most 1. -/
theorem bv_le_one (b : Bool) : bv b ≤ 1 := by cases b <;> decide

/-- Unsigned bits have a value in `[0, 2^n − 1]`. -/
theorem uval_mem (w : ℕ → Bool) : ∀ l : List ℕ, 0 ≤ uval w l ∧ uval w l ≤ 2 ^ l.length - 1
  | [] => by simp [uval]
  | x :: l => by
    obtain ⟨h1, h2⟩ := uval_mem w l
    have := bv_nonneg (w x); have := bv_le_one (w x)
    simp only [uval, List.length_cons, pow_succ]
    constructor <;> nlinarith

/-- The top bit weighs `2^(n−1)`. -/
theorem uval_append (w : ℕ → Bool) (x : ℕ) :
    ∀ l : List ℕ, uval w (l ++ [x]) = uval w l + 2 ^ l.length * bv (w x)
  | [] => by simp [uval]
  | y :: l => by
    simp only [List.cons_append, uval, uval_append w x l, List.length_cons, pow_succ]; ring

/-- **A word's value lies in its range.** -/
theorem Word.val_mem_range (w : ℕ → Bool) (W : Word) :
    W.range.1 ≤ W.val w ∧ W.val w ≤ W.range.2 := by
  unfold Word.range Word.val
  rcases hs : W.signed <;> rcases hl : W.nets.getLast? with _ | x
  all_goals try (simp only; have := uval_mem w W.nets; constructor <;> linarith)
  -- signed, with a top bit `x`
  obtain ⟨l, hlx⟩ : ∃ l, W.nets = l ++ [x] :=
    ⟨W.nets.dropLast, (List.dropLast_append_getLast? x hl).symm⟩
  simp only [hlx, uval_append, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    pow_succ]
  have := uval_mem w l; have := bv_nonneg (w x); have := bv_le_one (w x)
  constructor <;> nlinarith

/-- `x · c` lies between the corner values, for `x` in `[x₁, x₂]`. -/
theorem mul_mem_corners {x x₁ x₂ : ℤ} (c : ℤ) (h₁ : x₁ ≤ x) (h₂ : x ≤ x₂) :
    min (x₁ * c) (x₂ * c) ≤ x * c ∧ x * c ≤ max (x₁ * c) (x₂ * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- **A product lies in the product range.** -/
theorem mul_mem_rmul {a b : Range} {x y : ℤ} (ha : a.1 ≤ x ∧ x ≤ a.2) (hb : b.1 ≤ y ∧ y ≤ b.2) :
    (rmul a b).1 ≤ x * y ∧ x * y ≤ (rmul a b).2 := by
  obtain ⟨l1, u1⟩ := mul_mem_corners y ha.1 ha.2
  obtain ⟨l2, u2⟩ := mul_mem_corners a.1 hb.1 hb.2
  obtain ⟨l3, u3⟩ := mul_mem_corners a.2 hb.1 hb.2
  simp only [mul_comm _ a.1, mul_comm _ a.2] at l2 u2 l3 u3
  unfold rmul
  constructor
  · simp only [min_le_iff] at l1 ⊢
    rcases l1 with h | h
    · simp only [min_le_iff] at l2; omega
    · simp only [min_le_iff] at l3; omega
  · simp only [le_max_iff] at u1 ⊢
    rcases u1 with h | h
    · simp only [le_max_iff] at u2; omega
    · simp only [le_max_iff] at u3; omega

/-- **A term's value lies in its range.** -/
theorem Term.val_mem_range (w : ℕ → Bool) (t : Term) :
    t.range.1 ≤ t.val w ∧ t.val w ≤ t.range.2 := by
  unfold Term.range Term.val
  suffices ∀ (ws : List Word) (r : Range) (v : ℤ), r.1 ≤ v ∧ v ≤ r.2 →
      (ws.foldl (fun r W => rmul r W.range) r).1 ≤ v * (ws.map (Word.val w)).prod ∧
        v * (ws.map (Word.val w)).prod ≤ (ws.foldl (fun r W => rmul r W.range) r).2 from
    this t.words _ t.coeff ⟨le_rfl, le_rfl⟩
  intro ws
  induction ws with
  | nil => intro r v h; simpa using h
  | cons W ws ih =>
    intro r v h
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _ _ (mul_mem_rmul h (W.val_mem_range w))

/-- **A sum of terms lies in its range.** -/
theorem sum_mem_sumRange (w : ℕ → Bool) (ts : List Term) :
    (sumRange ts).1 ≤ (ts.map (Term.val w)).sum ∧ (ts.map (Term.val w)).sum ≤ (sumRange ts).2 := by
  unfold sumRange
  suffices ∀ (r : Range) (v : ℤ), r.1 ≤ v ∧ v ≤ r.2 →
      (ts.foldl (fun r t => (r.1 + t.range.1, r.2 + t.range.2)) r).1 ≤
          v + (ts.map (Term.val w)).sum ∧
        v + (ts.map (Term.val w)).sum ≤
          (ts.foldl (fun r t => (r.1 + t.range.1, r.2 + t.range.2)) r).2 by
    simpa using this (0, 0) 0 ⟨le_rfl, le_rfl⟩
  induction ts with
  | nil => intro r v h; simpa using h
  | cons t ts ih =>
    intro r v h
    have ht := t.val_mem_range w
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih _ _ ⟨by simp only; linarith, by simp only; linarith⟩

/-- **Exactness**: when `exactOk` passes, a formula that holds modulo `M` holds exactly (the
two sides cannot differ by a nonzero multiple of `M`). -/
theorem exact_of_dvd {lhs rhs : List Term} {M : ℕ} (h : exactOk lhs rhs M = true)
    {w : ℕ → Bool}
    (hd : (M : ℤ) ∣ (lhs.map (Term.val w)).sum - (rhs.map (Term.val w)).sum) :
    (lhs.map (Term.val w)).sum = (rhs.map (Term.val w)).sum := by
  simp only [exactOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  have hl := sum_mem_sumRange w lhs
  have hr := sum_mem_sumRange w rhs
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

end Arith

end Netlist

end Englib
