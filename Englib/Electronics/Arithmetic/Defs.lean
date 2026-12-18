/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Netlist.Defs

/-!
# Arithmetic circuits: the outputs compute a formula, proved by algebra: definitions

The definitions of `Englib.Electronics.Arithmetic` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

namespace Arith

/-- A product of nets (a monomial): its value is 1 when every net in it is on, else 0. -/
abbrev Mono := List Nat

/-- A polynomial with integer coefficients over the nets: a list of terms (coefficient,
monomial), added together. -/
abbrev Poly := List (Int × Mono)

/-- 1 for on, 0 for off. -/
def bv (b : Bool) : Int := if b then 1 else 0

/-- The value of a monomial for the net values `w`. -/
def mval (w : Nat → Bool) (m : Mono) : Int := bv (m.all w)

/-- The value of a polynomial for the net values `w`. -/
def pval (w : Nat → Bool) (p : Poly) : Int := (p.map fun t => t.1 * mval w t.2).sum

variable {w : Nat → Bool}

/-- The product of two monomials: the merge of two sorted lists, each net once. -/
def munion : Mono → Mono → Mono
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b =>
    if x < y then x :: munion a (y :: b)
    else if y < x then y :: munion (x :: a) b
    else x :: munion a b
termination_by a b => a.length + b.length

/-- The order of monomials (lexicographic), used to sort the terms. -/
def mlt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: a, y :: b => x < y || (x == y && mlt a b)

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

/-- The sum of two polynomials. -/
def padd (p q : Poly) : Poly := paddGo [] p q

/-- A polynomial with its terms sorted and equal terms added (merge sort with `padd`). -/
def pnorm : Poly → Poly
  | [] => []
  | [t] => if t.1 = 0 then [] else [t]
  | t :: u :: r =>
    padd (pnorm ((t :: u :: r).take ((r.length + 2) / 2)))
      (pnorm ((t :: u :: r).drop ((r.length + 2) / 2)))
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- A constant. -/
def pconst (c : Int) : Poly := if c = 0 then [] else [(c, [])]

/-- A net. -/
def pvar (x : Nat) : Poly := [(1, [x])]

/-- Minus a polynomial. -/
def pneg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)

/-- A difference. -/
def psub (p q : Poly) : Poly := padd p (pneg q)

/-- A polynomial times a constant (terms that become zero are dropped). -/
def pscale (c : Int) (p : Poly) : Poly := if c = 0 then [] else p.map fun t => (c * t.1, t.2)

/-- The product of two polynomials, before sorting. -/
def pmulRaw (p q : Poly) : Poly := p.flatMap fun s => q.map fun t => (s.1 * t.1, munion s.2 t.2)

/-- The product of two polynomials. -/
def pmul (p q : Poly) : Poly := pnorm (pmulRaw p q)

/-- The net read at position `i` of a gate (0 if there is none, as `Op.eval` reads it). -/
def pnet (xs : List Nat) (i : Nat) : Poly := match xs[i]? with
  | some x => pvar x
  | none => []

/-- `1 − p`. -/
def pnot (p : Poly) : Poly := psub (pconst 1) p

/-- The AND of several nets: their product. -/
def pandL (xs : List Nat) : Poly := xs.foldl (fun p x => pmul p (pvar x)) (pconst 1)

/-- The OR of several nets, folded with `p + q − p·q`. -/
def porL (xs : List Nat) : Poly :=
  xs.foldl (fun p x => psub (padd p (pvar x)) (pmul p (pvar x))) []

/-- The XOR of several nets, folded with `p + q − 2·p·q`. -/
def pxorL (xs : List Nat) : Poly :=
  xs.foldl (fun p x => psub (padd p (pvar x)) (pscale 2 (pmul p (pvar x)))) []

/-- The polynomial of a gate: on 0/1 values, it equals the gate's output. -/
def gatePoly : Op → List Nat → Poly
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

/-- The terms that hold `y`, with `y` replaced by `g`, before sorting. -/
def substRaw (y : Nat) (g r : Poly) : Poly :=
  r.flatMap fun s => g.map fun t => (s.1 * t.1, munion (s.2.filter (· != y)) t.2)

/-- `r` with the net `y` replaced by the polynomial `g` (`r` sorted: the terms without `y` stay
in place, the new ones are sorted and merged in). When no term holds `y`, `r` is returned
as it is, without copying. -/
def subst (y : Nat) (g r : Poly) : Poly :=
  if r.any fun s => s.2.contains y then
    padd (r.filter fun s => !s.2.contains y)
      (pnorm (substRaw y g (r.filter fun s => s.2.contains y)))
  else r

/-- A word of bits: its nets, least significant first, and whether it is signed (two's
complement: the last bit weighs `−2^(n−1)`). -/
structure Word where
  /-- The nets, least significant first. -/
  nets : List Nat
  /-- Two's complement. -/
  signed : Bool
  deriving Inhabited

/-- The unsigned value of bits, least significant first. -/
def uval (w : Nat → Bool) : List Nat → Int
  | [] => 0
  | x :: xs => bv (w x) + 2 * uval w xs

/-- The value of a word. -/
def Word.val (w : Nat → Bool) (W : Word) : Int :=
  uval w W.nets - match W.signed, W.nets.getLast? with
    | true, some x => 2 ^ W.nets.length * bv (w x)
    | _, _ => 0

/-- The polynomial of unsigned bits. -/
def upoly : List Nat → Poly
  | [] => []
  | x :: xs => padd (pvar x) (pscale 2 (upoly xs))

/-- The polynomial of a word. -/
def Word.poly (W : Word) : Poly :=
  psub (upoly W.nets) (match W.signed, W.nets.getLast? with
    | true, some x => pscale (2 ^ W.nets.length) (pvar x)
    | _, _ => [])

/-- A term of the formula: a constant times a product of words. -/
structure Term where
  /-- The constant. -/
  coeff : Int
  /-- The words multiplied together. -/
  words : List Word
  deriving Inhabited

/-- The value of a term. -/
def Term.val (w : Nat → Bool) (t : Term) : Int := t.coeff * (t.words.map (Word.val w)).prod

/-- The polynomial of a term. -/
def Term.poly (t : Term) : Poly := t.words.foldl (fun p W => pmul p W.poly) (pconst t.coeff)

/-- The polynomial of a sum of terms. -/
def sumPoly (ts : List Term) : Poly := ts.foldl (fun p t => padd p t.poly) []

/-- The formula `left side − right side`, as a polynomial. -/
def specPoly (lhs rhs : List Term) : Poly := psub (sumPoly lhs) (sumPoly rhs)

/-- A rule (untrusted until checked): the net `net` equals the polynomial `poly`, whenever the
gates `cone` (indices, in the order they are evaluated) obey their equations, whatever the
values of the nets `leaves`. Example: a full adder with inputs `a, b, c`, sum `s` and carry
`k` gives the rule `s = a + b + c − 2·k`. -/
structure Rule where
  /-- The net replaced. -/
  net : Nat
  /-- Its polynomial. -/
  poly : Poly
  /-- The nets the cone starts from. -/
  leaves : List Nat
  /-- The gates of the cone (indices), in the order they are evaluated. -/
  cone : List Nat
  deriving Inhabited

/-- One gate evaluated on the values `v`: gate `k` sets its own net, the others are kept. -/
def evalStep (ga : Array (Op × List Nat)) (base : Nat) (v : Nat → Bool) (k : Nat) :
    Nat → Bool :=
  fun n => if n == base + k then (ga.getD k default).1.eval ((ga.getD k default).2.map v)
    else v n

/-- The values on the cone, from the values `bits` of the leaves. -/
def coneEval (ga : Array (Op × List Nat)) (base : Nat) (leaves : List Nat) (bits : List Bool)
    (cone : List Nat) : Nat → Bool :=
  cone.foldl (evalStep ga base) fun n => bits.getD (leaves.idxOf n) false

/-- Each cone gate exists and reads only nets already known (the leaves, or earlier cone
gates). Returns the nets known at the end, or `none`. -/
def coneKnown (ga : Array (Op × List Nat)) (base : Nat) :
    List Nat → List Nat → Option (List Nat)
  | known, [] => some known
  | known, k :: ks =>
    if k < ga.size && (ga.getD k default).2.all known.contains then
      coneKnown ga base ((base + k) :: known) ks
    else none

/-- **The rule check**: the cone is well formed, the rule's net and the nets of its polynomial
are known, and for every value of the leaves the polynomial has the net's value. -/
def ruleOk (ga : Array (Op × List Nat)) (base : Nat) (r : Rule) : Bool :=
  match coneKnown ga base r.leaves r.cone with
  | none => false
  | some known =>
    known.contains r.net && r.poly.all (fun t => t.2.all known.contains) &&
      (Circuit.allBits r.leaves.length).all fun bits =>
        pval (coneEval ga base r.leaves bits r.cone) r.poly ==
          bv (coneEval ga base r.leaves bits r.cone r.net)

/-- One step: replace the net `y` by its rule's polynomial if a rule is given, else by its
gate's polynomial (a net that no gate drives is left alone). -/
def step (C : Circuit) (ga : Array (Op × List Nat)) (r : Poly) (s : Nat × Option Rule) : Poly :=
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
def pmod (M : Nat) (r : Poly) : Poly := r.filter fun t => !decide ((M : Int) ∣ t.1)

/-- **The check**: every rule passes its check; then, after the given steps (in their order),
dropping the terms that are multiples of `M`, and a last pass over every gate, each
coefficient is a multiple of `M` (with `M = 0`: the polynomial is zero). The steps only make
the check fast; any order is sound. Dropping the multiples of `M` first keeps a carry that
falls off the top of an `n`-bit adder from being expanded through the whole carry chain. -/
def arithOk (C : Circuit) (lhs rhs : List Term) (M : Nat) (steps : List (Nat × Option Rule)) :
    Bool :=
  let ga := C.gates.toArray
  steps.all (fun s => match s.2 with
    | some rule => ruleOk ga C.base rule
    | none => true) &&
  (reduce C (pmod M (steps.foldl (step C ga) (specPoly lhs rhs)))).all fun t =>
    decide ((M : Int) ∣ t.1)

/-- A range of whole numbers `[lo, hi]`, as a pair. -/
abbrev Range := Int × Int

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
def exactOk (lhs rhs : List Term) (M : Nat) : Bool :=
  0 < M && decide ((sumRange lhs).2 - (sumRange rhs).1 < M) &&
    decide (-(M : Int) < (sumRange lhs).1 - (sumRange rhs).2)

end Arith

end Netlist

end Englib
