/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Many integers in one: definitions

The definitions of `Englib.Core.Lanes` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Lanes

/-- `Σ_{r < R} 2^(K r)`: the number 1 in each of `R` lanes of `K` bits. -/
def ones (K : Nat) : Nat → Nat
  | 0 => 0
  | R + 1 => 1 + 2 ^ K * ones K R

/-- The constants for `R` lanes of `K` bits, computed once. -/
structure Masks where
  /-- The bits of a lane. -/
  K : Nat
  /-- The low bits that `split` drops. -/
  w : Nat
  /-- 1 in each lane. -/
  one : Nat
  /-- `2^(K − 1)` in each lane. -/
  half : Int
  /-- The low `K − w` bits of each lane. -/
  low : Nat
  /-- `2^(K − 1 − w)` in each lane. -/
  top : Nat
  /-- Numbers of bits `t`, each with the low `K − t` bits of each lane. -/
  caps : List (Nat × Nat)

/-- The constants for `R` lanes; `ts` are the sizes that `capOf` tells apart, in bits. -/
def masks (K w : Nat) (ts : List Nat) (R : Nat) : Masks :=
  let o := ones K R
  { K, w, one := o, half := (o * 2 ^ (K - 1) : Nat), low := o * (2 ^ (K - w) - 1),
    top := o * 2 ^ (K - 1 - w), caps := ts.map fun t => (t, o * (2 ^ (K - t) - 1)) }

/-- `⌊x / 2^w⌋` for every lane `x` of `X` at once, as two numbers with lanes that are not negative:
the positive parts and the negative parts. -/
def split (M : Masks) (X : Int) : Nat × Nat :=
  let h := M.K - 1 - M.w
  let v := ((X + M.half).toNat >>> M.w) &&& M.low
  let s := (v >>> h) &&& M.one
  let p := v &&& (s * 2 ^ h - s)
  (p, p + M.top - v)

/-- A bound of every lane of `P`: the first `2^t` of `caps` that is above them all, or `b`, known to
be a bound. -/
def capOf (P : Nat) (b : Nat) : List (Nat × Nat) → Nat
  | [] => b
  | c :: cs => if (P >>> c.1) &&& c.2 == 0 then min b (2 ^ c.1) else capOf P b cs

/-- The first `R` lanes, as natural numbers. -/
def lanesN (K : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | R + 1, V => (V &&& (2 ^ K - 1)) :: lanesN K R (V >>> K)

/-- The `R` lanes of `X`. -/
def lanes (M : Masks) (R : Nat) (X : Int) : List Int :=
  (lanesN M.K R (X + M.half).toNat).map fun v : Nat => (v : Int) - 2 ^ (M.K - 1)

/-- The lanes of a list, joined. -/
def join (K : Nat) : List Int → Int
  | [] => 0
  | a :: as => a + 2 ^ K * join K as

end Lanes

end Englib
