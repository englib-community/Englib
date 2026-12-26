/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt.Defs

/-!
# Binomial tails: definitions

The definitions of `Englib.Core.Statistics.Binomial` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Statistics

/-- The binomial coefficient `n choose i`, computed as `∏ (n − j) / (j + 1)`, each division
exact (`Englib.Statistics.choose_eq` proves it is Mathlib's `Nat.choose`). -/
def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => choose n i * (n - i) / (i + 1)

/-- The probability of exactly `i` failures in `n` independent trials, each failing with
probability `p`: `C(n, i) p^i (1 − p)^(n − i)`. -/
def binomPmf (n i : Nat) (p : Rat) : Rat :=
  (choose n i : Rat) * p ^ i * (1 - p) ^ (n - i)

/-- The probability of at most `k` failures in `n` independent trials, each failing with
probability `p`: `Σ_{i ≤ k} C(n, i) p^i (1 − p)^(n − i)`. -/
def binomCdf (n k : Nat) (p : Rat) : Rat :=
  (List.ofFn fun (i : Fin (k + 1)) => binomPmf n i p).sum

/-! ### An upper bound in integers, for large samples -/

/-- On the grid of `one`: an upper bound of `x^n` for `0 ≤ x ≤ 1`, by squaring, each product rounded
up (`one`, which is one too, if the fuel runs out). -/
def powUp (one x : Int) : Nat → Nat → Int
  | 0, _ => one
  | f + 1, n =>
    if n = 0 then one
    else
      let h := powUp one x f (n / 2)
      let s := ExpInt.cdiv (h * h) one
      if n % 2 = 1 then ExpInt.cdiv (s * x) one else s

/-- The sum of `k` more terms after the term `i`, with `T` an upper bound of that term and `S` of the
sum so far; `a / d` is `p / (1 − p)`, and each term comes from the one before, rounded up. -/
def tailUp (n : Nat) (a d : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, S => S
  | k + 1, i, T, S =>
    let T' := ExpInt.cdiv (T * (((n - i : Nat) : Int) * a)) (((i + 1 : Nat) : Int) * d)
    tailUp n a d k (i + 1) T' (S + T')

/-- The bits of the grid: about those of `1 / (1 − p)^n`, by which an error of the first term may
grow, and 100 more. A choice: with fewer the bound is only looser. -/
def tailBits (n : Nat) (p : Rat) : Nat :=
  100 + min (16 * n) (3 * n * p.num.toNat / (2 * (p.den - p.num.toNat)))

/-- **An upper bound of `binomCdf`** for `0 ≤ p < 1` and `k ≤ n`, computed with integers in about
`k` steps; `binomCdf` itself otherwise. -/
def binomCdfUp (n k : Nat) (p : Rat) : Rat :=
  if 0 ≤ p ∧ p < 1 ∧ k ≤ n then
    let one : Int := 2 ^ tailBits n p
    let d : Int := p.den - p.num
    let T := powUp one (ExpInt.cdiv (d * one) p.den) (n.log2 + 1) n
    (tailUp n p.num d k 0 T T : Rat) / one
  else binomCdf n k p

/-- Up to this number of trials the exact probability is computed. -/
def exactTrials : Nat := 2000

/-- At most `k` failures in `n` trials has a probability at most `α` at the failure rate `p`:
exactly for small samples, by the upper bound for large ones. -/
def tailOk (n k : Nat) (p α : Rat) : Bool :=
  if n ≤ exactTrials then decide (binomCdf n k p ≤ α) else decide (binomCdfUp n k p ≤ α)

end Statistics

end Englib
