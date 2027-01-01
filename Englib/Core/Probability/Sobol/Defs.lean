/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Variance shares of a polynomial model: definitions

The definitions of `Englib.Core.Probability.Sobol` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Sobol

/-- The range of one input, uniformly distributed on it. -/
structure Input where
  /-- The smallest value. -/
  lo : Rat
  /-- The largest value. -/
  hi : Rat

/-- A polynomial: terms `(coefficient, exponents)`; a missing exponent is 0. -/
abbrev Model := List (Rat × List Nat)

/-- The mean of `x ^ k` for `x` uniform on the range. -/
def Input.moment (u : Input) (k : Nat) : Rat :=
  (u.hi ^ (k + 1) - u.lo ^ (k + 1)) / ((k + 1 : Nat) * (u.hi - u.lo))

/-- The product of a list of factors. -/
def prodList (l : List Rat) : Rat := l.foldr (· * ·) 1

/-- The mean of one term without its coefficient: only the inputs that it uses count, since the
mean of `x ^ 0` is 1. -/
def termMean (n : Nat) (u : Nat → Input) (e : List Nat) : Rat :=
  prodList (((List.range n).filter fun i => e.getD i 0 != 0).map fun i =>
    (u i).moment (e.getD i 0))

/-- The mean of the model. -/
def mean (n : Nat) (u : Nat → Input) (f : Model) : Rat :=
  (f.map fun t => t.1 * termMean n u t.2).sum

/-- What two terms give to the mean of the square of the model's mean at given inputs of `S`. -/
def pairPart (n : Nat) (u : Nat → Input) (S : Nat → Bool) (e e' : List Nat) : Rat :=
  prodList (((List.range n).filter fun i => e.getD i 0 != 0 || e'.getD i 0 != 0).map fun i =>
    if S i then (u i).moment (e.getD i 0 + e'.getD i 0)
    else (u i).moment (e.getD i 0) * (u i).moment (e'.getD i 0))

/-- Do the two lists of exponents, which start at input `i`, both use some input of `S`? One walk
along both. -/
def sharesFrom (S : Nat → Bool) : Nat → List Nat → List Nat → Bool
  | i, a :: l, b :: m => (a != 0 && b != 0 && S i) || sharesFrom S (i + 1) l m
  | _, _, _ => false

/-- The variance explained by the inputs in `S`: the variance of the mean of the model when those
inputs are known. -/
def explained (n : Nat) (u : Nat → Input) (f : Model) (S : Nat → Bool) : Rat :=
  let terms := f.map fun t => (t.1, t.2, termMean n u t.2)
  (terms.map fun t => (terms.map fun t' =>
    if sharesFrom S 0 t.2.1 t'.2.1 then t.1 * t'.1 * (pairPart n u S t.2.1 t'.2.1 - t.2.2 * t'.2.2)
    else 0).sum).sum

/-- The variance of the model. -/
def variance (n : Nat) (u : Nat → Input) (f : Model) : Rat := explained n u f fun _ => true

/-- The first-order Sobol' index of input `i`: the share of the variance that it explains alone. -/
def firstIndex (n : Nat) (u : Nat → Input) (f : Model) (i : Nat) : Rat :=
  explained n u f (fun j => j == i) / variance n u f

/-- The total Sobol' index of input `i`: the share of the variance that is not explained by all
the other inputs together. -/
def totalIndex (n : Nat) (u : Nat → Input) (f : Model) (i : Nat) : Rat :=
  1 - explained n u f (fun j => j != i) / variance n u f

end Englib.Sobol
