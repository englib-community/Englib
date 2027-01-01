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

/-- The mean of the model. -/
def mean (n : Nat) (u : Nat → Input) (f : Model) : Rat :=
  (f.map fun t => t.1 * prodList ((List.range n).map fun i => (u i).moment (t.2.getD i 0))).sum

/-- What two terms give to the mean of the square of the model's mean at given inputs of `S`. -/
def pairPart (n : Nat) (u : Nat → Input) (S : Nat → Bool) (e e' : List Nat) : Rat :=
  prodList ((List.range n).map fun i =>
    if S i then (u i).moment (e.getD i 0 + e'.getD i 0)
    else (u i).moment (e.getD i 0) * (u i).moment (e'.getD i 0))

/-- The variance explained by the inputs in `S`: the variance of the mean of the model when those
inputs are known. -/
def explained (n : Nat) (u : Nat → Input) (f : Model) (S : Nat → Bool) : Rat :=
  (f.map fun t => (f.map fun t' => t.1 * t'.1 * pairPart n u S t.2 t'.2).sum).sum -
    mean n u f ^ 2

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
