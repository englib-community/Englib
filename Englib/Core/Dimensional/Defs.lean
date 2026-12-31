/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat
public import Init

/-!
# Dimensional analysis: definitions

The definitions of `Englib.Core.Dimensional` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Dimensional

/-- `∑ f i` over `i : Fin n`, as a list sum (the checker's form of `∑ i, f i`). -/
def sumFin (n : Nat) (f : Fin n → Rat) : Rat := ((List.finRange n).map f).sum

/-- `x ^ z` for an integer `z`: `x ^ z` or `(x ^ |z|)⁻¹`. -/
def qzpow (x : Rat) (z : Int) : Rat := if 0 ≤ z then x ^ z.toNat else (x ^ z.natAbs)⁻¹

/-- `1` if `i = j`, else `0`: the entries of an identity matrix. -/
def delta {n : Nat} (i j : Fin n) : Rat := if i = j then 1 else 0

/-- **A set of dimensionless groups with the data that proves it complete** (Buckingham).

`n` quantities, each with a dimension: `D b q` is the exponent of the base dimension `b` (one of
`m`: time, length, mass, … and any declared) in the dimension of quantity `q`. `k` groups, each a
product of powers of the quantities: `G i q` is the (rational) exponent of `q` in group `i`.

The proof data: the quantities split into `r` repeating ones (`rep`) and `k` others (`nonrep`),
`side` saying which each quantity is; `L` is a left inverse of the dimensions of the repeating
quantities (`∑ b, L i b · D b (rep j) = δ i j`: they are dimensionally independent); `N` is the
inverse of the matrix `M i l = G i (nonrep l)` of the groups' exponents on the other quantities.
The checker finds `rep`, `L` and `N` itself; only their identities are trusted, and they are
checked exactly. -/
structure PiSet where
  /-- Number of quantities. -/
  n : Nat
  /-- Number of base dimensions. -/
  m : Nat
  /-- Number of groups. -/
  k : Nat
  /-- Number of repeating quantities. -/
  r : Nat
  /-- Dimension exponents: `D b q` for base `b` and quantity `q`. -/
  D : Fin m → Fin n → Rat
  /-- Group exponents: `G i q` for group `i` and quantity `q`. -/
  G : Fin k → Fin n → Rat
  /-- The repeating quantities. -/
  rep : Fin r → Fin n
  /-- The other quantities, one per group. -/
  nonrep : Fin k → Fin n
  /-- Which of the two each quantity is. -/
  side : Fin n → Fin r ⊕ Fin k
  /-- A left inverse of the dimensions of the repeating quantities. -/
  L : Fin r → Fin m → Rat
  /-- The inverse of the groups' exponents on the other quantities. -/
  N : Fin k → Fin k → Rat

namespace PiSet

variable (P : PiSet)

/-- The exponent of base `b` in the dimension of the product `∏ q ^ v q`. -/
def dimOf (v : Fin P.n → Rat) (b : Fin P.m) : Rat := sumFin P.n fun q => P.D b q * v q

/-- Whether `side` describes `rep` and `nonrep`: each quantity is the repeating or the other
quantity `side` names, and each repeating and other quantity is named so. -/
def sideOkB : Bool :=
  (List.finRange P.n).all (fun q => match P.side q with
    | .inl j => decide (P.rep j = q)
    | .inr i => decide (P.nonrep i = q)) &&
  (List.finRange P.r).all (fun j => decide (P.side (P.rep j) = .inl j)) &&
  (List.finRange P.k).all (fun i => decide (P.side (P.nonrep i) = .inr i))

/-- **The check**: every group dimensionless (`∑ q, D b q · G i q = 0` for every base `b`),
`L` a left inverse of the repeating quantities' dimensions, `N` an inverse (on both sides) of the
groups' exponents on the other quantities, and `side` consistent. Cost: `O((k + r) · (m + k) ·
n)` exact operations, small for the handful of quantities of a dimensional analysis. -/
def okB : Bool :=
  (List.finRange P.k).all (fun i => (List.finRange P.m).all fun b => P.dimOf (P.G i) b == 0) &&
  (List.finRange P.r).all (fun i => (List.finRange P.r).all fun j =>
    sumFin P.m (fun b => P.L i b * P.D b (P.rep j)) == delta i j) &&
  (List.finRange P.k).all (fun i => (List.finRange P.k).all fun j =>
    sumFin P.k (fun l => P.G i (P.nonrep l) * P.N l j) == delta i j) &&
  (List.finRange P.k).all (fun i => (List.finRange P.k).all fun j =>
    sumFin P.k (fun l => P.N i l * P.G l (P.nonrep j)) == delta i j) &&
  P.sideOkB

/-- The coefficients of a dimensionless product `v` on the groups: `c i = ∑ l, v (nonrep l) ·
N l i` (`PiSet.span`). -/
def coef (v : Fin P.n → Rat) (i : Fin P.k) : Rat :=
  sumFin P.k fun l => v (P.nonrep l) * P.N l i

/-- Whether `d` times every exponent of group `i` is an integer (so that the group's value to
the power `d` is a rational number when the quantities are). -/
def intPowB (i : Fin P.k) (d : Nat) : Bool :=
  (List.finRange P.n).all fun q => ((d : Rat) * P.G i q).den == 1

/-- The value of group `i` to the power `d`, for rational values `x` of the quantities:
`∏ q, x q ^ (d · G i q)` (`d · G i q` an integer when `intPowB` holds;
`PiSet.groupValue_pow`). -/
def powVal (i : Fin P.k) (d : Nat) (x : Fin P.n → Rat) : Rat :=
  ((List.finRange P.n).map fun q => qzpow (x q) ((d : Rat) * P.G i q).num).prod

end PiSet

/-! ### Normalized equations -/

/-- **An equation and its normalized (dimensionless) form.**

The equation is `∑ₜ c t · ∏ q, x q ^ a t q = 0` over `T` terms in `n` quantities `x` (integer
exponents `a`). Each quantity is written `x q = s q · x* q`: its scale `s q` is a product of
powers of `p` reference quantities `ρ` (`s q = ∏ j, ρ j ^ e q j`, rational exponents), `x* q` its
dimensionless value. Dividing by the reference scale `S = sNum · ∏ j, ρ j ^ sExp j` gives the
normalized equation `∑ₜ κ t · ∏ j, ρ j ^ g t j · ∏ q, x* q ^ a t q = 0`, whose coefficients are
`κ t` (numbers) times the groups `∏ ρ ^ g t` (`Dimensional.NormEq.okB` checks the exponents and
numbers; the certificate checks that the groups are dimensionless). -/
structure NormEq where
  /-- Number of terms. -/
  T : Nat
  /-- Number of quantities. -/
  n : Nat
  /-- Number of reference quantities. -/
  p : Nat
  /-- The coefficient of each term. -/
  c : Fin T → Rat
  /-- The exponent of each quantity in each term. -/
  a : Fin T → Fin n → Int
  /-- The scale of each quantity: exponents of the references. -/
  e : Fin n → Fin p → Rat
  /-- The numeric factor of the reference scale (nonzero). -/
  sNum : Rat
  /-- The exponents of the references in the reference scale. -/
  sExp : Fin p → Rat
  /-- The number of each normalized coefficient. -/
  κ : Fin T → Rat
  /-- The exponents of the references in each normalized coefficient. -/
  g : Fin T → Fin p → Rat

namespace NormEq

variable (E : NormEq)

/-- **The check of a normalization**: the reference scale's number is nonzero, and each term's
normalized coefficient is its coefficient times the scales of its quantities, divided by the
reference scale: `κ t = c t / sNum` and `g t j = ∑ q, a t q · e q j − sExp j`. -/
def okB : Bool :=
  E.sNum != 0 &&
  (List.finRange E.T).all fun t => E.κ t == E.c t / E.sNum &&
    (List.finRange E.p).all fun j =>
      E.g t j == sumFin E.n (fun q => (E.a t q : Rat) * E.e q j) - E.sExp j

end NormEq

end Dimensional

end Englib
