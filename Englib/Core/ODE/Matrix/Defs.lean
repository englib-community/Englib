/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Path.Defs

/-!
# Trajectories in new coordinates, checked with slope tables: definitions

The definitions of `Englib.Core.ODE.Matrix` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODEMatrix

variable {n : Nat}

/-- A table stored as an array of rows, so that each entry is computed once. -/
def tabA {α : Type} (f : Fin n → Fin n → α) : Array (Array α) :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => f i j

/-- Entry `(i, j)` of a stored table (`d` outside it). -/
def look {α : Type} (d : α) (A : Array (Array α)) (i j : Fin n) : α := (A.getD i #[]).getD j d

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

/-- The lowest value of `c σ` for `σ` in `S`. -/
def termLo (c : Rat) (S : Interval Rat) : Rat := min (c * S.lo) (c * S.hi)

/-- The highest value of `c σ` for `σ` in `S`. -/
def termHi (c : Rat) (S : Interval Rat) : Rat := max (c * S.lo) (c * S.hi)

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

open ODECheck ODECoord ODEPath

variable {n : Nat}

/-- The slope table of the equations on a box (a missing range counts as `[0, 0]`; the checks
require every range to exist). Over `Rat`, the model's `slopeTab` (`slopeTabQ_eq`). -/
def slopeTabQ (fs : Fin n → Formula) (bx : Array (Interval Rat)) (i j : Fin n) : Interval Rat :=
  (Formula.slopeQ bx j (fs i)).getD ⟨0, 0⟩

/-- Low end of entry `(i, j)` of `Q S P`. Over `Rat`, the model's `prodLo` (`prodLoQ_eq`). -/
def prodLoQ (Q : Fin n → Fin n → Rat) (S : Fin n → Fin n → Interval Rat) (P : Fin n → Fin n → Rat)
    (i j : Fin n) : Rat :=
  (List.ofFn fun k => (List.ofFn fun l => termLo (Q i k * P l j) (S k l)).sum).sum

/-- High end of entry `(i, j)` of `Q S P`. Over `Rat`, the model's `prodHi` (`prodHiQ_eq`). -/
def prodHiQ (Q : Fin n → Fin n → Rat) (S : Fin n → Fin n → Interval Rat) (P : Fin n → Fin n → Rat)
    (i j : Fin n) : Rat :=
  (List.ofFn fun k => (List.ofFn fun l => termHi (Q i k * P l j) (S k l)).sum).sum

/-- How much values `i` and `j` push each other apart, from ranges `lo`, `hi` of a matrix: the
largest size of `A i j + A j i` (`0` for `j = i`). Over `Rat`, the model's `push` (`pushQ_eq`). -/
def pushQ (lo hi : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  if j = i then 0 else max (lo i j + lo j i).abs (hi i j + hi j i).abs

/-- How fast value `i` can move away: the high end of `A i i` plus half the pushes.
Over `Rat`, the model's `rateOf` (`rateOfQ_eq`). -/
def rateOfQ (lo hi : Fin n → Fin n → Rat) (i : Fin n) : Rat :=
  hi i i + ((List.ofFn fun j => pushQ lo hi i j).sum) / 2

/-- The box of a step: the path, widened in value `j` by `rowAbs P j · R` (a length `R` in the
new coordinates moves value `j` by at most that much).
Over `Rat`, the model's `boxM` (`boxMQ_eq`). -/
def boxMQ (P : Fin n → Fin n → Rat) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat) (R : Rat) : Array (Interval Rat) :=
  box n (fun j => lowQQ y0 ym yc y1 (rowAbsQ P j * R) j)
    (fun j => highQQ y0 ym yc y1 (rowAbsQ P j * R) j)
    ⟨a, b⟩ params

/-- The rate in the new coordinates: from the table `Q S P` of the slope table `S` on the box.
Over `Rat`, the model's `rateM` (`rateMQ_eq`). -/
def rateMQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (bx : Array (Interval Rat))
    (i : Fin n) :
    Rat :=
  rateOfQ (prodLoQ Q (slopeTabQ fs bx) P) (prodHiQ Q (slopeTabQ fs bx) P) i

/-- The rate check: every slope range exists and every `rateM` is at most `μ`.
Over `Rat`, the model's `RateOkM` (`RateOkMQ_eq`). -/
def RateOkMQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (bx : Array (Interval Rat))
    (μ : Rat) :
    Prop :=
  (∀ i j : Fin n, (Formula.slopeQ bx j (fs i)).isSome) ∧ ∀ i, rateMQ fs P Q bx i ≤ μ

/-- The rate check, computing the slope table and the table `Q S P` once each.
Over `Rat`, the model's `rateOkB` (`rateOkBQ_eq`). -/
def rateOkBQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (bx : Array (Interval Rat))
    (μ : Rat) :
    Bool :=
  let SA := tabA fun i j => Formula.slopeQ bx j (fs i)
  let St : Fin n → Fin n → Interval Rat := fun i j => (look none SA i j).getD ⟨0, 0⟩
  let LA := tabA (prodLoQ Q St P)
  let HA := tabA (prodHiQ Q St P)
  decide ((∀ i j : Fin n, (look none SA i j).isSome) ∧
    ∀ i, rateOfQ (n := n) (look 0 LA) (look 0 HA) i ≤ μ)

/-- The rate check decided with the tables of `rateOkBQ` (written by hand, proved with core
lemmas only). -/
instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (bx : Array (Interval Rat))
    (μ : Rat) : Decidable (RateOkMQ fs P Q bx μ) :=
  decidable_of_iff (rateOkBQ fs P Q bx μ = true) (by
    have e2 : ∀ {α : Type} (d : α) (f : Fin n → Fin n → α) (i j : Fin n),
        look d (tabA f) i j = f i j := by
      intros; simp [look, tabA, Array.getD]
    have e1 : ∀ (A : Fin n → Fin n → Rat), look 0 (tabA A) = A := fun A => by
      funext i j; exact e2 0 A i j
    simp only [rateOkBQ, e2, e1, decide_eq_true_eq, RateOkMQ, rateMQ]
    rfl)

/-- The largest `rateM` over the values, computed with the tables (`none` if a slope range is
missing); used by the checker to choose `μ`. Over `Rat`, the model's `rateMax` (`rateMaxQ_eq`). -/
def rateMaxQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (bx : Array (Interval Rat)) :
    Option Rat :=
  let SA := tabA fun i j => Formula.slopeQ bx j (fs i)
  if (List.finRange n).all fun i => (List.finRange n).all fun j => (look none SA i j).isSome then
    let St : Fin n → Fin n → Interval Rat := fun i j => (look none SA i j).getD ⟨0, 0⟩
    let LA := tabA (prodLoQ Q St P)
    let HA := tabA (prodHiQ Q St P)
    some ((List.finRange n).foldl (fun m i => max m (rateOfQ (n := n) (look 0 LA) (look 0 HA) i))
      (if h : 0 < n then rateOfQ (n := n) (look 0 LA) (look 0 HA) ⟨0, h⟩ else 0))
  else none

/-- Entry `i` of the defect in the new coordinates is at most `∑ₖ |Q i k| εₖ`, when the defect
of equation `k` is at most `εₖ`. Over `Rat`, the model's `defIn` (`defInQ_eq`). -/
def defInQ (Q : Fin n → Fin n → Rat) (εv : Fin n → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun k => (Q i k).abs * εv k).sum

/-- The checks of one step in new coordinates: start error `δ > 0` and end error `e` (as lengths in
the new coordinates); defect `εv k` of each equation `k`, and `η`, their length in the new
coordinates (by Pythagoras: `η² ≥ ∑ᵢ defIn²`); rate `K`; radius `R`.
Over `Rat`, the model's `StepOkM` (`StepOkMQ_eq`). -/
def StepOkMQ (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (d : Nat) (δ : Rat) (εv : Fin n → Rat)
        (η K R e : Rat) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ η ∧ (∀ k, DefectCutQ (defF fs a b y0 ym yc y1 k) n params (εv k) d a b) ∧
    (List.ofFn fun i => defInQ Q εv i ^ 2).sum ≤ η ^ 2 ∧
      RateOkMQ fs P Q (boxMQ P params a b y0 ym yc y1 R) K ∧
    gbUpQ δ K η (b - a) ≤ e ∧ δ < R ∧ e < R

/-- The matrix that turns old coordinates into new ones: `C = Q' P`.
Over `Rat`, the model's `change` (`changeQ_eq`). -/
def changeQ (P Q' : Fin n → Fin n → Rat) (r j : Fin n) : Rat :=
  (List.ofFn fun k => Q' r k * P k j).sum

/-- `Cᵀ C`: how `C` stretches lengths (`|C w|² = wᵀ (Cᵀ C) w`).
Over `Rat`, the model's `gram` (`gramQ_eq`). -/
def gramQ (C : Fin n → Fin n → Rat) (i j : Fin n) : Rat := (List.ofFn fun r => C r i * C r j).sum

/-- The check where the coordinates change, after a step: the error `f`, a length in the old
coordinates `(P, Q)`, becomes at most `e` in the new ones `(P', Q')`. One of three ways:
nothing changes and `f ≤ e`; or each state value is within `rowAbs P j · f` and Pythagoras in the
new coordinates gives at most `e`; or `C = Q' P` stretches lengths by at most the row bound of
`Cᵀ C` (good when the coordinates change only a little).
Over `Rat`, the model's `NodeOk` (`NodeOkQ_eq`). -/
def NodeOkQ (P Q P' Q' : Fin n → Fin n → Rat) (f e : Rat) : Prop :=
  (P' = P ∧ Q' = Q ∧ f ≤ e) ∨
    (0 ≤ e ∧ (List.ofFn fun r => defInQ Q' (fun j => rowAbsQ P j * f) r ^ 2).sum ≤ e ^ 2) ∨
    (0 ≤ e ∧ ∀ i, rateOfQ (gramQ (changeQ P Q')) (gramQ (changeQ P Q')) i * f ^ 2 ≤ e ^ 2)

/-- A trajectory checked in new coordinates with slope tables. Step `i` uses coordinates
`(P i, Q i)` with `P i · Q i = I`; it starts with error `E i` and ends with error `F i` (lengths in
its coordinates). The start error `δ` of the state becomes `allAbs (Q 0) · δ ≤ E 0`, and where the
coordinates change, `NodeOk` carries the error over.
Over `Rat`, the model's `TrajOkM` (`TrajOkMQ_eq`). -/
def TrajOkMQ (fs : Fin n → Formula) (P Q : Nat → Fin n → Fin n → Rat) (params : Array
    (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat)
        (E F : Nat → Rat)
    (Eps : Nat → Fin n → Rat)
    (Eta Ks : Nat → Rat) (R : Rat) : Prop :=
  allAbsQ (Q 0) * δ ≤ E 0 ∧
    ∀ i < N, IsInvQ (P i) (Q i) ∧
      StepOkMQ fs (P i) (Q i) params (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) (Dp i)
        (E i) (Eps i)
        (Eta i) (Ks i) R (F i) ∧
      (i + 1 < N → NodeOkQ (P i) (Q i) (P (i + 1)) (Q (i + 1)) (F i) (E (i + 1)))

/-- The limit check: on step `i`, value `j` widened by `rowAbs (P i) j · max (E i) (F i)` stays
within its limits (where given). Over `Rat`, the model's `LimitsOkM` (`LimitsOkMQ_eq`). -/
def LimitsOkMQ (P : Nat → Fin n → Fin n → Rat) (N : Nat) (Y M C : Nat → Fin n → Rat)
    (E F : Nat → Rat)
    (low high : Fin n → Option Rat) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowQQ (Y i) (M i) (C i) (Y (i + 1)) (rowAbsQ (P i) j * max (E i) (F i)) j) ∧
    (∀ u ∈ high j, highQQ (Y i) (M i) (C i) (Y (i + 1)) (rowAbsQ (P i) j * max (E i) (F i)) j ≤ u)

/-- Two tables are equal when their entries are (decided entry by entry, without Mathlib). -/
instance decEqTable {m k : Nat} : DecidableEq (Fin m → Fin k → Rat) := fun P Q =>
  decidable_of_iff (∀ i j, P i j = Q i j)
    ⟨fun h => funext fun i => funext fun j => h i j, fun h _ _ => h ▸ rfl⟩

instance (P Q P' Q' : Fin n → Fin n → Rat) (f e : Rat) : Decidable (NodeOkQ P Q P' Q' f e) := by
  unfold NodeOkQ; infer_instance

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (a b : Rat) (y0 ym yc y1 : Fin n → Rat) (d : Nat) (δ : Rat) (εv : Fin n → Rat)
    (η K R e : Rat) : Decidable (StepOkMQ fs P Q params a b y0 ym yc y1 d δ εv η K R e) := by
  unfold StepOkMQ; infer_instance

instance (fs : Fin n → Formula) (P Q : Nat → Fin n → Fin n → Rat) (params : Array (Interval Rat))
    (N : Nat) (T : Nat → Rat) (Y M C : Nat → Fin n → Rat) (Dp : Nat → Nat) (δ : Rat)
    (E F : Nat → Rat) (Eps : Nat → Fin n → Rat) (Eta Ks : Nat → Rat) (R : Rat) :
    Decidable (TrajOkMQ fs P Q params N T Y M C Dp δ E F Eps Eta Ks R) := by
  unfold TrajOkMQ; infer_instance

instance (P : Nat → Fin n → Fin n → Rat) (N : Nat) (Y M C : Nat → Fin n → Rat) (E F : Nat → Rat)
    (low high : Fin n → Option Rat) : Decidable (LimitsOkMQ P N Y M C E F low high) := by
  unfold LimitsOkMQ; infer_instance

end ODEMatrix

end Englib
