/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Feed-forward ReLU networks: bounds on the outputs over a box of inputs: definitions

The definitions of `Englib.Core.NeuralNet` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- An affine layer `x ↦ W x + b`: `W` as a list of rows, `b` its biases (one per row). -/
structure Layer where
  /-- The weights, one row per output. -/
  W : List (List Rat)
  /-- The biases, one per output. -/
  b : List Rat
  deriving Repr, Inhabited, DecidableEq

/-- The dot product of a row and an input (the shorter length is used). -/
def dot (w x : List Rat) : Rat := (List.zipWith (· * ·) w x).sum

/-- The affine map of a layer. -/
def affine (L : Layer) (x : List Rat) : List Rat :=
  List.zipWith (fun row bi => dot row x + bi) L.W L.b

/-- The rectified linear unit, componentwise. -/
def relu (x : List Rat) : List Rat := x.map (max 0)

/-- The output of the network: affine layers with `relu` between them, none after the last. -/
def eval : List Layer → List Rat → List Rat
  | [], x => x
  | [L], x => affine L x
  | L :: Ls, x => eval Ls (relu (affine L x))

/-- `x` lies in the box `[l, u]`: same lengths and `l ≤ x ≤ u` componentwise. -/
def InBox : List Rat → List Rat → List Rat → Prop
  | [], [], [] => True
  | l :: ls, u :: us, x :: xs => l ≤ x ∧ x ≤ u ∧ InBox ls us xs
  | _, _, _ => False

/-- `InBox` is decidable. -/
def decInBox : ∀ (l u x : List Rat), Decidable (InBox l u x)
  | [], [], [] => isTrue trivial
  | l :: ls, u :: us, x :: xs =>
    haveI := decInBox ls us xs
    inferInstanceAs (Decidable (l ≤ x ∧ x ≤ u ∧ InBox ls us xs))
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => isFalse id

instance (l u x : List Rat) : Decidable (InBox l u x) := decInBox l u x

/-- The least value of `w · x` over the box: `w l` where `w ≥ 0`, `w u` elsewhere. -/
def dotLo : List Rat → List Rat → List Rat → Rat
  | w :: ws, l :: ls, u :: us => (if 0 ≤ w then w * l else w * u) + dotLo ws ls us
  | _, _, _ => 0

/-- The greatest value of `w · x` over the box. -/
def dotHi : List Rat → List Rat → List Rat → Rat
  | w :: ws, l :: ls, u :: us => (if 0 ≤ w then w * u else w * l) + dotHi ws ls us
  | _, _, _ => 0

/-- Lower bounds of a layer's outputs over the box `[l, u]`. -/
def affLo (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun row bi => dotLo row l u + bi) L.W L.b

/-- Upper bounds of a layer's outputs over the box `[l, u]`. -/
def affHi (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun row bi => dotHi row l u + bi) L.W L.b

/-- Interval bound propagation through the network: lower and upper bounds of the outputs. -/
def bounds : List Layer → List Rat → List Rat → List Rat × List Rat
  | [], l, u => (l, u)
  | [L], l, u => (affLo L l u, affHi L l u)
  | L :: Ls, l, u => bounds Ls (relu (affLo L l u)) (relu (affHi L l u))

/-- The box `[a, b]` lies inside `[A, B]`: same lengths, `A ≤ a` and `b ≤ B` componentwise. -/
def Within : List Rat → List Rat → List Rat → List Rat → Prop
  | [], [], [], [] => True
  | a :: as, b :: bs, A :: As, B :: Bs => A ≤ a ∧ b ≤ B ∧ Within as bs As Bs
  | _, _, _, _ => False

/-- `Within` is decidable. -/
def decWithin : ∀ (a b A B : List Rat), Decidable (Within a b A B)
  | [], [], [], [] => isTrue trivial
  | a :: as, b :: bs, A :: As, B :: Bs =>
    haveI := decWithin as bs As Bs
    inferInstanceAs (Decidable (A ≤ a ∧ b ≤ B ∧ Within as bs As Bs))
  | [], [], [], _ :: _ | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _
  | _ :: _, _ :: _, [], _ | _ :: _, _ :: _, _ :: _, [] => isFalse id

instance (a b A B : List Rat) : Decidable (Within a b A B) := decWithin a b A B

/-- The interval `[l, u]` split into `k` equal parts. -/
def splitDim (l u : Rat) (k : Nat) : List (Rat × Rat) :=
  (List.range k).map fun i : Nat => (l + (u - l) * i / k, l + (u - l) * (i + 1) / k)

/-- The box `[l, u]` split into a grid: `ks[j]` equal parts along input `j`. -/
def cells : List Rat → List Rat → List Nat → List (List Rat × List Rat)
  | l :: ls, u :: us, k :: ks =>
    (splitDim l u k).flatMap fun p => (cells ls us ks).map fun c => (p.1 :: c.1, p.2 :: c.2)
  | _, _, _ => [([], [])]

end NeuralNet

end Englib
