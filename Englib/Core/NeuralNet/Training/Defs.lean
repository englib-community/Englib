/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# One training step of a ReLU network: definitions

The definitions of `Englib.Core.NeuralNet.Training` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib. They are written for any type of numbers:
the checker runs them on fractions, the theorems read them on real numbers.
-/

@[expose] public section

namespace Englib.Training

variable {α : Type} [Zero α] [Add α] [Sub α] [Mul α] [LT α] [DecidableLT α]

/-- A neuron: its weights and its bias. -/
abbrev Neuron (α : Type) := List α × α

/-- A layer: its neurons. -/
abbrev Layer (α : Type) := List (Neuron α)

/-- A network: its layers, with `max 0` between them and not after the last one. -/
abbrev Net (α : Type) := List (Layer α)

/-- The sum of a list. -/
def total (l : List α) : α := l.foldr (· + ·) 0

/-- The scalar product. -/
def dot (a b : List α) : α := total (List.zipWith (· * ·) a b)

/-- `max 0`. -/
def relu (z : α) : α := if 0 < z then z else 0

/-- What the neurons of a layer compute before `max 0`. -/
def pre (L : Layer α) (x : List α) : List α := L.map fun r => dot r.1 x + r.2

/-- The outputs of the network. -/
def forward : Net α → List α → List α
  | [], x => x
  | [L], x => pre L x
  | L :: M :: rest, x => forward (M :: rest) ((pre L x).map relu)

/-- The transposed layer applied to `d`: one number for each of the `n` inputs. -/
def back (n : Nat) : Layer α → List α → List α
  | r :: L, d :: ds => List.zipWith (· + ·) (r.1.map (d * ·)) (back n L ds)
  | _, _ => List.replicate n 0

/-- The derivatives by the weights and biases of a layer, `d` being those by what its neurons
compute. -/
def layerGrad (x : List α) (L : Layer α) (d : List α) : Layer α :=
  List.zipWith (fun _ di => (x.map (di * ·), di)) L d

/-- **Backpropagation** of the loss `½ Σ (output − target)²` of one example: the derivatives by
every weight and bias, and by the inputs. At a neuron computing exactly 0, `max 0` is given the
derivative 0. -/
def grad : Net α → List α → List α → Net α × List α
  | [], x, t => ([], List.zipWith (· - ·) x t)
  | [L], x, t =>
    let d := List.zipWith (· - ·) (pre L x) t
    ([layerGrad x L d], back x.length L d)
  | L :: M :: rest, x, t =>
    let z := pre L x
    let g := grad (M :: rest) (z.map relu) t
    let d := List.zipWith (fun zi di => if 0 < zi then di else 0) z g.2
    (layerGrad x L d :: g.1, back x.length L d)

/-- Add two networks of the same shape. -/
def addNet (a b : Net α) : Net α :=
  List.zipWith (List.zipWith fun r s => (List.zipWith (· + ·) r.1 s.1, r.2 + s.2)) a b

/-- Apply `f` to two networks of the same shape, number by number. -/
def zipNet (f : α → α → α) (a b : Net α) : Net α :=
  List.zipWith (List.zipWith fun r s => (List.zipWith f r.1 s.1, f r.2 s.2)) a b

/-- The network with every number 0. -/
def zeroNet (a : Net α) : Net α := a.map (List.map fun r => (r.1.map fun _ => 0, 0))

/-- The sum of the derivatives over the examples of a batch. -/
def gradSum (net : Net α) (batch : List (List α × List α)) : Net α :=
  batch.foldr (fun e s => addNet (grad net e.1 e.2).1 s) (zeroNet net)

/-- The number of neurons of hidden layers that compute exactly 0 on the input: there the loss
may have no derivative. -/
def kinks [DecidableEq α] : Net α → List α → Nat
  | L :: M :: rest, x =>
    let z := pre L x
    (z.filter fun zi => decide (zi = 0)).length + kinks (M :: rest) (z.map relu)
  | _, _ => 0

/-- Every neuron has one weight for each output of the layer before. -/
def shaped : Nat → Net α → Bool
  | _, [] => true
  | n, L :: rest => L.all (fun r => r.1.length == n) && shaped L.length rest

/-- The exact update of stochastic gradient descent with momentum and weight decay, over `n`
examples: `v' = momentum · v + g / n + decay · w`. -/
def velocityNext (momentum decay n : Rat) (v g w : Net Rat) : Net Rat :=
  zipNet (· + ·) (zipNet (fun a b => momentum * a + b / n) v g) (zipNet (fun _ b => decay * b) g w)

/-- `w' = w − rate · v'`. -/
def weightsNext (rate : Rat) (w v : Net Rat) : Net Rat := zipNet (fun a b => a - rate * b) w v

/-- Two numbers differ by at most `tol`. -/
def near (tol a b : Rat) : Bool := decide (a - b ≤ tol) && decide (b - a ≤ tol)

/-- Two lists of the same length, element by element. -/
def all2 {β : Type} (p : β → β → Bool) : List β → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-- Two networks of the same shape whose numbers differ by at most `tol`. -/
def nearNet (tol : Rat) (a b : Net Rat) : Bool :=
  all2 (all2 fun r s => all2 (near tol) r.1 s.1 && near tol r.2 s.2) a b

end Englib.Training
