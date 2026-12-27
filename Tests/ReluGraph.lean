/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.NeuralNet.ReluGraph

/-!
# Tests: proofs of dense ReLU networks checked as those of a graph

The quick check against the one of one bound at a time, with splits, slopes, several claims, input
constraints and broken proofs. Checked when `Tests` is built: `#guard` fails the build if its
Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.ReluGraph
open NeuralNet.Farkas (Query Extra PTree Back prep)

namespace Englib.Tests.ReluGraph

/-- Weights of any sign, some 0. -/
def row (n seed : Nat) : List Rat :=
  (List.range n).map fun j => (((j * 31 + seed * 17) * 7919 % 13 : Nat) - 6 : Rat) / 7

/-- A layer of `m` neurons on `n` inputs. -/
def layer (m n seed : Nat) : Layer :=
  ⟨(List.range m).map fun i => row n (seed + i), row m (seed + 50)⟩

/-- A network with two hidden layers. -/
def net : List Layer := [layer 5 3 1, layer 4 5 20, layer 2 4 40]

/-- `y_0 ≤ d` on a box. -/
def upTo (d : Rat) : Query := ⟨net, [-1, 0, -1 / 2], [1, 1 / 3, 1 / 2], [1, 0], d⟩

/-- Narrower ranges, a split on neuron 1 of the first layer and one on an input. -/
def tree (b : Back := {}) (bs : List Back := []) : PTree :=
  .split (1, 1) 0 (.ranges (.back (b :: bs))) (.ranges (.split (0, 0) (1 / 5)
    (.back (b :: bs)) (.back (b :: bs))))

/-- The outputs at some inputs of the box. -/
def outs : List (List Rat × List Rat) :=
  (List.range 5).flatMap fun i => (List.range 5).flatMap fun j => (List.range 5).map fun k =>
    let x : List Rat := [-1 + (i : Rat) / 2, (j : Rat) / 12, -1 / 2 + (k : Rat) / 4]
    (x, eval net x)

/-- The greatest first output found. -/
def top : Rat := outs.foldl (fun m p => max m (p.2.getD 0 0)) (-100)

/-- Both checks accept, or both refuse, for bounds away from the one where they change. -/
def same (X : Extra) (t : PTree) (ds : List Rat) : Bool :=
  ds.all fun d => quick (upTo d) X t == Farkas.check (prep (upTo d) X) t

/-- Bounds around the greatest output. -/
def around : List Rat := (List.range 40).map fun i => top - 1 / 3 + (i : Rat) * (3 / 17)

-- The two checks agree, neither accepts a bound below an output, and both accept some.
#guard same {} tree around && same {} (.back [{}]) around
#guard around.all fun d => !quick (upTo d) {} tree || decide (top ≤ d)
#guard around.any fun d => quick (upTo d) {} tree
-- Slopes given by the certificate, good or bad.
#guard same {} (tree { slopes := #[[(0, 1 / 3), (4, -2)], [(1, 1 / 2)]] }) around
-- A further claim, and one that is false.
#guard same { more := [([0, 1], 40)] } (tree {} [{}]) around
#guard !quick (upTo 40) { more := [([1, 0], top - 1 / 100)] } (tree {} [{}])
-- At least one of two claims, one of them on the inputs, under an input constraint.
/-- `x_0 + x_1 ≤ 1/2`, and one of `y_0 ≤ d` and `x_1 + y_1 < 3`. -/
def some_ (d : Rat) : Extra :=
  { A := [[1, 1, 0]], b := [1 / 2],
    any := [⟨[], [1, 0], d, false⟩, ⟨[0, 1], [0, 1], 3, true⟩] }
#guard [[1, 0], [1 / 2, 1 / 2], [0, 1], [1, -1]].all fun w => [[], [0], [1 / 2], [-1]].all fun c =>
  around.all fun d =>
    let q := quick (upTo 0) (some_ d) (tree { any := w, con := c })
    -- the quick check may accept a little more, and what it accepts is true
    (q || !Farkas.check (prep (upTo 0) (some_ d)) (tree { any := w, con := c })) &&
      (!q || outs.all fun p => decide (1 / 2 < p.1.getD 0 0 + p.1.getD 1 0) ||
        decide (p.2.getD 0 0 ≤ d) || decide (p.1.getD 1 0 + p.2.getD 1 0 < 3))
#guard around.any fun d => quick (upTo 0) (some_ d) (tree { any := [1, 0], con := [1 / 2] })
-- What the quick check does not take: multipliers of facts, constraints with other claims.
#guard !quick (upTo 40) {} (.leaf []) && !quick (upTo 40) { A := [[1]], b := [1] } tree
#guard check (upTo 40) { A := [[1]], b := [1] } tree
#guard !quick ⟨[], [0], [1], [1], 5⟩ {} (.back [{}])

/- The graph computes the network, and nothing is refused for the speed. -/
example (x : List ℚ) : gEval (opsFrom 0 net) (GraphProof.castA x.toArray) =
    GraphProof.castA (eval net x).toArray := opsFrom_eval (by simp [net]) x
example {Q : Query} {X : Extra} {t : PTree} (h : Farkas.check (prep Q X) t = true) :
    check Q X t = true := check_of_check h

end Englib.Tests.ReluGraph
