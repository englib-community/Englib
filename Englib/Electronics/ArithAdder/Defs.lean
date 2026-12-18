/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Arithmetic.Defs
public import Englib.Electronics.Equivalence.Defs

/-!
# Fast adders inside arithmetic circuits: definitions

The definitions of `Englib.Electronics.ArithAdder` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

namespace Circuit

/-- One step of `fill`: add the value of the next gate. -/
def fillStep (a : Array Bool) (g : Op × List Nat) : Array Bool :=
  a.push (g.1.eval (g.2.map fun j => a.getD j false))

end Circuit

namespace Arith

/-- A ripple-carry adder of `n` bits. Inputs: `a` (nets `0 … n−1`), `b` (`n … 2n−1`) and, with
`cin`, a carry in (net `2n`); without it, net `2n` is a gate giving 0. Bit `i` has five gates
from net `2n + 1 + 5i`: `x = a xor b`, `s = x xor c`, `g = a and b`, `h = x and c`,
`c' = g or h`. Outputs: the sums, then the last carry when `cout`. -/
def rca (n : Nat) (cin cout : Bool) : Circuit where
  nIn := 2 * n + (if cin then 1 else 0)
  nFF := 0
  gates := (if cin then [] else [(.zero, [])]) ++ (List.range n).flatMap fun i =>
    let o := 2 * n + 1 + 5 * i
    let c := if i = 0 then 2 * n else 2 * n + 5 * i
    [(.xor, [i, n + i]), (.xor, [o, c]), (.and, [i, n + i]), (.and, [o, c]), (.or, [o + 2, o + 3])]
  ffD := []
  outs := (List.range n).map (fun i => 2 * n + 2 + 5 * i) ++ (if cout then [7 * n] else [])

/-- The carry into bit `i` of `rca` (for `i = n`: the carry out). -/
def rcaCarry (n i : Nat) : Nat := if i = 0 then 2 * n else 2 * n + 5 * i

/-- The rules of `rca`, one per bit, from the top bit down: `sᵢ = aᵢ + bᵢ + cᵢ − 2 cᵢ₊₁`. -/
def rcaSteps (n : Nat) (cin : Bool) : List (Nat × Option Rule) :=
  let base := 2 * n + (if cin then 1 else 0)
  ((List.range n).reverse).map fun i =>
    let o := 2 * n + 1 + 5 * i
    (o + 1, some { net := o + 1
                   poly := pnorm [(1, [i]), (1, [n + i]), (1, [rcaCarry n i]),
                     (-2, [rcaCarry n (i + 1)])]
                   leaves := [i, n + i, rcaCarry n i]
                   cone := [o - base, o + 1 - base, o + 2 - base, o + 3 - base, o + 4 - base] })

/-- The formula of `rca`: `s + 2^n · carry out = a + b + carry in` (net `2n` is 0 without a
carry in). -/
def rcaLhs (n : Nat) : List Term :=
  [⟨1, [⟨(List.range n).map fun i => 2 * n + 2 + 5 * i, false⟩]⟩, ⟨2 ^ n, [⟨[7 * n], false⟩]⟩]

/-- The right side of the formula of `rca`. -/
def rcaRhs (n : Nat) : List Term :=
  [⟨1, [⟨List.range n, false⟩]⟩, ⟨1, [⟨(List.range n).map (n + ·), false⟩]⟩,
    ⟨1, [⟨[2 * n], false⟩]⟩]

/-- **The check of `rca`**: well formed, and it adds (by algebra). It is run each time; it
passes for every `n` we tried, and when it does not, claims with that `n` are refused. -/
def rcaOk (n : Nat) (cin cout : Bool) : Bool :=
  (rca n cin cout).orderedB && 0 < n && arithOk (rca n cin cout) (rcaLhs n) (rcaRhs n) 0
    (rcaSteps n cin)

end Arith

end Netlist

end Englib
