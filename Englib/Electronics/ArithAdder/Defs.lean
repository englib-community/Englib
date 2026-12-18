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

/-! ### Adder claims -/

/-- An adder claim (untrusted until checked). -/
structure AdderClaim where
  /-- The first word, least significant bit first. -/
  a : List Nat
  /-- The second word (as long as `a`). -/
  b : List Nat
  /-- The carry in, if any. -/
  cin : Option Nat
  /-- The sum (as long as `a`). -/
  s : List Nat
  /-- The carry out, if any. -/
  cout : Option Nat
  /-- The gates (indices) between the inputs and the outputs, in an order where each reads
  only the inputs and earlier gates of the list. -/
  cone : List Nat
  /-- The multiple of the relation subtracted from the polynomial. -/
  scale : Int
  /-- The LRAT proof that the cone and `rca` give the same outputs. -/
  proof : Array Std.Tactic.BVDecide.LRAT.IntAction
  deriving Inhabited

/-- The inputs of the claim's cone: `a`, then `b`, then the carry in. -/
def AdderClaim.leaves (cl : AdderClaim) : List Nat := cl.a ++ cl.b ++ cl.cin.toList

/-- The nets of the copy, in the original netlist: the inputs, then the cone gates' nets. -/
def AdderClaim.map (C : Circuit) (cl : AdderClaim) : List Nat :=
  cl.leaves ++ cl.cone.map (C.base + ·)

/-- The outputs of the claim: the sum, then the carry out. -/
def AdderClaim.outs (cl : AdderClaim) : List Nat := cl.s ++ cl.cout.toList

/-- The cone as a netlist of its own: its nets are renamed by their place in `map`. -/
def coneCircuit (C : Circuit) (cl : AdderClaim) : Circuit where
  nIn := cl.leaves.length
  nFF := 0
  gates := cl.cone.map fun k =>
    let g := C.gates.getD k default
    (g.1, g.2.map (cl.map C).idxOf)
  ffD := []
  outs := cl.outs.map (cl.map C).idxOf

/-- **The copy is faithful**: each copied gate exists in the netlist, and reads (through `map`)
the nets the original reads; the outputs are those of the claim. -/
def copyOk (C : Circuit) (cl : AdderClaim) : Bool :=
  let L := coneCircuit C cl
  let m := cl.map C
  (List.range cl.cone.length).all (fun j =>
    decide (cl.cone.getD j 0 < C.gates.length) &&
      ((L.gates.getD j default).2.map (m.getD · 0) ==
        (C.gates.getD (cl.cone.getD j 0) default).2)) &&
  (L.outs.map (m.getD · 0) == cl.outs)

/-- The relation of the claim, as a polynomial:
`s + 2^n · carry out − a − b − carry in`. -/
def AdderClaim.poly (cl : AdderClaim) : Poly :=
  psub (padd (upoly cl.s) (match cl.cout with
      | some c => pscale (2 ^ cl.s.length) (pvar c)
      | none => []))
    (padd (padd (upoly cl.a) (upoly cl.b)) (match cl.cin with
      | some c => pvar c
      | none => []))

/-- **The check of a claim**: the words have the same length `n > 0`; the copy is faithful;
`rca` passes its check; the copy and `rca` give the same outputs (LRAT proof); and, without a
carry out, `M` divides `scale · 2^n` (so that the relation, which then holds only modulo `2^n`,
may be used modulo `M`). -/
def adderOk (C : Circuit) (M : Nat) (cl : AdderClaim) : Bool :=
  let n := cl.s.length
  (cl.a.length == n) && (cl.b.length == n) && copyOk C cl &&
    rcaOk n cl.cin.isSome cl.cout.isSome &&
    equivOk (coneCircuit C cl) (rca n cl.cin.isSome cl.cout.isSome) cl.proof &&
    (cl.cout.isSome || decide ((M : Int) ∣ cl.scale * 2 ^ n))

/-- A step of `arithOk2`: a step of `arithOk`, or an adder claim. -/
inductive Step2
  /-- A net replaced by its gate or its rule (as in `arithOk`). -/
  | base (s : Nat × Option Rule)
  /-- Subtract `scale` times the relation of an adder claim. -/
  | adder (cl : AdderClaim)
  deriving Inhabited

/-- One step of `arithOk2`. -/
def step2 (C : Circuit) (ga : Array (Op × List Nat)) (r : Poly) : Step2 → Poly
  | .base s => step C ga r s
  | .adder cl => psub r (pscale cl.scale cl.poly)

/-- The check of a step's own data. -/
def step2Ok (C : Circuit) (M : Nat) : Step2 → Bool
  | .base s => match s.2 with
    | some rule => ruleOk C.gates.toArray C.base rule
    | none => true
  | .adder cl => adderOk C M cl

/-- **The check**: as `arithOk`, with adder claims among the steps (each passing
`adderOk`). -/
def arithOk2 (C : Circuit) (lhs rhs : List Term) (M : Nat) (steps : List Step2) : Bool :=
  let ga := C.gates.toArray
  steps.all (step2Ok C M) &&
  (reduce C (pmod M (steps.foldl (step2 C ga) (specPoly lhs rhs)))).all fun t =>
    decide ((M : Int) ∣ t.1)

end Arith

end Netlist

end Englib
