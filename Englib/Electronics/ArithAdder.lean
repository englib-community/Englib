/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Arithmetic
public import Englib.Electronics.Equivalence

/-!
# Fast adders inside arithmetic circuits

Synthesis tools build the last adder of a multiplier as a fast adder (carry look-ahead or a
parallel prefix). Backward rewriting (`Englib.Electronics.Arithmetic`) cannot get through such
an adder: its polynomials grow without end. The state-of-the-art way out (as in the AMulet
tools) is to replace the fast adder by a ripple-carry adder, which algebra handles easily.

Here the replacement is proved. An *adder claim* names, inside the netlist, two words `a` and
`b` of `n` bits, an optional carry in, the sum word `s` and an optional carry out, and the
gates in between (the *cone*). The check:

* copies the cone into a small netlist of its own, and checks gate by gate that the copy reads
  the same nets as the original;
* builds a ripple-carry adder with the same inputs, and checks by algebra that it adds;
* checks an LRAT proof (from a SAT solver) that the copy and the ripple-carry adder give the
  same outputs for every input.

Then `s + 2^n · carry out = a + b + carry in` holds on the netlist. Without a carry out, it
holds modulo `2^n`. The arithmetic check may then subtract a multiple of this relation from its
polynomial, in one step, instead of rewriting the adder gate by gate.

## Main definitions

* `Netlist.Circuit.exists_consistent`: every well formed netlist has values on its nets.
* `Netlist.Arith.rca`, `Netlist.Arith.rcaOk`: the reference ripple-carry adder and its check.
* `Netlist.Arith.AdderClaim`, `Netlist.Arith.adderOk`: the claim and its check.
* `Netlist.Arith.arithOk2`: the arithmetic check with adder claims among its steps.

## Main statements

* `Netlist.Arith.adder_sound`: **a claim that passes its check holds** on the netlist.
* `Netlist.Arith.arith2_sound`: a netlist that passes `arithOk2` computes the formula.

## Tags

multiplier verification, final stage adder, carry look-ahead, SAT, LRAT, algebraic verification

## Summary

- Contents: fast adders inside arithmetic circuits
- Results: **a group of gates claimed to be an adder adds** (`s + 2^n · cout = a + b + cin`), by a
  checked SAT proof against a ripple-carry adder that is itself proved by algebra; then multipliers
  with a carry look-ahead or prefix final adder are proved

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

/-! ### Every well formed netlist has values on its nets -/

namespace Circuit

/-- One step of `fill`: add the value of the next gate. -/
def fillStep (a : Array Bool) (g : Op × List ℕ) : Array Bool :=
  a.push (g.1.eval (g.2.map fun j => a.getD j false))

/-- Filling gate by gate keeps the earlier values and gives each gate its value, when each gate
reads only nets before it. -/
theorem fill_facts : ∀ (gs : List (Op × List ℕ)) (a : Array Bool),
    (∀ k < gs.length, ∀ i ∈ (gs.getD k default).2, i < a.size + k) →
    (gs.foldl fillStep a).size = a.size + gs.length ∧
    (∀ j < a.size, (gs.foldl fillStep a).getD j false = a.getD j false) ∧
    ∀ k < gs.length, (gs.foldl fillStep a).getD (a.size + k) false =
      (gs.getD k default).1.eval ((gs.getD k default).2.map ((gs.foldl fillStep a).getD · false))
  | [], a, _ => ⟨by simp, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | g :: gs, a, h => by
    have h' : ∀ k < gs.length, ∀ i ∈ (gs.getD k default).2, i < (fillStep a g).size + k := by
      intro k hk i hi
      have := h (k + 1) (by simp; omega) i (by simpa using hi)
      simp [fillStep]; omega
    obtain ⟨hs, hkeep, hval⟩ := fill_facts gs (fillStep a g) h'
    have hsz : (fillStep a g).size = a.size + 1 := by simp [fillStep]
    have hkeep' : ∀ j < a.size, (gs.foldl fillStep (fillStep a g)).getD j false =
        a.getD j false := by
      intro j hj
      rw [hkeep j (by omega)]
      simp [fillStep, Array.getD, Array.getElem_push, hj, show j < a.size + 1 by omega]
    refine ⟨by rw [List.foldl_cons, hs, hsz]; simp; omega, hkeep', ?_⟩
    intro k hk
    rw [List.foldl_cons]
    cases k with
    | zero =>
      have hp : (fillStep a g).getD a.size false = g.1.eval (g.2.map (a.getD · false)) := by
        simp [fillStep, Array.getD]
      simp only [Nat.add_zero, List.getD_cons_zero]
      rw [hkeep a.size (by omega), hp]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi' := h 0 (by simp) i (by simpa using hi)
      exact (hkeep' i (by omega)).symm
    | succ k =>
      rw [show a.size + (k + 1) = (fillStep a g).size + k by omega, hval k (by simpa using hk)]
      simp

/-- **Every well formed netlist has values on its nets** that obey the inputs, the state and
every gate. -/
theorem exists_consistent {C : Circuit} (h : C.orderedB = true) (x st : ℕ → Bool) :
    ∃ w, C.Consistent x st w := by
  set a0 : Array Bool := ((List.range C.nIn).map x ++ (List.range C.nFF).map st).toArray
  have ha0 : a0.size = C.base := by simp [a0, base]
  have hord : ∀ k < C.gates.length, ∀ i ∈ (C.gates.getD k default).2, i < a0.size + k := by
    intro k hk i hi; rw [ha0]; exact reads_lt h hk hi
  obtain ⟨_, hkeep, hval⟩ := fill_facts C.gates a0 hord
  refine ⟨fun i => (C.gates.foldl fillStep a0).getD i false, ?_, ?_, ?_⟩
  · intro i hi
    simp only
    rw [hkeep i (by rw [ha0]; unfold base; omega)]
    simp [a0, Array.getD, hi, show i < C.nIn + C.nFF by omega]
  · intro j hj
    simp only
    rw [hkeep _ (by rw [ha0]; unfold base; omega)]
    simp [a0, Array.getD, hj]
  · intro k hk
    simp only
    rw [← ha0, hval k hk]

end Circuit

namespace Arith

/-! ### The reference ripple-carry adder -/

/-- A ripple-carry adder of `n` bits. Inputs: `a` (nets `0 … n−1`), `b` (`n … 2n−1`) and, with
`cin`, a carry in (net `2n`); without it, net `2n` is a gate giving 0. Bit `i` has five gates
from net `2n + 1 + 5i`: `x = a xor b`, `s = x xor c`, `g = a and b`, `h = x and c`,
`c' = g or h`. Outputs: the sums, then the last carry when `cout`. -/
def rca (n : ℕ) (cin cout : Bool) : Circuit where
  nIn := 2 * n + (if cin then 1 else 0)
  nFF := 0
  gates := (if cin then [] else [(.zero, [])]) ++ (List.range n).flatMap fun i =>
    let o := 2 * n + 1 + 5 * i
    let c := if i = 0 then 2 * n else 2 * n + 5 * i
    [(.xor, [i, n + i]), (.xor, [o, c]), (.and, [i, n + i]), (.and, [o, c]), (.or, [o + 2, o + 3])]
  ffD := []
  outs := (List.range n).map (fun i => 2 * n + 2 + 5 * i) ++ (if cout then [7 * n] else [])

/-- The carry into bit `i` of `rca` (for `i = n`: the carry out). -/
def rcaCarry (n i : ℕ) : ℕ := if i = 0 then 2 * n else 2 * n + 5 * i

/-- The rules of `rca`, one per bit, from the top bit down: `sᵢ = aᵢ + bᵢ + cᵢ − 2 cᵢ₊₁`. -/
def rcaSteps (n : ℕ) (cin : Bool) : List (ℕ × Option Rule) :=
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
def rcaLhs (n : ℕ) : List Term :=
  [⟨1, [⟨(List.range n).map fun i => 2 * n + 2 + 5 * i, false⟩]⟩, ⟨2 ^ n, [⟨[7 * n], false⟩]⟩]

/-- The right side of the formula of `rca`. -/
def rcaRhs (n : ℕ) : List Term :=
  [⟨1, [⟨List.range n, false⟩]⟩, ⟨1, [⟨(List.range n).map (n + ·), false⟩]⟩,
    ⟨1, [⟨[2 * n], false⟩]⟩]

/-- **The check of `rca`**: well formed, and it adds (by algebra). It is run each time; it
passes for every `n` we tried, and when it does not, claims with that `n` are refused. -/
def rcaOk (n : ℕ) (cin cout : Bool) : Bool :=
  (rca n cin cout).orderedB && 0 < n && arithOk (rca n cin cout) (rcaLhs n) (rcaRhs n) 0
    (rcaSteps n cin)

/-- The unsigned value depends only on the values of the bits. -/
theorem uval_congr {w v : ℕ → Bool} :
    ∀ {l m : List ℕ}, l.map w = m.map v → uval w l = uval v m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, y :: m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [uval, h.1, uval_congr h.2]

/-- **`rca` adds**: on net values that obey its gates,
`s + 2^n · carry out = a + b + carry in`. -/
theorem rca_adds {n : ℕ} {cin cout : Bool} (h : rcaOk n cin cout = true) {x st w : ℕ → Bool}
    (hw : (rca n cin cout).Consistent x st w) :
    uval w ((List.range n).map fun i => 2 * n + 2 + 5 * i) + 2 ^ n * bv (w (7 * n)) =
      uval w (List.range n) + uval w ((List.range n).map (n + ·)) + bv (w (2 * n)) := by
  simp only [rcaOk, Bool.and_eq_true] at h
  have := arith_sound h.2 hw
  simp only [rcaLhs, rcaRhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_zero, zero_dvd_iff] at this
  simp [Term.val, Word.val, uval] at this
  linarith

/-! ### Adder claims -/

/-- An adder claim (untrusted until checked). -/
structure AdderClaim where
  /-- The first word, least significant bit first. -/
  a : List ℕ
  /-- The second word (as long as `a`). -/
  b : List ℕ
  /-- The carry in, if any. -/
  cin : Option ℕ
  /-- The sum (as long as `a`). -/
  s : List ℕ
  /-- The carry out, if any. -/
  cout : Option ℕ
  /-- The gates (indices) between the inputs and the outputs, in an order where each reads
  only the inputs and earlier gates of the list. -/
  cone : List ℕ
  /-- The multiple of the relation subtracted from the polynomial. -/
  scale : ℤ
  /-- The LRAT proof that the cone and `rca` give the same outputs. -/
  proof : Array Std.Tactic.BVDecide.LRAT.IntAction
  deriving Inhabited

/-- The inputs of the claim's cone: `a`, then `b`, then the carry in. -/
def AdderClaim.leaves (cl : AdderClaim) : List ℕ := cl.a ++ cl.b ++ cl.cin.toList

/-- The nets of the copy, in the original netlist: the inputs, then the cone gates' nets. -/
def AdderClaim.map (C : Circuit) (cl : AdderClaim) : List ℕ :=
  cl.leaves ++ cl.cone.map (C.base + ·)

/-- The outputs of the claim: the sum, then the carry out. -/
def AdderClaim.outs (cl : AdderClaim) : List ℕ := cl.s ++ cl.cout.toList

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
def adderOk (C : Circuit) (M : ℕ) (cl : AdderClaim) : Bool :=
  let n := cl.s.length
  (cl.a.length == n) && (cl.b.length == n) && copyOk C cl &&
    rcaOk n cl.cin.isSome cl.cout.isSome &&
    equivOk (coneCircuit C cl) (rca n cl.cin.isSome cl.cout.isSome) cl.proof &&
    (cl.cout.isSome || decide ((M : ℤ) ∣ cl.scale * 2 ^ n))

/-- The copy obeys its gates, with the values of the original nets. -/
theorem copy_consistent {C : Circuit} {cl : AdderClaim} (h : copyOk C cl = true)
    {x st w : ℕ → Bool} (hw : C.Consistent x st w) :
    (coneCircuit C cl).Consistent (fun i => w ((cl.map C).getD i 0)) (fun _ => false)
      (fun i => w ((cl.map C).getD i 0)) := by
  simp only [copyOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨hg, -⟩ := h
  refine ⟨fun _ _ => rfl, fun j hj => by simp [coneCircuit] at hj, fun k hk => ?_⟩
  have hk' : k < cl.cone.length := by simpa [coneCircuit] using hk
  obtain ⟨hlt, hrd⟩ := hg k hk'
  have hbase : (coneCircuit C cl).base + k = cl.leaves.length + k := by
    simp [coneCircuit, Circuit.base]
  have hmap : (cl.map C).getD (cl.leaves.length + k) 0 = C.base + cl.cone.getD k 0 := by
    simp [AdderClaim.map, List.getD_eq_getElem?_getD, hk']
  have hgate : (coneCircuit C cl).gates.getD k default =
      ((C.gates.getD (cl.cone.getD k 0) default).1,
        (C.gates.getD (cl.cone.getD k 0) default).2.map (cl.map C).idxOf) := by
    simp [coneCircuit, List.getD_eq_getElem?_getD, hk']
  rw [hbase]
  change w ((cl.map C).getD (cl.leaves.length + k) 0) =
    ((coneCircuit C cl).gates.getD k default).1.eval
      (((coneCircuit C cl).gates.getD k default).2.map fun i => w ((cl.map C).getD i 0))
  rw [hmap, hw.2.2 _ hlt, hgate]
  congr 1
  rw [hgate] at hrd
  simp only at hrd
  conv_lhs => rw [← hrd]
  simp [List.map_map, Function.comp_def]

/-- `poly` of a claim has the value `s + 2^n · carry out − a − b − carry in`. -/
theorem pval_claim_poly (cl : AdderClaim) (w : ℕ → Bool) :
    pval w cl.poly = uval w cl.s + (match cl.cout with
        | some c => 2 ^ cl.s.length * bv (w c)
        | none => 0) -
      (uval w cl.a + uval w cl.b + (match cl.cin with
        | some c => bv (w c)
        | none => 0)) := by
  unfold AdderClaim.poly
  rw [pval_psub, pval_padd, pval_padd, pval_padd, pval_upoly, pval_upoly, pval_upoly]
  congr 1
  · congr 1; split <;> simp
  · congr 1; split <;> simp

/-- **A claim that passes its check holds**: on net values that obey every gate,
`s + 2^n · carry out − a − b − carry in` is 0 when the claim has a carry out, and a multiple of
`2^n` without one. -/
theorem adder_sound {C : Circuit} {M : ℕ} {cl : AdderClaim} (h : adderOk C M cl = true)
    {x st w : ℕ → Bool} (hw : C.Consistent x st w) :
    (cl.cout.isSome → pval w cl.poly = 0) ∧ (2 ^ cl.s.length : ℤ) ∣ pval w cl.poly := by
  simp only [adderOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hcopy⟩, hrca⟩, heq⟩, -⟩ := h
  set n := cl.s.length
  set R := rca n cl.cin.isSome cl.cout.isSome
  set L := coneCircuit C cl
  set wL : ℕ → Bool := fun i => w ((cl.map C).getD i 0)
  have hL := copy_consistent hcopy hw
  have hRo : R.orderedB = true := by
    simp only [rcaOk, Bool.and_eq_true] at hrca; exact hrca.1.1
  obtain ⟨wR, hR⟩ := Circuit.exists_consistent hRo wL (fun _ => false)
  have hsame := equivalent heq hL hR
  have hadd := rca_adds hrca hR
  -- The inputs of `rca` carry the values of `a`, `b` and the carry in.
  have hlen : cl.leaves.length = 2 * n + (if cl.cin.isSome then 1 else 0) := by
    cases hc : cl.cin <;> simp [AdderClaim.leaves, ha, hb, hc] <;> omega
  have hRin : R.nIn = cl.leaves.length := by rw [hlen]; rfl
  have hin : ∀ i < R.nIn, wR i = w (cl.leaves.getD i 0) := by
    intro i hi
    rw [hR.1 i hi]
    change w ((cl.leaves ++ cl.cone.map (C.base + ·)).getD i 0) = _
    rw [hRin] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hA : uval wR (List.range n) = uval w cl.a := by
    apply uval_congr
    rw [List.ext_getElem_iff]
    refine ⟨by simp [ha], fun i h1 h2 => ?_⟩
    have hi1 : i < n := by simpa using h1
    have hi2 : i < cl.a.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hin i (by rw [hRin, hlen]; omega)]
    simp only [AdderClaim.leaves, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]
  have hB : uval wR ((List.range n).map (n + ·)) = uval w cl.b := by
    apply uval_congr
    rw [List.ext_getElem_iff]
    refine ⟨by simp [hb], fun i h1 h2 => ?_⟩
    have hi1 : i < n := by simpa using h1
    have hi2 : i < cl.b.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hin (n + i) (by rw [hRin, hlen]; omega)]
    simp only [AdderClaim.leaves, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), show n + i - cl.a.length = i by omega,
      List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]
  have hC : bv (wR (2 * n)) = (match cl.cin with
      | some c => bv (w c)
      | none => 0) := by
    cases hc : cl.cin with
    | none =>
      have h0 := hR.2.2 0 (by simp [R, rca, hc])
      simp only [R, rca, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Circuit.base, List.singleton_append, List.getD_cons_zero, Nat.add_zero] at h0
      simp [h0, Op.eval, bv]
    | some c =>
      rw [hin (2 * n) (by rw [hRin, hlen, hc]; simp)]
      simp only [AdderClaim.leaves, List.getD_eq_getElem?_getD, List.append_assoc, hc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show 2 * n - cl.a.length - cl.b.length = 0 by omega]
      simp
  -- The outputs agree.
  have hout : cl.outs.map w = R.outs.map wR := by
    have hc := hcopy
    simp only [copyOk, Bool.and_eq_true, beq_iff_eq] at hc
    rw [show L.ffD = [] from rfl, show R.ffD = [] from rfl, List.append_nil,
      List.append_nil] at hsame
    rw [← hc.2, List.map_map]
    exact hsame
  have hS : uval w cl.s = uval wR ((List.range n).map fun i => 2 * n + 2 + 5 * i) := by
    apply uval_congr
    have := congrArg (List.take n) hout
    simp only [AdderClaim.outs, R, rca, List.map_append] at this
    rw [List.take_left' (by simp [n]), List.take_left' (by simp)] at this
    rw [this, List.map_map]
  have hlast : ∀ c, cl.cout = some c → w c = wR (7 * n) := by
    intro c hcc
    have := congrArg (List.drop n) hout
    simp only [AdderClaim.outs, R, rca, List.map_append, hcc, Option.toList_some,
      Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil] at this
    rw [List.drop_left' (by simp [n]), List.drop_left' (by simp)] at this
    simpa using this
  rw [pval_claim_poly, hS, ← hA, ← hB, ← hC]
  cases hcc : cl.cout with
  | none =>
    refine ⟨fun h => by simp at h, -bv (wR (7 * n)), ?_⟩
    simp only
    linarith
  | some c =>
    have h1 : uval wR ((List.range n).map fun i => 2 * n + 2 + 5 * i) +
        2 ^ cl.s.length * bv (w c) - (uval wR (List.range n) +
        uval wR ((List.range n).map (n + ·)) + bv (wR (2 * n))) = 0 := by
      rw [hlast c hcc]; linarith
    exact ⟨fun _ => h1, 0, by simp only; rw [h1]; ring⟩

/-! ### The arithmetic check with adder claims -/

/-- A step of `arithOk2`: a step of `arithOk`, or an adder claim. -/
inductive Step2
  /-- A net replaced by its gate or its rule (as in `arithOk`). -/
  | base (s : ℕ × Option Rule)
  /-- Subtract `scale` times the relation of an adder claim. -/
  | adder (cl : AdderClaim)
  deriving Inhabited

/-- One step of `arithOk2`. -/
def step2 (C : Circuit) (ga : Array (Op × List ℕ)) (r : Poly) : Step2 → Poly
  | .base s => step C ga r s
  | .adder cl => psub r (pscale cl.scale cl.poly)

/-- The check of a step's own data. -/
def step2Ok (C : Circuit) (M : ℕ) : Step2 → Bool
  | .base s => match s.2 with
    | some rule => ruleOk C.gates.toArray C.base rule
    | none => true
  | .adder cl => adderOk C M cl

/-- **The check**: as `arithOk`, with adder claims among the steps (each passing
`adderOk`). -/
def arithOk2 (C : Circuit) (lhs rhs : List Term) (M : ℕ) (steps : List Step2) : Bool :=
  let ga := C.gates.toArray
  steps.all (step2Ok C M) &&
  (reduce C (pmod M (steps.foldl (step2 C ga) (specPoly lhs rhs)))).all fun t =>
    decide ((M : ℤ) ∣ t.1)

/-- A step changes the value by a multiple of `M`. -/
theorem dvd_pval_step2 {C : Circuit} {M : ℕ} {x st w : ℕ → Bool} (hw : C.Consistent x st w)
    {r : Poly} {s : Step2} (hs : step2Ok C M s = true) :
    (M : ℤ) ∣ pval w (step2 C C.gates.toArray r s) - pval w r := by
  cases s with
  | base s => rw [step2, pval_step hw hs, sub_self]; exact dvd_zero _
  | adder cl =>
    simp only [step2Ok] at hs
    have hok := hs
    simp only [adderOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    obtain ⟨_, hmod⟩ := hs
    obtain ⟨hzero, hdvd⟩ := adder_sound hok hw
    rw [step2, pval_psub, pval_pscale, sub_sub_cancel_left]
    rcases hmod with hco | hM
    · rw [hzero hco, mul_zero, neg_zero]; exact dvd_zero _
    · obtain ⟨q, hq⟩ := hdvd
      rw [hq, dvd_neg]
      obtain ⟨p, hp⟩ := hM
      exact ⟨p * q, by rw [← mul_assoc, hp]; ring⟩

/-- **Soundness**: if the check passes, then for every input and state, and any values on the
nets that obey every gate, `M` divides `Σ left terms − Σ right terms` (with `M = 0`: they are
equal). -/
theorem arith2_sound {C : Circuit} {lhs rhs : List Term} {M : ℕ} {steps : List Step2}
    (h : arithOk2 C lhs rhs M steps = true) {x st w : ℕ → Bool} (hw : C.Consistent x st w) :
    (M : ℤ) ∣ (lhs.map (Term.val w)).sum - (rhs.map (Term.val w)).sum := by
  rw [← pval_sumPoly, ← pval_sumPoly, ← pval_psub, ← specPoly]
  unfold arithOk2 at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hsteps, hcoef⟩ := h
  have hfold : ∀ (l : List Step2) (r : Poly), (∀ s ∈ l, s ∈ steps) →
      (M : ℤ) ∣ pval w (l.foldl (step2 C C.gates.toArray) r) - pval w r := by
    intro l
    induction l with
    | nil => intro r _; simp
    | cons s l ih =>
      intro r hl
      rw [List.foldl_cons]
      have h1 := ih (step2 C C.gates.toArray r s) fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
      have h2 := dvd_pval_step2 (r := r) hw (hsteps s (hl s List.mem_cons_self))
      have := dvd_add h1 h2
      simpa using this
  have hlast : (M : ℤ) ∣ pval w (pmod M (steps.foldl (step2 C C.gates.toArray)
      (specPoly lhs rhs))) := by
    rw [← pval_reduce hw]
    apply List.dvd_sum
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact Dvd.dvd.mul_right (of_decide_eq_true (hcoef t ht)) _
  have h3 := dvd_pval_sub_pmod (w := w) M (steps.foldl (step2 C C.gates.toArray)
    (specPoly lhs rhs))
  have h4 := hfold steps (specPoly lhs rhs) fun s hs => hs
  have := dvd_add (dvd_add h3 hlast) h4
  have e : pval w (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps) -
      pval w (pmod M (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps)) +
      pval w (pmod M (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps)) +
      (pval w (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps) -
        pval w (specPoly lhs rhs)) =
      2 * pval w (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps) -
        pval w (specPoly lhs rhs) := by ring
  rw [e] at this
  have h5 : (M : ℤ) ∣ pval w (List.foldl (step2 C C.gates.toArray) (specPoly lhs rhs) steps) :=
    by simpa using dvd_add h3 hlast
  have := dvd_sub (dvd_mul_of_dvd_right h5 2) this
  simpa using this

end Arith

end Netlist

end Englib
