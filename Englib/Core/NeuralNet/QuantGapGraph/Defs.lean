/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast.Defs
public import Englib.Core.NeuralNet.IntGraph.Defs

/-!
# The gap between an integer network graph and its original: definitions

The definitions of `Englib.Core.NeuralNet.QuantGapGraph` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace QuantGapGraph

open GraphProof (Arith gridBits up ofGrid exactA)
open IntGraph (IOp)

/-! ### Affine maps with an error

The joint graph is over the real numbers. A requantisation is in it as an affine map with a bounded
error: the bias of such a map has more entries than there are rows, and those after the first ones
bound the errors of the outputs, in order. The value of the map does not read them. -/

/-- The bounds on the errors of an operation: the entries of the bias after those of the rows. -/
def errsOf : GOp → Array Rat
  | .affine _ rows b => b.extract rows.size b.size
  | _ => #[]

/-- **The arithmetic of the joint graph**: exact, but for the affine maps with bounds on their
errors (`errsOf`). -/
def gapA : Arith where
  step T bs op :=
    match exactA.step T bs op with
    | none => none
    | some r =>
      let E := (errsOf op).map fun e => up gridBits (Float.qabs e)
      if E.isEmpty then some r
      else some ((r.1.1.mapIdx fun j l => l - ofGrid (at0 E j),
        r.1.2.mapIdx fun j u => u + ofGrid (at0 E j)), E)
  line := exactA.line
  soft := true

/-! ### What the nodes of the joint graph mean -/

/-- **The value that a node of the joint graph stands for**. The integer network has an operation in
front, the clamp of the quantised input to the range of its type, so its node 0 is the input before
this clamp. With `v` the vector of integer node `i`:
* `ref i`: node `i` of the original network;
* `zero n`: `n` zeros;
* `int i s z`: `s (v − z)`, the real numbers that the integers stand for;
* `up i s c a b`: `a max(0, s (v − c)) + b`: what lies beyond the limit `c` of a clamp;
* `low i h s z`: `s (min(h, v) − z)`;
* `out s z l r`: the outputs of the integer network, `s (v − z)`, or zeros without `l`, followed by
  those of the original, or zeros without `r`. -/
inductive Link where
  /-- A node of the original network. -/
  | ref (i : Nat)
  /-- Zeros. -/
  | zero (n : Nat)
  /-- An integer node as real numbers. -/
  | int (i : Nat) (s z : Rat)
  /-- The part of an integer node beyond a limit. -/
  | up (i : Nat) (s c a b : Rat)
  /-- An integer node cut from above, as real numbers. -/
  | low (i : Nat) (h s z : Rat)
  /-- The outputs of the two networks. -/
  | out (s z : Rat) (l r : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- What the checker knows before it makes the joint graph. -/
structure Env where
  /-- The integer network, with the clamp of the input in front. -/
  iops : Array IOp
  /-- The boxes of its nodes. -/
  bs : IntGraph.Boxes
  /-- The original network. -/
  ref : Array GOp
  /-- The numbers of entries of its nodes. -/
  sizes : Array Nat
  /-- The scale of the input. -/
  s : Rat
  /-- The zero point of the input. -/
  z : Rat
  /-- The error of the quantisation of the input, in steps of `s`. -/
  e : Rat
  deriving Inhabited

/-- The number of entries of integer node `i`. -/
def Env.isize (E : Env) (i : Nat) : Nat := (IntGraph.boxOf E.bs i).1.size

/-- Whether integer node `i` has the values of node `i'`: it is that node, or a clamp of it that
cuts nothing in the boxes. -/
def Env.same (E : Env) (i' i : Nat) : Bool :=
  i' == i || match i with
    | 0 => false
    | k + 1 => match E.iops[k]? with
      | some (.clamp src lo hi) => src == i' &&
          (IntGraph.boxOf E.bs src).1.all (fun x => decide (lo ≤ x)) &&
          (IntGraph.boxOf E.bs src).2.all fun x => decide (x ≤ hi)
      | _ => false

/-! ### The operations of the joint graph -/

/-- The rows of the affine map that copies `n` entries. -/
def idRows (n : Nat) (a : Rat) : Array (Array (Nat × Rat)) := (Array.range n).map fun j => #[(j, a)]

/-- An operation that reads the nodes `p` and `q` in place of its own. -/
def fromNodes (p q : Nat) : GOp → GOp
  | .affine _ rows b => .affine p rows b
  | .relu _ => .relu p
  | .leaky _ a => .leaky p a
  | .add _ _ => .add p q
  | .maxpool _ groups => .maxpool p groups
  | .sigmoid _ => .sigmoid p
  | .tanh _ => .tanh p
  | .softmax _ => .softmax p
  | .softrows _ n => .softrows p n
  | .mul _ _ => .mul p q
  | .square _ => .square p
  | .exp _ => .exp p
  | .recip _ => .recip p
  | .sin _ => .sin p
  | .cos _ => .cos p

/-- The number of entries of the output of an operation, from those of the nodes. -/
def outSize (sizes : Array Nat) : GOp → Nat
  | .affine _ rows b => min rows.size b.size
  | .add a b | .mul a b => min (sizes.getD a 0) (sizes.getD b 0)
  | .maxpool _ groups => groups.size
  | .relu s | .leaky s _ | .sigmoid s | .tanh s | .softmax s | .softrows s _ | .square s | .exp s
  | .recip s | .sin s | .cos s => sizes.getD s 0

/-- The numbers of entries of the nodes of a network with `n` inputs. -/
def sizesOf (ops : Array GOp) (n : Nat) : Array Nat :=
  ops.toList.foldl (fun S op => S.push (outSize S op)) #[n]

/-- The sum of the weights of a row. -/
def rowTotal (row : Array (Nat × Int)) : Int := row.foldl (fun s p => s + p.2) 0

/-- **`σ_j v_j + τ_j` as an affine map of node `p`**, for the vector `v` of integer node `i`: `p`
stands for node `i` itself, or for the input of the affine map that gives it. -/
def through (E : Env) (links : Array Link) (p i : Nat) (σ τ : Nat → Rat) :
    Option (Array (Array (Nat × Rat)) × Array Rat) :=
  match links[p]? with
  | some (.int i' s' z') =>
    if s' = 0 then none
    else if E.same i' i then
      let n := E.isize i
      some ((Array.range n).map fun j => #[(j, σ j / s')],
        (Array.range n).map fun j => σ j * z' + τ j)
    else match i with
      | 0 => none
      | k + 1 => match E.iops[k]? with
        | some (.lin src zl rows b _) =>
          if E.same i' src ∧ rows.size = b.size then
            some (rows.mapIdx fun j row => let g := σ j / s'; row.map fun q => (q.1, g * q.2),
              rows.mapIdx fun j row => σ j * (at0 b j + (z' - zl) * rowTotal row) + τ j)
          else none
        | _ => none
  | _ => none

/-- **How a node of the joint graph is made**, from nodes `p` and `q` before it. The plan is not
trusted: `Env.make` checks that the node means what it says. -/
inductive How where
  /-- A copy of a node of the original. -/
  | copy (p : Nat)
  /-- The next node of the original, by its operation `i`. -/
  | ref (i p q : Nat)
  /-- Zeros, that read node `p` with no weight. -/
  | zero (p n : Nat)
  /-- The quantised input before its clamp, near the input of the original. -/
  | quant (p : Nat)
  /-- Integer node `i` with the scale `s` and the zero point `z`: from the input of its affine map,
  or from itself with others. -/
  | lin (p i : Nat) (s z : Rat)
  /-- The output of operation `k`, a requantisation: an affine map with an error. -/
  | requant (p k : Nat) (s z : Rat)
  /-- The output of operation `k`, a sum or a clamp, as a sum. -/
  | add (p q k : Nat)
  /-- The output of operation `k`, a pooling. -/
  | pool (p k : Nat)
  /-- A ReLU: the output of operation `k`, a clamp, or one part of it. -/
  | relu (p k : Nat)
  /-- A part of a clamp times `a`, plus `b`. -/
  | scale (p : Nat) (a b : Rat)
  /-- The outputs of the integer network, then zeros. -/
  | left (p : Nat)
  /-- Zeros, then the outputs of the original; `q` is the node of `left`. -/
  | right (p q : Nat)
  /-- The outputs of both. -/
  | both (p q : Nat)
  deriving Repr, Inhabited

/-- The bounds on the errors of a requantisation of node `c` by the laws `laws`, times the scale
`s`. -/
def Env.lawErrs (E : Env) (c : Nat) (laws : Array Requant.Law) (s : Rat) : Array Rat :=
  let lu := IntGraph.boxOf E.bs c
  laws.mapIdx fun j L =>
    let B := max ((at0 lu.1 j).natAbs : Int) ((at0 lu.2 j).natAbs : Int)
    Float.qabs s * L.err B / L.slope.2

/-- **A node of the joint graph**: what it means and its operation; `none` if the plan `h` does not
give a node with a meaning. -/
def Env.make (E : Env) (links : Array Link) (h : How) : Option (Link × GOp) :=
  match h with
  | .copy p =>
    match links[p]? with
    | some (.ref i) => some (.ref i, .affine p (idRows (E.sizes.getD i 0) 1)
        (Array.replicate (E.sizes.getD i 0) 0))
    | _ => none
  | .ref i p q =>
    let o := E.ref.getD i default
    if i < E.ref.size ∧ links[p]? = some (.ref ((reads o).getD 0 0)) ∧
        links[q]? = some (.ref ((reads o).getD 1 ((reads o).getD 0 0))) then
      some (.ref (i + 1), fromNodes p q o)
    else none
  | .zero p n => some (.zero n, .affine p (Array.replicate n #[]) (Array.replicate n 0))
  | .quant p =>
    let n := E.sizes.getD 0 0
    if links[p]? = some (.ref 0) ∧ 0 < E.s then
      some (.int 0 E.s E.z,
        .affine p (idRows n 1) (Array.replicate n 0 ++ Array.replicate n (E.s * E.e)))
    else none
  | .lin p i s z =>
    match through E links p i (fun _ => s) (fun _ => -(s * z)) with
    | some r => some (.int i s z, .affine p r.1 r.2)
    | none => none
  | .requant p k s z =>
    match E.iops[k]? with
    | some (.requant c laws z0) =>
      match through E links p c (fun j => let q := (laws.getD j default).slope; s * mkRat q.1 q.2)
          (fun _ => s * (z0 - z)) with
      | some r => some (.int (k + 1) s z, .affine p r.1 (r.2 ++ E.lawErrs c laws s))
      | none => none
    | _ => none
  | .add p q k =>
    match links[p]?, links[q]? with
    | some (.ref i), some (.zero n) =>
      if E.sizes.getD i 0 = n then some (.ref i, .add p q) else none
    | some (.int a s z), some (.int b s' z') =>
      match E.iops[k]? with
      | some (.add a' b' _) =>
        if a = a' ∧ b = b' ∧ s = s' then some (.int (k + 1) s (z + z'), .add p q) else none
      | _ => none
    | some (.up i s c a b), some (.up i' s' c' a' b') =>
      match E.iops[k]? with
      | some (.clamp src lo hi) =>
        if (i = src ∧ i' = src ∧ s' = s ∧ 0 ≤ s) ∧ (c = lo ∧ a = 1 ∧ b = 0) ∧
            (c' = hi ∧ a' = -1 ∧ b' = 0) then some (.int (k + 1) s lo, .add p q)
        else none
      | _ => none
    | some (.int i s z), some (.up i' s' c a b) =>
      if i' = i ∧ s' = s ∧ 0 ≤ s ∧ a = -1 ∧ b = 0 then some (.low i c s z, .add p q) else none
    | some (.low i h s z), some (.up i' s' c a b) =>
      match E.iops[k]? with
      | some (.clamp src lo hi) =>
        if (i = src ∧ i' = src ∧ h = hi) ∧ s' = -s ∧ 0 ≤ s ∧ c = lo ∧ a = 1 ∧ b = 0 then
          some (.int (k + 1) s z, .add p q)
        else none
      | _ => none
    | _, _ => none
  | .pool p k =>
    match links[p]?, E.iops[k]? with
    | some (.int i s z), some (.pool src groups) =>
      if E.same i src ∧ 0 ≤ s ∧ groups.all fun g => g.size > 0 && g.all (· < E.isize src) then
        some (.int (k + 1) s z, .maxpool p groups)
      else none
    | _, _ => none
  | .relu p k =>
    match links[p]?, E.iops[k]? with
    | some (.int i s c), some (.clamp src lo hi) =>
      if i = src ∧ c = lo ∧ 0 ≤ s ∧ (IntGraph.boxOf E.bs src).2.all fun x => decide (x ≤ hi) then
        some (.int (k + 1) s c, .relu p)
      else some (.up i s c 1 0, .relu p)
    | some (.int i s c), _ => some (.up i s c 1 0, .relu p)
    | some (.up i s c a b), some (.clamp src lo hi) =>
      if i = src ∧ c = lo ∧ 0 ≤ s ∧ a = -1 ∧ b = s * (hi - lo) then
        some (.int (k + 1) (-s) hi, .relu p)
      else none
    | _, _ => none
  | .scale p a b =>
    match links[p]? with
    | some (.up i s c a' b') =>
      if a' = 1 ∧ b' = 0 then
        some (.up i s c a b, .affine p (idRows (E.isize i) a) (Array.replicate (E.isize i) b))
      else none
    | _ => none
  | .left p =>
    match links[p]? with
    | some (.int i s z) =>
      let n := E.isize E.iops.size
      if E.same i E.iops.size ∧ E.sizes.getD E.ref.size 0 = n then
        some (.out s z true false,
          .affine p (idRows n 1 ++ Array.replicate n #[]) (Array.replicate (n + n) 0))
      else none
    | _ => none
  | .right p q =>
    match links[p]?, links[q]? with
    | some (.ref i), some (.out s z _ _) =>
      let n := E.sizes.getD E.ref.size 0
      if i = E.ref.size ∧ E.isize E.iops.size = n then
        some (.out s z false true,
          .affine p (Array.replicate n #[] ++ idRows n 1) (Array.replicate (n + n) 0))
      else none
    | _, _ => none
  | .both p q =>
    match links[p]?, links[q]? with
    | some (.out s z true false), some (.out s' z' false true) =>
      if s = s' ∧ z = z' then some (.out s z true true, .add p q) else none
    | _, _ => none

/-- The nodes of the joint graph one after the other, from what is made already. -/
def Env.assemble (E : Env) : List How → Array Link × Array GOp → Option (Array Link × Array GOp)
  | [], r => some r
  | h :: hs, r =>
    match E.make r.1 h with
    | some q => E.assemble hs (r.1.push q.1, r.2.push q.2)
    | none => none

/-! ### The check -/

/-- An operation that reads the node after each of its own. -/
def shiftSrc : IOp → IOp
  | .lin s z rows b bits => .lin (s + 1) z rows b bits
  | .add a b bits => .add (a + 1) (b + 1) bits
  | .pool s groups => .pool (s + 1) groups
  | .requant s laws z => .requant (s + 1) laws z
  | .clamp s lo hi => .clamp (s + 1) lo hi

/-- A linear claim on the outputs of both networks: `a · u + b · y ≤ d`, with `u` the real numbers
that the integer outputs stand for and `y` the outputs of the original. -/
structure Claim where
  /-- The weights of the outputs of the integer network. -/
  a : List Rat
  /-- The weights of the outputs of the original network. -/
  b : List Rat
  /-- The bound. -/
  d : Rat
  deriving Repr, Inhabited

/-- **A query**: the two networks, the quantisation of the input, the scale of the output, the box
of the real inputs, and the claims. -/
structure Query where
  /-- The integer network. -/
  ops : Array IOp
  /-- The original network. -/
  ref : Array GOp
  /-- The scale of the input. -/
  s : Rat
  /-- The zero point of the input. -/
  z : Rat
  /-- The error of the quantisation of the input, in steps of `s`, before the clamp. -/
  e : Rat
  /-- The least quantised input. -/
  qlo : Int
  /-- The greatest quantised input. -/
  qhi : Int
  /-- The scale of the output. -/
  so : Rat
  /-- The zero point of the output. -/
  zo : Rat
  /-- Lower ends of the box of the real inputs. -/
  lo : Array Rat
  /-- Upper ends of the box of the real inputs. -/
  hi : Array Rat
  /-- The number of outputs. -/
  n : Nat
  /-- The claims. -/
  claims : List Claim
  deriving Inhabited

/-- The integer network with the clamp of its input in front. -/
def Query.iops (Q : Query) : Array IOp := #[.clamp 0 Q.qlo Q.qhi] ++ Q.ops.map shiftSrc

/-- The box of the quantised input before its clamp. -/
def Query.ibox (Q : Query) : IntGraph.Box :=
  (Q.lo.map fun x => (Q.z + x / Q.s - Q.e).ceil, Q.hi.map fun x => (Q.z + x / Q.s + Q.e).floor)

/-- What is known before the joint graph is made, if every operation of the integer network meets
its conditions on the boxes. -/
def Query.env (Q : Query) : Option Env :=
  match IntGraph.forward Q.iops Q.ibox.1 Q.ibox.2 Q.iops.size with
  | none => none
  | some bs =>
    if IntGraph.wellFormed Q.iops && IntGraph.indexed Q.iops bs && GraphProof.wellFormed Q.ref then
      some { iops := Q.iops, bs, ref := Q.ref, sizes := sizesOf Q.ref Q.lo.size, s := Q.s, z := Q.z,
             e := Q.e }
    else none

/-- The query on the joint graph. -/
def Query.joint (Q : Query) (ops : Array GOp) : GraphProof.Query :=
  { ops, lo := Q.lo, hi := Q.hi, any := [],
    claims := Q.claims.map fun c => (c.a ++ c.b, c.d) }

/-- The check of the claims on the joint graph: that of `GraphFast.checkWith`, but a part of the
proof that the quick bounds do not prove is refused at once, and not tried again with exact
fractions, which takes long for a large network. -/
def treeOk (Q : GraphProof.Query) (t : GraphProof.Tree) (tw : List (Nat × Nat)) : Bool :=
  let tab := GraphProof.tabOf Q.ops
  match GraphProof.forward gapA Q.ops tab Q.lo Q.hi Q.ops.size with
  | none => false
  | some st =>
    let frows := GraphFast.frowsOf Q.ops
    let T := GraphFast.twinsOf Q.ops tw
    GraphProof.wellFormed Q.ops && Q.ops.all (·.fits st.bs) &&
      (match GraphFast.todo gapA Q t st [] [] with
        | [] => true
        | ts => GraphFast.todoOk Q tab T (GraphFast.knownOf T Q.ops frows st) ts) &&
      GraphFast.allParts gapA Q tab frows T false t st

/-- Lower bounds of `d − c · y` for the claims, with the ranges found once and nothing split: to say
how far a claim that is refused is from what the check finds. -/
def lows (Q : GraphProof.Query) (tw : List (Nat × Nat)) : Option (List Rat) :=
  let tab := GraphProof.tabOf Q.ops
  match GraphProof.forward gapA Q.ops tab Q.lo Q.hi Q.ops.size with
  | none => none
  | some st =>
    let T := GraphFast.twinsOf Q.ops tw
    let k := GraphFast.rangesFast gapA Q.ops tab (GraphFast.frowsOf Q.ops) T #[] st
    let ps := (List.range Q.claims.length).map fun i =>
      GraphFast.goalPlane Q { st := k.st, claim := some i, leaf := {} }
    ((Par.chunks Sweep.together ps).mapM fun ch =>
      Sweep.run (fun n => .cell (k.cells.getD n default)) k.cells.size
        (ch.map (GraphFast.intPlane GraphFast.formBits k.at k.lo))).map fun vs =>
          vs.flatten.map fun v => mkRat v (2 ^ GraphFast.formBits)

/-- **The check**, with the plan `hs` of the joint graph, the pairs `tw` of nodes that are nearly
the same and the proof tree `t`: none of them is trusted. -/
def check (Q : Query) (hs : List How) (tw : List (Nat × Nat)) (t : GraphProof.Tree) : Bool :=
  decide (0 < Q.s) && Q.claims.all (fun c => c.a.length == Q.n && c.b.length == Q.n) &&
    match Q.env with
    | none => false
    | some E => E.isize E.iops.size == Q.n &&
      match E.assemble hs (#[.ref 0], #[]) with
      | none => false
      | some (links, ops) => decide (links[ops.size]? = some (.out Q.so Q.zo true true)) &&
        treeOk (Q.joint ops) t tw

/-! ### A plan of the joint graph

Nothing here is trusted: a wrong plan is refused by `Env.make`, or gives weak bounds. -/

namespace Plan

/-- A tensor that both networks compute: node `r` of the original is near `s (v − z)`, with `v` the
vector of node `i` of the integer network (the one of the certificate, whose node 0 is the quantised
input). -/
structure Tensor where
  /-- The node of the original. -/
  r : Nat
  /-- The node of the integer network. -/
  i : Nat
  /-- The scale. -/
  s : Rat
  /-- The zero point. -/
  z : Rat
  deriving Repr, Inhabited

/-- What the plan is made of so far. -/
structure Draft where
  /-- The nodes after node 0. -/
  hows : Array How := #[]
  /-- The pairs of nodes that are nearly the same. -/
  twins : List (Nat × Nat) := []
  /-- The node of the joint graph for each node of the original. -/
  refs : Array Nat := #[]
  /-- For each node of the original that is a sum: the copies of its two terms, and the sum. -/
  sums : Array (Option (Nat × Nat × Nat)) := #[]
  /-- The node of the joint graph for each tensor of the integer network. -/
  ints : Array (Option Nat) := #[]

/-- The plan being made. -/
abbrev M := StateT Draft (Except String)

/-- One more node: its number. -/
def emit (h : How) : M Nat := do
  modify fun D => { D with hows := D.hows.push h }
  return (← get).hows.size

/-- Say that node `t` is nearly node `s`, if there is one. -/
def pair (s : Option Nat) (t : Nat) : M Unit :=
  match s with
  | none => pure ()
  | some s => modify fun D => { D with twins := (s, t) :: D.twins }

/-- The nodes of the original up to node `r`. The terms of a sum are copied, and so is the sum: the
integer network has a requantisation at each of these places. -/
def refUpTo (ref : Array GOp) (r : Nat) : M Unit := do
  for i in [(← get).refs.size - 1:r] do
    let at_ (s : Nat) : M Nat := do return (← get).refs.getD s 0
    let o := ref.getD i default
    match o with
    | .add a b =>
      let p ← emit (.copy (← at_ a))
      let q ← emit (.copy (← at_ b))
      let t ← emit (.ref i p q)
      let k ← emit (.copy t)
      modify fun D => { D with refs := D.refs.push k, sums := D.sums.push (some (p, q, t)) }
    | _ =>
      let a := (reads o).getD 0 0
      let k ← emit (.ref i (← at_ a) (← at_ ((reads o).getD 1 a)))
      modify fun D => { D with refs := D.refs.push k, sums := D.sums.push none }

/-- The node of the joint graph for the tensor of integer node `i`. -/
def tensorAt (i : Nat) : M Nat := do
  match (← get).ints.getD i none with
  | some p => return p
  | none => throw s!"tensors: integer node {i - 1} is read, but no tensor before says its scale"

/-- Integer node `i` with the scale `s` and the zero point `z`, near the node `tw` of the joint
graph; `parts` are the nodes of the sum that `tw` copies. -/
partial def near (E : Env) (i : Nat) (s z : Rat) (tw : Option Nat)
    (parts : Option (Nat × Nat × Nat)) : M Nat := do
  let n ← match i with
    | 0 => emit (.quant 0)  -- it reads the input, as its twin does
    | k + 1 => match E.iops.getD k default with
      | .requant c laws _ => match E.iops.getD (c - 1) default with
        | .lin src _ _ _ _ => emit (.requant (← tensorAt src) k s z)
        | _ =>
          let q := (laws.getD 0 default).slope
          let p ← near E c (s * mkRat q.1 q.2) 0 (parts.map (·.2.2)) parts
          emit (.requant p k s z)
      | .lin src _ _ _ _ => emit (.lin (← tensorAt src) i s z)
      | .add a b _ =>
        let p ← near E a s 0 (parts.map (·.1)) none
        let q ← near E b s z (parts.map (·.2.1)) none
        emit (.add p q k)
      | .pool src _ => emit (.pool (← tensorAt src) k)
      | .clamp _ _ _ => emit (.lin (← tensorAt i) i s z)
  pair tw n
  return n

/-- The nodes `(y, u, v, w)` of the original when node `r` is `C − max(0, C − max(0, y))`, a ReLU6
for `C = 6`: `u = max(0, y)`, `v = C − u`, `w = max(0, v)`. -/
def capped (ref : Array GOp) (r : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let op (i : Nat) : GOp := if i = 0 then default else ref.getD (i - 1) default
  let flips (rows : Array (Array (Nat × Rat))) : Bool :=
    (rows.mapIdx fun j row => row == #[(j, -1)]).all id
  match op r with
  | .affine w rows _ => match op w with
    | .relu v => match op v with
      | .affine u rows' _ => match op u with
        | .relu y => if flips rows && flips rows' then some (y, u, v, w) else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The clamp `i = k + 1` of node `src` to `[lo, hi]`, near node `r` of the original. -/
def clampNode (E : Env) (T : Tensor) (k src : Nat) (lo hi : Int) : M Nat := do
  let D ← get
  let lu := IntGraph.boxOf E.bs src
  let cutHi := lu.2.any fun u => decide (hi < u)
  let cutLo := lu.1.any fun l => decide (l < lo)
  let at_ (r : Nat) : Option Nat := D.refs[r]?
  let sum (r : Nat) : Option (Nat × Nat × Nat) := D.sums.getD r none
  let n := E.isize src
  -- node `p` plus what lies beyond the limit `c`, near the node of the original plus zeros
  let beyond (p t : Nat) (s : Rat) (c : Int) (b : Rat) : M Nat := do
    let u ← emit (.relu (← emit (.lin t src s c)) E.iops.size)
    -- the zeros read the same node as their twin, so that the difference is a multiple of it
    let z ← emit (.zero u n)
    let d ← emit (.scale u b 0)
    pair (some z) d
    let r ← emit (.add ((← get).refs.getD T.r 0) z 0)
    let g ← emit (.add p d k)
    pair (some r) g
    modify fun D => { D with refs := D.refs.setIfInBounds T.r r }
    return g
  if T.z = lo then
    if let some (y, u, v, w) := capped E.ref T.r then
      let t ← near E src T.s T.z (at_ y) (sum y)
      let p ← emit (.relu t E.iops.size)
      pair (at_ u) p
      let q ← emit (.scale p (-1) (T.s * (hi - lo)))
      pair (at_ v) q
      let f ← emit (.relu q k)
      pair (at_ w) f
      let g ← emit (.lin f (k + 1) T.s T.z)
      pair (at_ T.r) g
      return g
    if let .relu y := E.ref.getD (T.r - 1) default then
      let t ← near E src T.s T.z (at_ y) (sum y)
      let p ← emit (.relu t (if cutHi then E.iops.size else k))
      pair (at_ T.r) p
      return ← if cutHi then beyond p t T.s hi (-1) else pure p
  let t ← near E src T.s T.z (at_ T.r) (sum T.r)
  if !cutHi && !cutLo then return t
  beyond (← beyond t t T.s hi (-1)) t (-T.s) lo 1

/-- **A plan of the joint graph** from the tensors that both networks compute, in order, the input
first and the output last. -/
def make (E : Env) (Ts : List Tensor) : M Unit := do
  let p ← emit (.copy 0)
  modify fun D => { D with refs := #[p], sums := #[none],
                           ints := Array.replicate (E.iops.size + 1) none }
  for T in Ts do
    refUpTo E.ref T.r
    let j ← match E.iops.getD T.i default with
      | .clamp src lo hi => clampNode E T T.i src lo hi
      | _ => near E (T.i + 1) T.s T.z ((← get).refs[T.r]?) ((← get).sums.getD T.r none)
    modify fun D => { D with ints := D.ints.setIfInBounds (T.i + 1) (some j) }
  refUpTo E.ref E.ref.size
  let l ← emit (.left (← tensorAt E.iops.size))
  let r ← emit (.right ((← get).refs.getD E.ref.size 0) l)
  let _ ← emit (.both l r)

/-- The nodes of the plan and its twins. -/
def find (E : Env) (Ts : List Tensor) : Except String (List How × List (Nat × Nat)) := do
  let ((), D) ← (make E Ts).run {}
  return (D.hows.toList, D.twins)

end Plan

/-! ### Claims on the gap -/

/-- The weight 1 for entry `k` of `n`. -/
def unitList (n k : Nat) (a : Rat) : List Rat := (List.range n).map fun j => if j = k then a else 0

/-- The claims that each output of the integer network, as a real number, is within `g[k]` of that
of the original. -/
def gapClaims (g : List Rat) : List Claim :=
  (List.range g.length).flatMap fun k =>
    [⟨unitList g.length k 1, unitList g.length k (-1), g.getD k 0⟩,
      ⟨unitList g.length k (-1), unitList g.length k 1, g.getD k 0⟩]

/-- The claim that output `k` gains at most `d` on output `c`, of `n`, from the original network to
the integer one. -/
def marginClaim (n c k : Nat) (d : Rat) : Claim :=
  ⟨List.zipWith (· + ·) (unitList n k 1) (unitList n c (-1)),
    List.zipWith (· + ·) (unitList n k (-1)) (unitList n c 1), d⟩

end QuantGapGraph

end NeuralNet

end Englib
