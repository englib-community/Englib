/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat.Defs
public import Englib.Core.NeuralNet.Rounded
public import Englib.Core.NeuralNet.Graph

/-!
# Network graphs run in floating point: bounds on the outputs over a box of inputs

`Englib.Core.NeuralNet.Graph` bounds a network graph (sparse affine maps, ReLU, leaky ReLU, sums,
max pooling) over the real numbers; `Englib.Core.NeuralNet.Rounded` bounds a chain of dense
layers run in floating point. This module bounds a network graph **as run** in floating point,
with the precisions `Prec` of `Rounded`, for every way of rounding allowed by the model and every
order of summation.

**The model of each operation** (`GOp.RunF`), on the model `Float.Rounds` of a format (an exact
result `x` with `|x| ≤ max` becomes `y` with `|y − x| ≤ u |x| + η`):
- an affine row (a dense, sparse, convolution or folded batch normalisation row): as a row of
  `Rounded` (`Neuron`): the products rounded in `P.prod` (or exact), summed with the bias in any
  order and grouping in `P.acc`, the sum rounded in `P.out` (or kept). Only the terms of the
  sparse row are in the sum: a term with a zero weight, or reading the zero padding of a
  convolution, is left out, as its product is `0` and adding `0` to a number is exact;
- a sum of two vectors (`AddF`): each entry rounded in `P.acc`, then in `P.out` if there is
  one. The identity meets the model, so this covers a sum rounded once, in either format;
- ReLU and max pooling: exact (`max` of floating-point numbers is one of them);
- the leaky ReLU of slope `a` (`LeakyF`): `x` if `x ≥ 0`; below 0, `a x` rounded as an entry of
  a sum (in `P.acc`, then in `P.out` if there is one: one rounding in either format, or both, as
  a library computing in a wider format then storing the activations does), exact for `a = 0`
  and `a = 1`. Its box is widened at both ends by the bound `addErr P |a lo|` on that rounding
  (`leakyErr`);
- a product of two nodes, a square and a reciprocal: the exact result rounded as an entry of a sum
  (`AddF`), so a product with a weight of its own format (`P.prod`) is not modelled here;
- the exponential, the sine and the cosine (`ExpF`, `OptF`), and
- the sigmoid, tanh and softmax depend on a library (`exp`, `tanh`) whose accuracy is not
  proved here. Without a declared accuracy (`Lib`) they have **no model** (`False`) and the
  checks refuse them (`GOp.okF`). With one, the model **assumes** it: the library returns, for
  an exact value `r`, a number within `c (u |r| + η)` of `r` (`LibExp`, `LibF`; `c` declared,
  `u` and `η` of `P.acc`), and then
  - the sigmoid (`SigF`) is a library sigmoid of declared accuracy, or `1 / (1 + e^(−x))` with
    the library's exponential, the sum and the quotient rounded in `P.acc` (`SigE`);
  - tanh (`TanhF`) is the library's tanh of declared accuracy;
  - the softmax (`SoftF`) subtracts the largest input `m` from each input, rounded in `P.acc`
    (or not, if `Lib.shift` is false), takes the library's exponential of each, sums them in any
    order and grouping (`TSum`), and divides each by the sum, rounded in `P.acc`;
  and each result is rounded in `P.out` if there is one. Their boxes: the exact range of the
  function (`sigLo`, `sigHi`, `expDn`, `expUp` of `Englib.Core.NeuralNet.Graph`), widened by the
  declared error and by each rounding; for the softmax, each quotient `e_i / S` bounded with
  `S − e_i` between the sums of the other exponentials' bounds, less or plus the error of the sum
  (`soft_q`).

**The bound.** Boxes go through the operations as in `Graph`, each widened by a bound on its
rounding error: `rowErr` of `Rounded` for an affine row (`neuron_mem`), `u M + η` per rounding
for sums and leaky ReLUs (`addErr`), `M` a bound on the magnitude of the exact result. The checks
also make sure no exact result of a rounding exceeds the largest number of its format (no
overflow).

## Main definitions

* `NeuralNet.GOp.RunF`, `NeuralNet.GRunF`, `NeuralNet.GEvalF`: the graph as run in floating
  point, as relations (a run may round either way), with the library `NeuralNet.Lib`.
* `NeuralNet.LibExp`, `NeuralNet.LibF`: **the assumptions on the library**, its declared
  accuracy.
* `NeuralNet.BoxQ`: a vector of rationals in a box, entry by entry.

## Main statements

* `NeuralNet.GOp.boxF_mem`: one operation as run maps its boxes into the propagated box.
* `NeuralNet.gEvalF_mem_gBoundsF`: **every input in the box gives, in floating point, outputs
  in the propagated box**, whatever the roundings and the order of the sums, **if the library
  meets its declared accuracy** (part of `GEvalF` when the graph has smooth activations).
* `NeuralNet.sig_bound`, `NeuralNet.tanh_bound`, `NeuralNet.soft_mem`: the sigmoid, tanh and
  softmax as run.
* `NeuralNet.gEvalF_mem_of_cells`: the same on a split of the box.

## Implementation notes

Values are rationals: every floating-point number is one. The model of the format is that of
`Rounded` (rounding to nearest in a binary format meets it: `Float.rounds_roundRaw`). Not
modelled: other rounding directions, compilers that change the operations (fusing a sum into a
convolution in another order is covered; an approximate reciprocal is not), and operations other
than these, and other formulas for the smooth activations (a sigmoid computed as
`e^x / (1 + e^x)` for `x < 0` is not this model; declare the library sigmoid's accuracy instead).
The declared accuracy of the library is an assumption: whether the library meets it, and
whether the deployed program does what the model says, is evidence the checker cannot give.

## Tags

neural network, convolution, residual network, max pooling, leaky ReLU, sigmoid, tanh, softmax,
floating point, rounding error, IEEE 754, math library, interval bound propagation

## Summary

- Contents: network graphs (sparse affine maps, ReLU, leaky ReLU, sums, max pooling; sigmoid,
  tanh, softmax with a declared library accuracy) run in floating point, mixed precision
- Results: **every input in a box gives, in floating point, an output within the computed
  bounds** (for smooth activations, if the library meets its declared accuracy)
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt Rounds TSum qabs upQ downQ qabs_eq le_upQ downQ_le pow_le_inv)

/-! ### The graph as run -/

/-- The vector of rationals `x` lies in the box `[l, u]` of arrays: the same sizes, every entry
between. -/
def BoxQ (l u x : Array ℚ) : Prop := InBox l.toList u.toList x.toList

/-- The vector of node `i`, the empty vector if there is none. -/
def nodeQ (vals : Array (Array ℚ)) (i : ℕ) : Array ℚ := vals.getD i #[]

/-- `y` may be an entry of a sum of two vectors as run, `s` the exact sum: `s` rounded in
`P.acc`, then in `P.out` if there is one. -/
def AddF (P : Prec) (s y : ℚ) : Prop := ∃ t, Rounds P.acc s t ∧ RoundsO P.out t y

/-- `y` may be the leaky ReLU of slope `a` of `x` as run with the precisions `P`: `x` if
`x ≥ 0`, otherwise `a x`, exact for the slopes 0 and 1 (`leakyExact`), for the others rounded as
an entry of a sum (`AddF`: in `P.acc`, then in `P.out` if there is one). -/
def LeakyF (P : Prec) (a x y : ℚ) : Prop :=
  if 0 ≤ x then y = x else if leakyExact a then y = a * x else AddF P (a * x) y

/-- `t` may be the library's exponential of `z`, of declared accuracy `c` in the format `F`:
**the assumption on the library**. If `e^z` is at most the largest number of `F` (no overflow),
`t` is at least 0 and within `c (u e^z + η)` of `e^z`. -/
def LibExp (F : Fmt) (c z t : ℚ) : Prop :=
  Real.exp z ≤ F.max → 0 ≤ t ∧ |(t : ℝ) - Real.exp z| ≤ c * (F.u * Real.exp z + F.eta)

/-- `y` may be the result of a library function of declared accuracy `c` whose exact value is
`r`, as run with the precisions `P`: **the assumption on the library**, a result `t` within
`c (u |r| + η)` of `r` (`u`, `η` of `P.acc`), then rounded in `P.out` if there is one. -/
def LibF (P : Prec) (c : ℚ) (r : ℝ) (y : ℚ) : Prop :=
  ∃ t : ℚ, |(t : ℝ) - r| ≤ c * (P.acc.u * |r| + P.acc.eta) ∧ RoundsO P.out t y

/-- `y` may be the sigmoid of `x` computed as `1 / (1 + e^(−x))`, the library's exponential of
declared accuracy `c` (`LibExp`, `−x` exact), the sum `1 + e^(−x)` rounded in `P.acc`, the
quotient rounded in `P.acc`, then in `P.out` if there is one (`AddF`). -/
def SigE (P : Prec) (c x y : ℚ) : Prop :=
  ∃ t s : ℚ, LibExp P.acc c (-x) t ∧ Rounds P.acc (1 + t) s ∧ AddF P (1 / s) y

/-- `y` may be the sigmoid of `x` as run with the library `L`: the library sigmoid if its
accuracy is declared (`LibF` of `sigR x`), otherwise through the exponential (`SigE`); no model
(`False`) if neither is declared. -/
def SigF (P : Prec) (L : Lib) (x y : ℚ) : Prop :=
  match L.sigmoid, L.exp with
  | some c, _ => LibF P c (sigR x) y
  | none, some c => SigE P c x y
  | none, none => False

/-- `y` may be the hyperbolic tangent of `x` as run with the library `L`: the library's tanh of
declared accuracy (`LibF`); no model (`False`) if it is not declared. -/
def TanhF (P : Prec) (L : Lib) (x y : ℚ) : Prop :=
  match L.tanh with
  | some c => LibF P c (Real.tanh x) y
  | none => False

/-- `y` may be the exponential of `x` as run with the precisions `P`: the library's, of declared
accuracy (`LibExp`), rounded in `P.out` if there is one; no model (`False`) if none is declared. -/
def ExpF (P : Prec) (c : Option ℚ) (x y : ℚ) : Prop :=
  match c with
  | some c => ∃ t, LibExp P.acc c x t ∧ RoundsO P.out t y
  | none => False

/-- `y` may be the result of a library function of declared accuracy whose exact value is `r`
(`LibF`); no model (`False`) if none is declared. -/
def OptF (P : Prec) (c : Option ℚ) (r : ℝ) (y : ℚ) : Prop :=
  match c with
  | some c => LibF P c r y
  | none => False

/-- `z` may be the argument of the exponential for the input `a` of a softmax: `a − m` rounded
in `F` if `shift` (`m` the largest input), `a` itself otherwise. -/
def ShiftF (F : Fmt) (shift : Bool) (m a z : ℚ) : Prop :=
  if shift then Rounds F (a - m) z else z = a

/-- `y` may be the softmax of `x` as run with the precisions `P`, the exponential of declared
accuracy `c`: if `shift`, `m` is the largest input and each `x_i − m` is rounded in `P.acc`
(`ShiftF`); the library's exponential of each (`LibExp`); their sum `S` in any order and
grouping, each addition rounded in `P.acc` (`TSum`); each quotient `e_i / S` rounded in
`P.acc`, then in `P.out` if there is one (`AddF`). -/
def SoftF (P : Prec) (shift : Bool) (c : ℚ) (x y : List ℚ) : Prop :=
  ∃ (m : ℚ) (z e : List ℚ) (S : ℚ), (shift = true → m ∈ x ∧ ∀ a ∈ x, a ≤ m) ∧
    List.Forall₂ (ShiftF P.acc shift m) x z ∧ List.Forall₂ (LibExp P.acc c) z e ∧
    TSum P.acc e S ∧ List.Forall₂ (fun a b => AddF P (a / S) b) e y

/-- **The meaning of an operation run in floating point** with the precisions `P` and the
library `L`: `y` may be its output, from the vectors of the nodes before it. A product, a square and
a reciprocal give the exact result rounded as an entry of a sum (`AddF`). The sigmoid, tanh,
softmax, exponential, sine and cosine as run with the library (`SigF`, `TanhF`, `SoftF`, `ExpF`,
`OptF`), **assuming its declared
accuracy**; without a declared accuracy they have no model (`False`) and the checks refuse
them. -/
def GOp.RunF (P : Prec) (L : Lib) (vals : Array (Array ℚ)) : GOp → Array ℚ → Prop
  | .affine s rows b, y =>
    List.Forall₂ (fun (r : Array (ℕ × ℚ) × ℚ) yi =>
      Neuron P (rowW r.1.toList) (rowX r.1.toList (nodeQ vals s)) r.2 yi)
      (rows.toList.zip b.toList) y.toList
  | .relu s, y => y = (nodeQ vals s).map (max 0)
  | .leaky s a, y => List.Forall₂ (LeakyF P a) (nodeQ vals s).toList y.toList
  | .add a b, y =>
    List.Forall₂ (AddF P) (List.zipWith (· + ·) (nodeQ vals a).toList (nodeQ vals b).toList)
      y.toList
  | .maxpool s groups, y => y = groups.map (gmax (nodeQ vals s))
  | .sigmoid s, y => List.Forall₂ (SigF P L) (nodeQ vals s).toList y.toList
  | .tanh s, y => List.Forall₂ (TanhF P L) (nodeQ vals s).toList y.toList
  | .softmax s, y =>
    match L.exp with
    | some c => SoftF P L.shift c (nodeQ vals s).toList y.toList
    | none => False
  | .softrows s n, y =>
    match L.exp with
    | some c => y.size = (nodeQ vals s).size ∧ ∀ k < (nodeQ vals s).size / n,
        SoftF P L.shift c (rowAt n (nodeQ vals s) k).toList (rowAt n y k).toList
    | none => False
  | .mul a b, y =>
    List.Forall₂ (AddF P) (Array.zipWith (· * ·) (nodeQ vals a) (nodeQ vals b)).toList y.toList
  | .square s, y => List.Forall₂ (AddF P) ((nodeQ vals s).map fun x => x * x).toList y.toList
  | .recip s, y => List.Forall₂ (AddF P) ((nodeQ vals s).map (1 / ·)).toList y.toList
  | .exp s, y => List.Forall₂ (ExpF P L.exp) (nodeQ vals s).toList y.toList
  | .sin s, y =>
    List.Forall₂ (fun (a : ℚ) b => OptF P L.sin (Real.sin a) b) (nodeQ vals s).toList y.toList
  | .cos s, y =>
    List.Forall₂ (fun (a : ℚ) b => OptF P L.cos (Real.cos a) b) (nodeQ vals s).toList y.toList

/-- `out` may be the vectors of all the nodes, the operations run in floating point with the
library `L` after the nodes `vals`. -/
def GRunF (P : Prec) (L : Lib) : List GOp → Array (Array ℚ) → Array (Array ℚ) → Prop
  | [], vals, out => out = vals
  | op :: ops, vals, out => ∃ y, op.RunF P L vals y ∧ GRunF P L ops (vals.push y) out

/-- `y` may be the output of the network graph at the input `x`, run in floating point with the
precisions `P` and the library `L`: the vector of its last node. -/
def GEvalF (P : Prec) (L : Lib) (ops : List GOp) (x y : Array ℚ) : Prop :=
  ∃ vals, GRunF P L ops #[x] vals ∧ y = nodeQ vals ops.length

/-! ### Boxes of lists -/

/-- Entries of a box of arrays. -/
lemma BoxQ.at0 {l u x : Array ℚ} (h : BoxQ l u x) :
    ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j := by
  have := (inBox_at0 h).2.2
  simpa using this

/-- A map entry by entry, by a pair of bounds `fq lo hi`, `gq lo hi` that hold for every `y` the
relation `R` gives from an `x` of `[lo, hi]` where `okq lo hi`, maps the box into the box of
those bounds. -/
lemma inBox_elem {R : ℚ → ℚ → Prop} {fq gq : ℚ → ℚ → ℚ}
    {okq : ℚ → ℚ → Bool}
    (hb : ∀ lo hi x y, lo ≤ x → x ≤ hi → okq lo hi = true → R x y →
      fq lo hi ≤ y ∧ y ≤ gq lo hi) :
    ∀ {l u x y : List ℚ}, InBox l u x → (List.zipWith okq l u).all id = true →
      List.Forall₂ R x y → InBox (List.zipWith fq l u) (List.zipWith gq l u) y
  | [], [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩, hok, .cons hr hy => by
    simp only [List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true] at hok
    obtain ⟨c1, c2⟩ := hb _ _ _ _ h1 h2 hok.1 hr
    exact ⟨c1, c2, inBox_elem hb h hok.2 hy⟩

/-- A monotone map keeps a vector in the mapped box. -/
lemma inBox_map_mono {f : ℚ → ℚ} (hf : Monotone f) :
    ∀ {l u x : List ℚ}, InBox l u x → InBox (l.map f) (u.map f) (x.map f)
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩ => ⟨hf h1, hf h2, inBox_map_mono hf h⟩

/-- A sum of two vectors lies in the sum of their boxes. -/
lemma inBox_add : ∀ {la ua xa lb ub xb : List ℚ}, InBox la ua xa → InBox lb ub xb →
    InBox (List.zipWith (· + ·) la lb) (List.zipWith (· + ·) ua ub)
      (List.zipWith (· + ·) xa xb)
  | [], [], [], _, _, _, _, _ => by simp [InBox]
  | _ :: _, _ :: _, _ :: _, [], [], [], _, _ => by simp [InBox]
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩ =>
    ⟨add_le_add a1 b1, add_le_add a2 b2, inBox_add ha hb⟩

/-- The maximum over a group grows with the vector. -/
lemma gmax_mono {l x : Array ℚ} (h : ∀ j, at0 l j ≤ at0 x j) (g : Array ℕ) :
    gmax l g ≤ gmax x g := by
  unfold gmax
  rcases g.toList with _ | ⟨j, js⟩
  · exact le_rfl
  · suffices key : ∀ (ks : List ℕ) (a b : ℚ), a ≤ b →
        ks.foldl (fun m k => max m (at0 l k)) a ≤ ks.foldl (fun m k => max m (at0 x k)) b from
      key js _ _ (h j)
    intro ks
    induction ks with
    | nil => intro a b hab; exact hab
    | cons k ks ih => intro a b hab; exact ih _ _ (max_le_max hab (h k))

/-- Max pooling keeps a vector of the box in the propagated box. -/
lemma inBox_maxpool {l u x : Array ℚ} (h : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j) :
    ∀ gs : List (Array ℕ), InBox (gs.map (gmax l)) (gs.map (gmax u)) (gs.map (gmax x))
  | [] => trivial
  | g :: gs => ⟨gmax_mono (fun j => (h j).1) g, gmax_mono (fun j => (h j).2) g,
      inBox_maxpool h gs⟩

/-! ### Vectors of fractions as real vectors -/

namespace GraphProof

/-- A vector of fractions as a real vector. -/
noncomputable def castA (x : Array ℚ) : Array ℝ := x.map (Rat.cast : ℚ → ℝ)

lemma castA_size (x : Array ℚ) : (castA x).size = x.size := by simp [castA]

lemma at0_castA (x : Array ℚ) (j : ℕ) : at0 (castA x) j = (at0 x j : ℚ) := by
  rw [castA, at0_map]
  split_ifs with h
  · rfl
  · rw [at0_eq, dite_eq_right_of_eq_false (eq_false h)]; simp

lemma node_cast (vals : Array (Array ℚ)) (i : ℕ) :
    node (vals.map castA) i = castA (nodeQ vals i) := by
  simp only [node, nodeQ, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases vals[i]? <;> simp [castA]

lemma inBox_iff : ∀ (l u x : List ℚ), InBox l u x ↔ l.length = x.length ∧ u.length = x.length ∧
    ∀ j, l.getD j 0 ≤ x.getD j 0 ∧ x.getD j 0 ≤ u.getD j 0
  | [], [], [] => by simp [InBox]
  | [], [], _ :: _ => by simp [InBox]
  | [], _ :: _, _ => iff_of_false (by simp [InBox]) fun h => by
    have := h.1.trans h.2.1.symm; simp at this
  | _ :: _, [], _ => iff_of_false (by simp [InBox]) fun h => by
    have := h.1.trans h.2.1.symm; simp at this
  | _ :: _, _ :: _, [] => by simp [InBox]
  | a :: l, b :: u, c :: x => by
    simp only [InBox, inBox_iff l u x, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h3, h4, fun j => ?_⟩
      rcases j with _ | j
      · exact ⟨h1, h2⟩
      · simpa using h5 j
    · rintro ⟨h3, h4, h5⟩
      exact ⟨(h5 0).1, (h5 0).2, h3, h4, fun j => by simpa using h5 (j + 1)⟩

lemma at0_toList (x : Array ℚ) (j : ℕ) : x.toList.getD j 0 = at0 x j := by
  simp [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The boxes of `GraphFloat` and those of `Graph` say the same of a vector of fractions. -/
lemma boxA_cast {l u x : Array ℚ} : BoxA l u (castA x) ↔ BoxQ l u x := by
  unfold BoxA BoxQ
  rw [inBox_iff]
  simp only [castA_size, at0_castA, Array.length_toList, at0_toList]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  exact and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

lemma forall₂_getD {α : Type} {R : α → ℚ → Prop} : ∀ {l : List α} {y : List ℚ},
    List.Forall₂ R l y → l.length = y.length ∧ ∀ j (h : j < l.length), R l[j] (y.getD j 0)
  | _, _, .nil => ⟨rfl, fun j h => absurd h (by simp)⟩
  | _, _, .cons h hs => by
    obtain ⟨h1, h2⟩ := forall₂_getD hs
    refine ⟨by simp [h1], fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h
    · simpa using h2 j (by simpa using hj)

end GraphProof

open GraphProof

/-! ### Each operation as run -/

/-- The entries a sparse row reads lie in the box of those of `[l, u]`. -/
lemma rowX_inBox {l u x : Array ℚ} (h : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j) :
    ∀ ps : List (ℕ × ℚ), InBox (rowX ps l) (rowX ps u) (rowX ps x)
  | [] => trivial
  | p :: ps => ⟨(h p.1).1, (h p.1).2, rowX_inBox h ps⟩

/-- **The rows of an affine map, as run**: each between `rowLo` and `rowHi`, if `rowOk`. -/
lemma rows_memS {P : Prec} {l u x : Array ℚ}
    (h : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j) :
    ∀ (R : List (Array (ℕ × ℚ))) (b y : List ℚ),
    ((R.zip b).all fun r => rowOk P (rowW r.1.toList) r.2 (rowX r.1.toList l)
      (rowX r.1.toList u)) = true →
    List.Forall₂ (fun (r : Array (ℕ × ℚ) × ℚ) yi =>
      Neuron P (rowW r.1.toList) (rowX r.1.toList x) r.2 yi) (R.zip b) y →
    InBox (List.zipWith (fun row bi => rowLo P (rowW row.toList) bi (rowX row.toList l)
        (rowX row.toList u)) R b)
      (List.zipWith (fun row bi => rowHi P (rowW row.toList) bi (rowX row.toList l)
        (rowX row.toList u)) R b) y
  | [], _, y, _, hy => by cases hy; trivial
  | _ :: _, [], y, _, hy => by cases hy; trivial
  | row :: R, bi :: b, y, hok, hy => by
    cases hy with
    | cons hy1 hy =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
      obtain ⟨c1, c2⟩ := neuron_mem (rowX_inBox h row.toList) hok.1 hy1
      exact ⟨c1, c2, rows_memS h R b _ hok.2 hy⟩

/-- `amax` bounds every number between its two ends. -/
lemma abs_le_amax {p q x : ℚ} (h1 : p ≤ x) (h2 : x ≤ q) : |x| ≤ amax p q := by
  simp only [amax, qabs_eq]
  exact abs_le_max_abs_abs h1 h2

/-- `addErr` is at least 0 where `addOk` holds, for `M ≥ 0`. -/
lemma addErr_nonneg {P : Prec} {M : ℚ} (hM : 0 ≤ M) (hok : addOk P M = true) :
    0 ≤ addErr P M := by
  simp only [addOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hu, he⟩, -⟩, hou⟩, hoe⟩, -⟩ := hok
  have h1 : 0 ≤ addErr1 P M := by unfold addErr1; positivity
  simp only [addErr]
  positivity

/-- **The error of an entry of a sum, as run**: `|y − s| ≤ addErr P M` for an exact sum
`|s| ≤ M`, if `addOk`. -/
lemma addF_err {P : Prec} {M s y : ℚ} (hs : |s| ≤ M) (hok : addOk P M = true)
    (hy : AddF P s y) : |y - s| ≤ addErr P M := by
  simp only [addOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hu, he⟩, hM⟩, hou⟩, hoe⟩, hO⟩ := hok
  obtain ⟨t, ht, hyt⟩ := hy
  set E1 := addErr1 P M
  set Fo := fmtOr P.out (M + E1)
  have r1 := ht (hs.trans hM)
  have e1 : |t - s| ≤ E1 := by
    have := mul_le_mul_of_nonneg_left hs hu
    simp only [E1, addErr1]; linarith
  have htM : |t| ≤ M + E1 := by
    have := abs_sub_abs_le_abs_sub t s; linarith
  have r2 := hyt.fmtOr (M + E1) (htM.trans hO)
  have e2 : |y - t| ≤ Fo.u * (M + E1) + Fo.eta := by
    have := mul_le_mul_of_nonneg_left htM hou; linarith
  have tri := abs_add_le (y - t) (t - s)
  have q : y - s = y - t + (t - s) := by ring
  simp only [addErr]
  rw [q]
  linarith

/-- **One entry of a sum, as run**: between `addLo` and `addHi`, if `addOk`. -/
lemma add_bound {P : Prec} {lo hi s y : ℚ} (h1 : lo ≤ s) (h2 : s ≤ hi)
    (hok : addOk P (amax lo hi) = true) (hy : AddF P s y) :
    addLo P lo hi ≤ y ∧ y ≤ addHi P lo hi := by
  have := abs_le.1 (addF_err (abs_le_amax h1 h2) hok hy)
  exact ⟨(downQ_le _).trans (by linarith), le_trans (by linarith) (le_upQ _)⟩

/-- The leaky ReLU on the rationals stays within `leakyLo`, `leakyHi` (`leaky_mem`). -/
lemma leakyR_mem {a lo hi x : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    leakyLo a lo hi ≤ leakyR a x ∧ leakyR a x ≤ leakyHi a lo hi := by
  have := leaky_mem (a := a) (lo := lo) (hi := hi) (x := (x : ℝ)) (by exact_mod_cast h1)
    (by exact_mod_cast h2)
  rw [← leakyR_cast] at this
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- A leaky ReLU as run is exact, or, below 0 with a slope that is not 0 or 1, its product
rounded as an entry of a sum. -/
lemma LeakyF.cases {P : Prec} {a x y : ℚ} (h : LeakyF P a x y) :
    y = leakyR a x ∨
      (leakyExact a = false ∧ x < 0 ∧ leakyR a x = a * x ∧ AddF P (a * x) y) := by
  unfold LeakyF at h
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte] at h
    left; simp [leakyR, hx, h]
  · have e : leakyR a x = a * x := by simp [leakyR, hx]
    simp only [hx, ↓reduceIte] at h
    cases hk : leakyExact a
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨rfl, lt_of_not_ge hx, e, h⟩
    · simp only [hk, ↓reduceIte] at h
      exact Or.inl (h.trans e.symm)

/-- **The error of a leaky ReLU, as run**, for an input at least `lo` and a slope that is not
exact: at most `leakyErr`, if `leakyOkF`. -/
lemma leaky_err {P : Prec} {a lo hi x y : ℚ} (h1 : lo ≤ x) (hk : leakyExact a = false)
    (hok : leakyOkF P a lo hi = true) (hy : LeakyF P a x y) :
    |y - leakyR a x| ≤ leakyErr P a lo := by
  simp only [leakyOkF, hk, Bool.false_or] at hok
  have hE0 : 0 ≤ leakyErr P a lo := by
    unfold leakyErr
    split_ifs
    · exact addErr_nonneg (by rw [qabs_eq]; exact abs_nonneg _) hok
    · exact le_rfl
  rcases hy.cases with hy | ⟨-, hx, e, hr⟩
  · rw [hy, sub_self, abs_zero]; exact hE0
  · have hlo : lo < 0 := lt_of_le_of_lt h1 hx
    have hax : |a * x| ≤ qabs (a * lo) := by
      rw [qabs_eq, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le_abs_of_nonpos hx.le h1) (abs_nonneg a)
    simp only [leakyErr, hlo, ↓reduceIte, e]
    exact addF_err hax hok hr

/-- **One entry of a leaky ReLU, as run**: between `leakyLoF` and `leakyHiF`, if
`leakyOkF`. -/
lemma leaky_bound {P : Prec} {a lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : leakyOkF P a lo hi = true) (hy : LeakyF P a x y) :
    leakyLoF P a lo hi ≤ y ∧ y ≤ leakyHiF P a lo hi := by
  obtain ⟨m1, m2⟩ := leakyR_mem (a := a) h1 h2
  unfold leakyLoF leakyHiF
  cases hk : leakyExact a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := abs_le.1 (leaky_err h1 hk hok hy)
    exact ⟨(downQ_le _).trans (by linarith), le_trans (by linarith) (le_upQ _)⟩
  · simp only [↓reduceIte]
    rcases hy.cases with hy | ⟨hk', -⟩
    · rw [hy]; exact ⟨m1, m2⟩
    · rw [hk] at hk'; exact absurd hk' (by decide)

/-! ### One rounding, a library function, the exponential -/

/-- `amax` bounds every real number between its two ends. -/
lemma abs_le_amaxR {p q : ℚ} {x : ℝ} (h1 : (p : ℝ) ≤ x) (h2 : x ≤ q) :
    |x| ≤ (amax p q : ℝ) := by
  have e : ((amax p q : ℚ) : ℝ) = max |(p : ℝ)| |(q : ℝ)| := by
    simp only [amax, qabs_eq]; push_cast; rfl
  rw [e]
  exact abs_le_max_abs_abs h1 h2

/-- **One rounding in `F`**: between `rndLo` and `rndHi`, if `rndOk`. -/
lemma rnd_bound {F : Fmt} {lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : rndOk F lo hi = true) (hy : Rounds F x y) : rndLo F lo hi ≤ y ∧ y ≤ rndHi F lo hi := by
  simp only [rndOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hu, he⟩, hM⟩ := hok
  have hx := abs_le_amax h1 h2
  have e := abs_le.1 (hy (hx.trans hM))
  have := mul_le_mul_of_nonneg_left hx hu
  unfold rndLo rndHi rndErr
  exact ⟨(downQ_le _).trans (by linarith), le_trans (by linarith) (le_upQ _)⟩

/-- **The rounding of an output to `P.out`**: within `outErr P M` of `|t| ≤ M`, if `outOk`. -/
lemma out_err {P : Prec} {M t y : ℚ} (ht : |t| ≤ M) (hok : outOk P M = true)
    (hy : RoundsO P.out t y) : |y - t| ≤ outErr P M := by
  simp only [outOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hu, he⟩, hM⟩ := hok
  have := hy.fmtOr M (ht.trans hM)
  have := mul_le_mul_of_nonneg_left ht hu
  unfold outErr
  linarith

/-- **A library function, as run**: if its exact value lies in `[a, b]` and the library meets
its declared accuracy (`LibF`), its result lies between `libLo` and `libHi`, if `libOk`. -/
lemma lib_bound {P : Prec} {c a b : ℚ} {r : ℝ} {y : ℚ} (h1 : (a : ℝ) ≤ r) (h2 : r ≤ b)
    (hok : libOk P c a b = true) (hy : LibF P c r y) :
    libLo P c a b ≤ y ∧ y ≤ libHi P c a b := by
  simp only [libOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hc, hu⟩, he⟩, hO⟩ := hok
  obtain ⟨t, ht, hty⟩ := hy
  set E := libErr P.acc c (amax a b) with hEdef
  have hr := abs_le_amaxR h1 h2
  have hE : |(t : ℝ) - r| ≤ (E : ℝ) := by
    refine ht.trans ?_
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have hu' : (0 : ℝ) ≤ P.acc.u := by exact_mod_cast hu
    have := mul_le_mul_of_nonneg_left hr hu'
    rw [hEdef, libErr]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) hc'
  obtain ⟨k1, k2⟩ := abs_le.1 hE
  have t1 : a - E ≤ t := by exact_mod_cast (by push_cast; linarith : ((a - E : ℚ) : ℝ) ≤ t)
  have t2 : t ≤ b + E := by exact_mod_cast (by push_cast; linarith : (t : ℝ) ≤ ((b + E : ℚ) : ℝ))
  have e := abs_le.1 (out_err (abs_le_amax t1 t2) hO hty)
  simp only [libLo, libHi]
  rw [← hEdef]
  exact ⟨(downQ_le _).trans (by linarith), le_trans (by linarith) (le_upQ _)⟩

/-- **The library's exponential, as run**: for `z` in `[lo, hi]`, if the library meets its
declared accuracy (`LibExp`), its result lies between `expLoF lo` and `expHiF hi`, if
`expOkF`. -/
lemma libExp_bound {F : Fmt} {c lo hi z t : ℚ} (h1 : lo ≤ z) (h2 : z ≤ hi)
    (hok : expOkF F c hi = true) (ht : LibExp F c z t) :
    expLoF F c lo ≤ t ∧ t ≤ expHiF F c hi := by
  simp only [expOkF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hc, hu⟩, he⟩, hcu⟩, hM⟩ := hok
  have eU : Real.exp z ≤ expUp hi :=
    (Real.exp_le_exp.2 (by exact_mod_cast h2)).trans (le_expUp hi)
  have eD : (expDn lo : ℝ) ≤ Real.exp z :=
    (expDn_le lo).trans (Real.exp_le_exp.2 (by exact_mod_cast h1))
  obtain ⟨t0, tb⟩ := ht (eU.trans (by exact_mod_cast hM))
  obtain ⟨k1, k2⟩ := abs_le.1 tb
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hu' : (0 : ℝ) ≤ F.u := by exact_mod_cast hu
  have he' : (0 : ℝ) ≤ F.eta := by exact_mod_cast he
  have hcu' : (c : ℝ) * F.u ≤ 1 := by exact_mod_cast hcu
  constructor
  · unfold expLoF
    refine max_le t0 ((downQ_le _).trans ?_)
    have : ((expDn lo * (1 - c * F.u) - c * F.eta : ℚ) : ℝ) ≤ t := by
      push_cast
      have := mul_le_mul_of_nonneg_right eD (by linarith : (0 : ℝ) ≤ 1 - c * F.u)
      nlinarith
    exact_mod_cast this
  · unfold expHiF
    refine le_trans ?_ (le_upQ _)
    have : (t : ℝ) ≤ ((expUp hi * (1 + c * F.u) + c * F.eta : ℚ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right eU (by positivity : (0 : ℝ) ≤ 1 + c * F.u)
      nlinarith
    exact_mod_cast this

/-! ### The sigmoid and tanh as run -/

/-- **The sigmoid through the exponential, as run**: between `sigLoE` and `sigHiE`, if
`sigOkE` and the exponential meets its declared accuracy. -/
lemma sigE_bound {P : Prec} {c lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : sigOkE P c lo hi = true) (hy : SigE P c x y) :
    sigLoE P c lo hi ≤ y ∧ y ≤ sigHiE P c lo hi := by
  simp only [sigOkE, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hE, hR⟩, hs⟩, hA⟩ := hok
  obtain ⟨t, s, ht, hs', hy⟩ := hy
  obtain ⟨t1, t2⟩ := libExp_bound (neg_le_neg h2) (neg_le_neg h1) hE ht
  obtain ⟨s1, s2⟩ := rnd_bound (by linarith : 1 + expLoF P.acc c (-hi) ≤ 1 + t)
    (by linarith : 1 + t ≤ 1 + expHiF P.acc c (-lo)) hR hs'
  have q1 : 1 / sigSh P.acc c lo hi ≤ 1 / s :=
    one_div_le_one_div_of_le (by unfold sigSl at hs; linarith) s2
  have q2 : 1 / s ≤ 1 / sigSl P.acc c lo hi := one_div_le_one_div_of_le hs s1
  exact add_bound q1 q2 hA hy

/-- **The sigmoid, as run with the library `L`**: between `sigLoL` and `sigHiL`, if `sigOkL` and
the library meets its declared accuracy. -/
lemma sig_bound {P : Prec} {L : Lib} {lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : sigOkL P L lo hi = true) (hy : SigF P L x y) :
    sigLoL P L lo hi ≤ y ∧ y ≤ sigHiL P L lo hi := by
  unfold sigOkL at hok
  unfold SigF at hy
  unfold sigLoL sigHiL
  rcases hs : L.sigmoid with _ | c <;> rcases he : L.exp with _ | d <;>
    simp only [hs, he, Bool.false_eq_true] at hok hy ⊢
  · exact sigE_bound h1 h2 hok hy
  · exact lib_bound (sigLo_le (by exact_mod_cast h1)) (le_sigHi (by exact_mod_cast h2)) hok hy
  · exact lib_bound (sigLo_le (by exact_mod_cast h1)) (le_sigHi (by exact_mod_cast h2)) hok hy

/-- **tanh, as run with the library `L`**: between `tanhLoL` and `tanhHiL`, if `tanhOkL` and the
library's tanh meets its declared accuracy. -/
lemma tanh_bound {P : Prec} {L : Lib} {lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : tanhOkL P L lo hi = true) (hy : TanhF P L x y) :
    tanhLoL P L lo hi ≤ y ∧ y ≤ tanhHiL P L lo hi := by
  unfold tanhOkL at hok
  unfold TanhF at hy
  unfold tanhLoL tanhHiL
  rcases ht : L.tanh with _ | c <;> simp only [ht, Bool.false_eq_true] at hok hy ⊢
  · have a1 : ((2 * lo : ℚ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith [(by
      exact_mod_cast h1 : (lo : ℝ) ≤ x)]
    have a2 : 2 * (x : ℝ) ≤ ((2 * hi : ℚ) : ℝ) := by push_cast; linarith [(by
      exact_mod_cast h2 : (x : ℝ) ≤ hi)]
    have b1 := sigLo_le a1
    have b2 := le_sigHi a2
    refine lib_bound ?_ ?_ hok hy
    · rw [tanh_eq]; push_cast; linarith
    · rw [tanh_eq]; push_cast; linarith

/-! ### The softmax as run -/

/-- Every entry of `a :: as` is at most `as.foldr max a`. -/
lemma le_foldr_max {b a : ℚ} : ∀ {as : List ℚ}, b ∈ a :: as → b ≤ as.foldr max a
  | [], h => by simp only [List.mem_singleton] at h; simp [h]
  | c :: cs, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_of_le_right (le_foldr_max (List.mem_cons_self))
    · rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_foldr_max (List.mem_cons_of_mem _ h))

/-- `as.foldr max a` is at most every upper bound of `a :: as`. -/
lemma foldr_max_le {m a : ℚ} : ∀ {as : List ℚ}, (∀ b ∈ a :: as, b ≤ m) → as.foldr max a ≤ m
  | [], h => h a List.mem_cons_self
  | c :: cs, h => by
    simp only [List.foldr_cons]
    exact max_le (h c (by simp)) (foldr_max_le (fun b hb => h b (by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))

/-- Every entry of a list is at most `lmax`. -/
lemma le_lmax {b : ℚ} : ∀ {l : List ℚ}, b ∈ l → b ≤ lmax l
  | [], h => by simp at h
  | _ :: _, h => le_foldr_max h

/-- `lmax` of a nonempty list is at most every upper bound of its entries. -/
lemma lmax_le {m : ℚ} : ∀ {l : List ℚ}, l ≠ [] → (∀ b ∈ l, b ≤ m) → lmax l ≤ m
  | [], h, _ => absurd rfl h
  | _ :: _, _, h => foldr_max_le h

/-- An entry of a vector of the box is at most an upper end. -/
lemma inBox_mem_le : ∀ {l u x : List ℚ}, InBox l u x → ∀ a ∈ x, ∃ b ∈ u, a ≤ b
  | [], [], [], _, _, h => by simp at h
  | _ :: _, b :: _, _ :: _, ⟨_, h2, h⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h2⟩
    · obtain ⟨b', hb', hab⟩ := inBox_mem_le h a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hab⟩

/-- The lower ends of a box are at most every upper bound of a vector of the box. -/
lemma inBox_lo_le {m : ℚ} : ∀ {l u x : List ℚ}, InBox l u x → (∀ a ∈ x, a ≤ m) →
    ∀ b ∈ l, b ≤ m
  | [], [], [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, a :: _, ⟨h1, _, h⟩, hm, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.trans (hm a List.mem_cons_self)
    · exact inBox_lo_le h (fun c hc => hm c (List.mem_cons_of_mem _ hc)) b hb

/-- The sum of a vector of a box lies between the sums of its ends. -/
lemma inBox_sum : ∀ {l u x : List ℚ}, InBox l u x → l.sum ≤ x.sum ∧ x.sum ≤ u.sum
  | [], [], [], _ => by simp
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩ => by
    obtain ⟨s1, s2⟩ := inBox_sum h
    simp only [List.sum_cons]
    constructor <;> linarith

/-- A vector of a box whose lower ends `f p q` are all at least 0 has its entries at least 0. -/
lemma inBox_nonneg {f : ℚ → ℚ → ℚ} (hf : ∀ a b, 0 ≤ f a b) :
    ∀ {p q u x : List ℚ}, InBox (List.zipWith f p q) u x → ∀ t ∈ x, 0 ≤ t
  | [], _, _, x, h => by
    rcases x with _ | _
    · simp
    · simp [InBox] at h
  | _ :: _, [], _, x, h => by
    rcases x with _ | _
    · simp
    · simp [InBox] at h
  | _ :: _, _ :: _, [], x, h => by
    rcases x with _ | _ <;> simp [InBox] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp
  | a :: _, b :: _, _ :: _, _ :: _, h => by
    simp only [List.zipWith_cons_cons, InBox] at h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (hf a b).trans h.1
    · exact inBox_nonneg hf h.2.2 t ht

/-- The sum of the absolute values of entries at least 0 is their sum. -/
lemma sum_abs_of_nonneg : ∀ {x : List ℚ}, (∀ t ∈ x, 0 ≤ t) → (x.map abs).sum = x.sum
  | [], _ => by simp
  | a :: x, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [abs_of_nonneg (h a List.mem_cons_self),
      sum_abs_of_nonneg (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- A relation between two lists, with a property of every entry of the first added. -/
lemma forall₂_mem_and {R : ℚ → ℚ → Prop} {p : ℚ → Prop} :
    ∀ {x z : List ℚ}, (∀ a ∈ x, p a) → List.Forall₂ R x z →
      List.Forall₂ (fun a b => p a ∧ R a b) x z
  | [], [], _, .nil => .nil
  | a :: _, _ :: _, hp, .cons h hs =>
    .cons ⟨hp a List.mem_cons_self, h⟩
      (forall₂_mem_and (fun c hc => hp c (List.mem_cons_of_mem _ hc)) hs)

/-- An entry of the first list of a relation has a related entry in the second. -/
lemma forall₂_exists_of_mem {R : ℚ → ℚ → Prop} :
    ∀ {x z : List ℚ} {a : ℚ}, List.Forall₂ R x z → a ∈ x → ∃ b ∈ z, R a b
  | [], [], _, .nil, h => by simp at h
  | _ :: _, b :: _, a, .cons hr hs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self, hr⟩
    · obtain ⟨b', hb', hr'⟩ := forall₂_exists_of_mem hs h
      exact ⟨b', List.mem_cons_of_mem _ hb', hr'⟩

/-- `List.Forall₂ (fun a b => b = a)` is equality. -/
lemma forall₂_eq : ∀ {x z : List ℚ}, List.Forall₂ (fun a b => b = a) x z → z = x
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by rw [h, forall₂_eq hs]

/-- A map entry by entry, as `inBox_elem`, where the bound of an entry may also use how far the
other entries are from their ends: `hi − x ≤ G` and `x − lo ≤ G'` for every entry, if `G` and
`G'` bound the same distances for the whole sums. -/
lemma inBox_gap {R : ℚ → ℚ → Prop} {fq gq : ℚ → ℚ → ℚ} {okq : ℚ → ℚ → Bool} {G G' : ℚ}
    (hb : ∀ lo hi x y, lo ≤ x → x ≤ hi → hi - x ≤ G → x - lo ≤ G' → okq lo hi = true →
      R x y → fq lo hi ≤ y ∧ y ≤ gq lo hi) :
    ∀ {l u x y : List ℚ}, InBox l u x → u.sum - x.sum ≤ G → x.sum - l.sum ≤ G' →
      (List.zipWith okq l u).all id = true → List.Forall₂ R x y →
      InBox (List.zipWith fq l u) (List.zipWith gq l u) y
  | [], [], [], [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩, hG, hG', hok, .cons hr hy => by
    simp only [List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true] at hok
    simp only [List.sum_cons] at hG hG'
    obtain ⟨s1, s2⟩ := inBox_sum h
    obtain ⟨c1, c2⟩ := hb _ _ _ _ h1 h2 (by linarith) (by linarith) hok.1 hr
    exact ⟨c1, c2, inBox_gap hb h (by linarith) (by linarith) hok.2 hy⟩

/-- **The bounds of a quotient `e / S` of a softmax**: `e` in `[a, b]`, `a ≥ 0`, `S` at most
`e + (B − b + ES)`, at least `e + (A − a − ES)` and at least `A' − ES > 0`. -/
lemma soft_q {A A' B ES a b e S : ℚ} (ha : 0 ≤ a) (hae : a ≤ e) (heb : e ≤ b)
    (hC : 0 ≤ B - b + ES) (hS1 : S ≤ e + (B - b + ES)) (hS2 : e + (A - a - ES) ≤ S)
    (hS3 : A' - ES ≤ S) (hP : 0 < A' - ES) :
    softQLo B ES a b ≤ e / S ∧ e / S ≤ softQHi A A' ES a b := by
  have hS : 0 < S := lt_of_lt_of_le hP hS3
  have he : 0 ≤ e := ha.trans hae
  constructor
  · unfold softQLo
    rcases ha.lt_or_eq with ha | ha
    · rw [div_le_div_iff₀ (by linarith) hS]
      nlinarith
    · rw [← ha, zero_div]; exact div_nonneg he hS.le
  · dsimp only [softQHi]
    split_ifs with hD
    · rcases (by linarith : 0 ≤ b + (A - a - ES)).lt_or_eq with hbD | hbD
      · rw [div_le_div_iff₀ hS hbD]
        nlinarith
      · have hb0 : b = 0 := by linarith
        have he0 : e = 0 := by linarith
        rw [he0, hb0, zero_div, zero_div]
    · rw [div_le_div_iff₀ hS hP]
      nlinarith

/-- **The softmax, as run**: every output it may give, from an input in `[l, u]`, lies in the
box `softBoxF`, if `softOkF` and the exponential meets its declared accuracy. -/
lemma soft_mem {P : Prec} {shift : Bool} {c : ℚ} {l u x y : List ℚ} (hx : InBox l u x)
    (hok : softOkF P shift c l u = true) (hy : SoftF P shift c x y) :
    InBox (softBoxF P shift c l u).1 (softBoxF P shift c l u).2 y := by
  obtain ⟨m, z, e, S, hm, hz, he, hS, hq⟩ := hy
  simp only [softOkF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hzok, heok⟩, hAok⟩, hu⟩, het⟩, hnu⟩, hguard⟩, hpos⟩, hqok⟩ := hok
  set F := P.acc with hF
  -- the arguments of the exponentials
  have hzbox : InBox (softZ F shift l u).1 (softZ F shift l u).2 z := by
    cases shift with
    | false =>
      have hz' : List.Forall₂ (fun a b => b = a) x z :=
        List.Forall₂.imp (fun _ _ h => by simpa [ShiftF] using h) hz
      rw [forall₂_eq hz']
      simpa [softZ] using hx
    | true =>
      obtain ⟨hmx, hmax⟩ := hm rfl
      have hz' : List.Forall₂ (fun a b => Rounds F (a - m) b) x z :=
        List.Forall₂.imp (fun _ _ h => by simpa [ShiftF] using h) hz
      simp only [softZOk, Bool.not_true, Bool.false_or] at hzok
      have hne : l ≠ [] := by
        rintro rfl
        rcases x with _ | _
        · simp at hmx
        · simp [InBox] at hx
      have hMl : lmax l ≤ m := lmax_le hne (inBox_lo_le hx hmax)
      have hMu : m ≤ lmax u := by
        obtain ⟨b, hb, hmb⟩ := inBox_mem_le hx m hmx
        exact hmb.trans (le_lmax hb)
      simp only [softZ, ↓reduceIte]
      refine inBox_elem (R := fun a b => a ≤ m ∧ Rounds F (a - m) b)
        (fun lo hi a b h1 h2 hok hr => ?_) hx hzok (forall₂_mem_and hmax hz')
      exact rnd_bound (by linarith) (le_min (by linarith [hr.1]) (by linarith)) hok hr.2
  -- the exponentials
  have hebox : InBox (softE F shift c l u).1 (softE F shift c l u).2 e :=
    inBox_elem (fun lo hi a b h1 h2 hok hr => libExp_bound h1 h2 hok hr) hzbox heok he
  set ea := (softE F shift c l u).1 with hea
  set eb := (softE F shift c l u).2 with heb
  set n := ea.length - 1 with hn
  set A := ea.sum with hA
  set B := eb.sum with hB
  set ES := softES F n B with hES
  have hnonneg : ∀ t ∈ e, 0 ≤ t :=
    inBox_nonneg (f := fun a _ => expLoF F c a) (fun _ _ => le_max_left _ _) hebox
  obtain ⟨sA, sB⟩ := inBox_sum hebox
  -- the sum
  have hlen : e.length - 1 = n := by rw [hn, ← inBox_length hebox]
  have habs := sum_abs_of_nonneg hnonneg
  have hpow : (1 + F.u) ^ n ≤ softPn F n := (pow_le_inv hu hnu).trans (le_upQ _)
  have hpow1 : 1 ≤ (1 + F.u) ^ n := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hs0 : 0 ≤ e.sum := habs ▸ List.sum_nonneg (by simp)
  have guard : (1 + F.u) ^ (e.length - 1) * ((e.map abs).sum + (e.length - 1 : ℕ) * F.eta) ≤
      F.max := by
    rw [hlen, habs]
    refine le_trans (mul_le_mul hpow (by linarith) (by positivity) (by linarith)) hguard
  have err := hS.err hu het guard
  rw [hlen, habs] at err
  have hES' : |S - e.sum| ≤ ES := by
    refine err.trans ?_
    have e1 : ((1 + F.u) ^ n - 1) * e.sum ≤ (softPn F n - 1) * B :=
      mul_le_mul (by linarith) sB hs0 (by linarith)
    have e2 : (n : ℚ) * (1 + F.u) ^ n * F.eta ≤ n * softPn F n * F.eta :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hn0) het
    rw [hES, softES]
    linarith
  obtain ⟨k1, k2⟩ := abs_le.1 hES'
  -- a lower bound of the sum of the exponentials
  have hA' : softA F shift c A ≤ e.sum := by
    cases shift with
    | false => simpa [softA] using sA
    | true =>
      simp only [softA, ↓reduceIte]
      refine max_le sA ?_
      simp only [softAOk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hAok
      obtain ⟨hmx, -⟩ := hm rfl
      obtain ⟨zk, hzk, hrk⟩ := forall₂_exists_of_mem hz hmx
      obtain ⟨ek, hek, hrek⟩ := forall₂_exists_of_mem he hzk
      simp only [ShiftF, ↓reduceIte, sub_self] at hrk
      obtain ⟨z1, z2⟩ := rnd_bound le_rfl le_rfl hAok.1 hrk
      exact (libExp_bound z1 z2 hAok.2 hrek).1.trans (List.single_le_sum hnonneg ek hek)
  -- each quotient
  simp only [softBoxF]
  refine inBox_gap (G := B - e.sum) (G' := e.sum - A)
    (okq := fun a b => decide (0 ≤ a) && decide (0 ≤ B - b + ES) &&
      addOk P (amax (softQLo B ES a b) (softQHi A (softA F shift c A) ES a b)))
    (fun a b t yi h1 h2 g1 g2 hok hr => ?_) hebox le_rfl le_rfl hqok hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨ha, hC⟩, hadd⟩ := hok
  obtain ⟨q1, q2⟩ := soft_q (S := S) (A := A) (A' := softA F shift c A) ha h1 h2 hC
    (by linarith) (by linarith) (by linarith) hpos
  exact add_bound q1 q2 hadd hr

/-- **The error of the exponential as run**: a result between 0 and `expTop`, within the declared
error of the exact value, then rounded to `P.out`. -/
lemma expF_err {P : Prec} {c lo hi x y : ℚ} (h2 : x ≤ hi) (hok : expOkO P c lo hi = true)
    (hy : ExpF P (some c) x y) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ expTop P.acc c hi ∧
      |(t : ℝ) - Real.exp x| ≤ (libErr P.acc c (expUp hi) : ℚ) ∧
        |y - t| ≤ outErr P (expTop P.acc c hi) := by
  simp only [expOkO, expOkF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hc, hu⟩, he⟩, -⟩, hM⟩, hO⟩ := hok
  obtain ⟨t, ht, hr⟩ := hy
  have hx : Real.exp x ≤ (expUp hi : ℝ) :=
    (Real.exp_le_exp.2 (by exact_mod_cast h2)).trans (le_expUp hi)
  obtain ⟨t0, t1⟩ := ht (hx.trans (by exact_mod_cast hM))
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hu' : (0 : ℝ) ≤ P.acc.u := by exact_mod_cast hu
  have t2 : |(t : ℝ) - Real.exp x| ≤ (libErr P.acc c (expUp hi) : ℚ) := by
    refine t1.trans ?_
    unfold libErr
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hx hu']) hc'
  have t3 : t ≤ expTop P.acc c hi := by
    have := (abs_le.1 t2).2
    have : (t : ℝ) ≤ (expTop P.acc c hi : ℚ) := by unfold expTop; push_cast; linarith
    exact_mod_cast this
  exact ⟨t, t0, t3, t2, out_err (by rw [abs_of_nonneg t0]; exact t3) hO hr⟩

/-- **The exponential as run** lies between `expLoO` and `expHiO`. -/
lemma expF_bound {P : Prec} {c : Option ℚ} {lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : (match c with | some c => expOkO P c lo hi | none => false) = true)
    (hy : ExpF P c x y) : ∃ d, c = some d ∧ expLoO P d lo hi ≤ y ∧ y ≤ expHiO P d lo hi := by
  cases c with
  | none => exact absurd hy id
  | some c =>
    obtain ⟨t, t0, t1, t2, t3⟩ := expF_err h2 hok hy
    have a := abs_le.1 t3
    refine ⟨c, rfl, (downQ_le _).trans ?_, le_trans ?_ (le_upQ _)⟩
    · have hl : (expDn lo : ℝ) ≤ Real.exp x :=
        (expDn_le lo).trans (Real.exp_le_exp.2 (by exact_mod_cast h1))
      have : max 0 (expDn lo - libErr P.acc c (expUp hi)) ≤ t := by
        refine max_le t0 ?_
        have : ((expDn lo - libErr P.acc c (expUp hi) : ℚ) : ℝ) ≤ t := by
          push_cast; linarith [(abs_le.1 t2).1]
        exact_mod_cast this
      linarith [a.1]
    · linarith [a.2]

/-- **A library function of declared accuracy** lies between `optLo` and `optHi`. -/
lemma optF_bound {P : Prec} {c : Option ℚ} {a b : ℚ} {r : ℝ} {y : ℚ} (h1 : (a : ℝ) ≤ r)
    (h2 : r ≤ b) (hok : optOk P c a b = true) (hy : OptF P c r y) :
    optLo P c a b ≤ y ∧ y ≤ optHi P c a b := by
  cases c with
  | none => exact absurd hy id
  | some c => exact lib_bound h1 h2 hok hy

/-- **Exact results rounded one by one** lie in `roundBox`. -/
lemma round_mem {P : Prec} {bs : Array (Array ℚ × Array ℚ)} {op : GOp} {v y : Array ℚ}
    (hv : BoxQ (op.box bs).1 (op.box bs).2 v) (hok : roundOk P bs op = true)
    (hy : List.Forall₂ (AddF P) v.toList y.toList) :
    BoxQ (roundBox P bs op).1 (roundBox P bs op).2 y := by
  simp only [roundOk, Bool.and_eq_true] at hok
  exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => add_bound h1 h2 hok hr) hv hok.2 hy

/-- The exact results over the fractions are those over the real numbers, in the exact box. -/
lemma exact_mem {vals : Array (Array ℚ)} {bs : Array (Array ℚ × Array ℚ)} {op : GOp} {v : Array ℚ}
    (h : ∀ i ∈ reads op, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i))
    (hok : op.ok bs = true) (he : castA v = op.evalR (vals.map castA)) :
    BoxQ (op.box bs).1 (op.box bs).2 v := by
  rw [← boxA_cast, he]
  exact GOp.box_mem op (fun i hi => by rw [node_cast]; exact boxA_cast.2 (h i hi)) hok

lemma mul_cast (vals : Array (Array ℚ)) (a b : ℕ) :
    castA (Array.zipWith (· * ·) (nodeQ vals a) (nodeQ vals b)) =
      (GOp.mul a b).evalR (vals.map castA) := by
  simp only [GOp.evalR, node_cast]
  refine Array.ext (by simp [castA]) fun i h1 h2 => ?_
  simp [castA]

lemma square_cast (vals : Array (Array ℚ)) (s : ℕ) :
    castA ((nodeQ vals s).map fun x => x * x) = (GOp.square s).evalR (vals.map castA) := by
  simp only [GOp.evalR, node_cast]
  refine Array.ext (by simp [castA]) fun i h1 h2 => ?_
  simp [castA]

lemma recip_cast (vals : Array (Array ℚ)) (s : ℕ) :
    castA ((nodeQ vals s).map (1 / ·)) = (GOp.recip s).evalR (vals.map castA) := by
  simp only [GOp.evalR, node_cast]
  refine Array.ext (by simp [castA]) fun i h1 h2 => ?_
  simp [castA]

/-- A box of vectors of fractions, by the entries. -/
lemma boxQ_iff {l u x : Array ℚ} : BoxQ l u x ↔ l.size = x.size ∧ u.size = x.size ∧
    ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j := by
  unfold BoxQ
  rw [inBox_iff]
  simp only [Array.length_toList, at0_toList]

/-- **A softmax by rows, as run**, lies in the box made of those of its rows. -/
lemma softrows_mem {P : Prec} {shift : Bool} {c : ℚ} {n : ℕ} {l u x y : Array ℚ}
    (hx : BoxQ l u x) (hn : 0 < n) (hm : l.size % n = 0)
    (hok : ∀ k < l.size / n, softOkF P shift c (rowAt n l k).toList (rowAt n u k).toList = true)
    (hs : y.size = x.size)
    (hy : ∀ k < x.size / n, SoftF P shift c (rowAt n x k).toList (rowAt n y k).toList) :
    BoxQ (ofRows n l.size fun k =>
        (softBoxF P shift c (rowAt n l k).toList (rowAt n u k).toList).1.toArray)
      (ofRows n l.size fun k =>
        (softBoxF P shift c (rowAt n l k).toList (rowAt n u k).toList).2.toArray) y := by
  obtain ⟨h1, h2, h3⟩ := boxQ_iff.1 hx
  refine boxQ_iff.2 ⟨by rw [ofRows_size, h1, hs], by rw [ofRows_size, h1, hs], fun j => ?_⟩
  rw [at0_ofRows, at0_ofRows]
  split_ifs with hj
  · have hk : j / n < l.size / n := by
      rw [Nat.div_lt_iff_lt_mul hn, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)]
      exact hj
    have hrow : BoxQ (rowAt n l (j / n)) (rowAt n u (j / n)) (rowAt n x (j / n)) :=
      boxQ_iff.2 ⟨by simp [rowAt], by simp [rowAt], fun t => by
        simp only [rowAt, at0_rangeMap]
        split_ifs
        · exact h3 _
        · exact ⟨le_rfl, le_rfl⟩⟩
    have := soft_mem hrow (hok _ hk) (hy _ (h1 ▸ hk))
    have := ((inBox_iff _ _ _).1 this).2.2 (j % n)
    have e : (rowAt n y (j / n)).toList.getD (j % n) 0 = at0 y j := by
      rw [at0_toList]
      simp only [rowAt, at0_rangeMap, ite_eq_left (Nat.mod_lt j hn)]
      rw [mul_comm, Nat.div_add_mod]
    rw [e] at this
    simpa [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this
  · rw [at0_eq, dite_eq_right_of_eq_false (eq_false (by omega))]
    exact ⟨le_rfl, le_rfl⟩

/-- **One operation, as run in floating point**: if every node before it lies in its box and
its conditions hold, every output it may give lies in the propagated box. -/
theorem GOp.boxF_mem (P : Prec) (L : Lib) (op : GOp) {vals : Array (Array ℚ)}
    {bs : Array (Array ℚ × Array ℚ)}
    (h : ∀ i ∈ reads op, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i))
    (hok : op.okF P L bs = true) {y : Array ℚ} (hy : op.RunF P L vals y) :
    BoxQ (op.boxF P L bs).1 (op.boxF P L bs).2 y := by
  cases op with
  | affine s rows b =>
    exact rows_memS (h s (by simp [reads])).at0 rows.toList b.toList y.toList hok hy
  | relu s =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.boxF, BoxQ, Array.toList_map]
    exact inBox_map_mono (fun _ _ hab => max_le_max le_rfl hab) (h s (by simp [reads]))
  | leaky s a =>
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => leaky_bound h1 h2 hok hr)
      (h s (by simp [reads])) hok hy
  | add a b =>
    simp only [GOp.okF, Bool.and_eq_true] at hok
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => add_bound h1 h2 hok hr)
      (inBox_add (h a (by simp [reads])) (h b (by simp [reads]))) hok.2 hy
  | maxpool s groups =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.boxF, BoxQ, Array.toList_map]
    exact inBox_maxpool (h s (by simp [reads])).at0 groups.toList
  | sigmoid s =>
    simp only [GOp.okF, Bool.and_eq_true] at hok
    simp only [GOp.boxF, BoxQ, List.toList_toArray]
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => sig_bound h1 h2 hok hr)
      (h s (by simp [reads])) hok.2 hy
  | tanh s =>
    simp only [GOp.okF, Bool.and_eq_true] at hok
    simp only [GOp.boxF, BoxQ, List.toList_toArray]
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => tanh_bound h1 h2 hok hr)
      (h s (by simp [reads])) hok.2 hy
  | softmax s =>
    simp only [GOp.okF] at hok
    simp only [GOp.RunF] at hy
    simp only [GOp.boxF]
    rcases hc : L.exp with _ | c <;> simp only [hc, Bool.false_eq_true] at hok hy ⊢
    simp only [BoxQ]
    exact soft_mem (h s (by simp [reads])) hok hy
  | softrows s n =>
    simp only [GOp.okF] at hok
    simp only [GOp.RunF] at hy
    simp only [GOp.boxF]
    rcases hc : L.exp with _ | c <;> simp only [hc, Bool.false_eq_true] at hok hy ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hok
    exact softrows_mem (h s (by simp [reads])) hok.1.1 hok.2 hok.1.2 hy.1 hy.2
  | mul a b =>
    have hok' := hok
    simp only [GOp.okF, roundOk, Bool.and_eq_true] at hok'
    exact round_mem (exact_mem h hok'.1 (mul_cast vals a b)) hok hy
  | square s =>
    have hok' := hok
    simp only [GOp.okF, roundOk, Bool.and_eq_true] at hok'
    exact round_mem (exact_mem h hok'.1 (square_cast vals s)) hok hy
  | recip s =>
    have hok' := hok
    simp only [GOp.okF, roundOk, Bool.and_eq_true] at hok'
    exact round_mem (exact_mem h hok'.1 (recip_cast vals s)) hok hy
  | exp s =>
    simp only [GOp.okF] at hok
    simp only [GOp.RunF] at hy
    simp only [GOp.boxF]
    rcases hc : L.exp with _ | c <;> simp only [hc, Bool.false_eq_true] at hok hy ⊢
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => by
      obtain ⟨d, hd, hb⟩ := expF_bound (c := some c) h1 h2 hok hr
      obtain rfl := Option.some.inj hd
      exact hb) (h s (by simp [reads])) hok hy
  | sin s =>
    simp only [GOp.RunF] at hy
    refine inBox_elem (R := fun (a : ℚ) b => OptF P L.sin (Real.sin a) b)
      (fun lo hi x y h1 h2 hok hr => ?_) (h s (by simp [reads])) hok hy
    have hm := TrigLine.sin_mem (l := lo) (u := hi) (z := x) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    exact optF_bound hm.1 hm.2 hok hr
  | cos s =>
    simp only [GOp.RunF] at hy
    refine inBox_elem (R := fun (a : ℚ) b => OptF P L.cos (Real.cos a) b)
      (fun lo hi x y h1 h2 hok hr => ?_) (h s (by simp [reads])) hok hy
    have hm := TrigLine.cos_mem (l := lo) (u := hi) (z := x) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    exact optF_bound hm.1 hm.2 hok hr

/-- One step of the runs: pushing an operation's output and its box keeps every node in its
box. -/
lemma push_memF (P : Prec) (L : Lib) (op : GOp) {vals : Array (Array ℚ)}
    {bs : Array (Array ℚ × Array ℚ)} (hs : vals.size = bs.size)
    (h : ∀ i, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i)) (hok : op.okF P L bs = true)
    {y : Array ℚ} (hy : op.RunF P L vals y) (i : ℕ) :
    BoxQ (nodeB (bs.push (op.boxF P L bs)) i).1 (nodeB (bs.push (op.boxF P L bs)) i).2
      (nodeQ (vals.push y) i) := by
  unfold nodeB nodeQ
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.getElem?_push]
  by_cases hi : i = bs.size
  · subst hi
    simp only [↓reduceIte, hs, Option.getD_some]
    exact op.boxF_mem P L (fun i _ => h i) hok hy
  · have hi' : ¬ i = vals.size := by omega
    simp only [hi, hi', ↓reduceIte]
    have := h i
    unfold nodeB nodeQ at this
    rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at this

/-- The flag of the propagation only goes from true to false. -/
lemma gStepF_flag (P : Prec) (L : Lib) :
    ∀ (ops : List GOp) (r : Bool × Array (Array ℚ × Array ℚ)),
    (ops.foldl (gStepF P L) r).1 = true → r.1 = true
  | [], _, h => h
  | op :: ops, r, h => by
    have := gStepF_flag P L ops _ h
    simp only [gStepF, Bool.and_eq_true] at this
    exact this.1

/-- **Every node lies in its box**: along a run of the operations in floating point, if every
one met its conditions. -/
theorem gRunF_mem (P : Prec) (L : Lib) : ∀ (ops : List GOp) (vals out : Array (Array ℚ))
    (r : Bool × Array (Array ℚ × Array ℚ)), vals.size = r.2.size →
    (∀ i, BoxQ (nodeB r.2 i).1 (nodeB r.2 i).2 (nodeQ vals i)) →
    (ops.foldl (gStepF P L) r).1 = true → GRunF P L ops vals out →
    ∀ i, BoxQ (nodeB (ops.foldl (gStepF P L) r).2 i).1
      (nodeB (ops.foldl (gStepF P L) r).2 i).2 (nodeQ out i)
  | [], _, _, _, _, h, _, hrun => by simp only [GRunF] at hrun; subst hrun; exact h
  | op :: ops, vals, out, r, hs, h, hok, hrun => by
    obtain ⟨y, hy, hrun⟩ := hrun
    simp only [List.foldl_cons] at hok ⊢
    have h1 := gStepF_flag P L ops _ hok
    simp only [gStepF, Bool.and_eq_true] at h1
    exact gRunF_mem P L ops _ out _ (by simp [gStepF, hs]) (push_memF P L op hs h h1.2 hy) hok
      hrun

/-- **Every input in the box gives, in floating point, outputs in the propagated box**,
whatever the roundings the model allows and the order of the sums, if every operation met its
conditions. -/
theorem gEvalF_mem_gBoundsF (P : Prec) (L : Lib) (ops : List GOp) {l u x y : Array ℚ}
    (hx : BoxQ l u x) (hok : (gBoundsF P L ops l u).1 = true) (hy : GEvalF P L ops x y) :
    BoxQ (gBoundsF P L ops l u).2.1 (gBoundsF P L ops l u).2.2 y := by
  obtain ⟨vals, hrun, rfl⟩ := hy
  have h0 : ∀ i, BoxQ (nodeB #[(l, u)] i).1 (nodeB #[(l, u)] i).2 (nodeQ #[x] i) := by
    intro i
    rcases i with _ | i
    · exact hx
    · simp [nodeB, nodeQ, BoxQ, InBox]
  exact gRunF_mem P L ops #[x] vals (true, #[(l, u)]) rfl h0 hok hrun ops.length

/-- **Bounds by cells, in floating point**: if every cell passes its checks and its propagated
box lies inside `[A, B]`, every input in the box `[l, u]` gives, in floating point, outputs in
`[A, B]`. -/
theorem gEvalF_mem_of_cells (P : Prec) (L : Lib) (ops : List GOp) {l u A B : List ℚ}
    {ks : List ℕ} (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gBoundsF P L ops c.1.toArray c.2.toArray).1 = true ∧
      Within (gBoundsF P L ops c.1.toArray c.2.toArray).2.1.toList
        (gBoundsF P L ops c.1.toArray c.2.toArray).2.2.toList A B)
    {x : List ℚ} {y : Array ℚ} (hx : InBox l u x) (hy : GEvalF P L ops x.toArray y) :
    InBox A B y.toList := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact InBox.mono (h c hc).2 (gEvalF_mem_gBoundsF P L ops hcx (h c hc).1 hy)

end NeuralNet

end Englib
