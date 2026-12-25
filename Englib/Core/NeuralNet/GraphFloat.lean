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
- the sigmoid, tanh and softmax: **no model** (`False`), and the checks refuse them
  (`GOp.okF`): their value in floating point depends on a library's exponential, whose accuracy
  is not proved here.

**The bound.** Boxes go through the operations as in `Graph`, each widened by a bound on its
rounding error: `rowErr` of `Rounded` for an affine row (`neuron_mem`), `u M + η` per rounding
for sums and leaky ReLUs (`addErr`), `M` a bound on the magnitude of the exact result. The checks
also make sure no exact result of a rounding exceeds the largest number of its format (no
overflow).

## Main definitions

* `NeuralNet.GOp.RunF`, `NeuralNet.GRunF`, `NeuralNet.GEvalF`: the graph as run in floating
  point, as relations (a run may round either way).
* `NeuralNet.BoxQ`: a vector of rationals in a box, entry by entry.

## Main statements

* `NeuralNet.GOp.boxF_mem`: one operation as run maps its boxes into the propagated box.
* `NeuralNet.gEvalF_mem_gBoundsF`: **every input in the box gives, in floating point, outputs
  in the propagated box**, whatever the roundings and the order of the sums.
* `NeuralNet.gEvalF_mem_of_cells`: the same on a split of the box.

## Implementation notes

Values are rationals: every floating-point number is one. The model of the format is that of
`Rounded` (rounding to nearest in a binary format meets it: `Float.rounds_roundRaw`). Not
modelled: other rounding directions, compilers that change the operations (fusing a sum into a
convolution in another order is covered; an approximate reciprocal is not), and operations other
than these. Whether the deployed program does what the model says is evidence the checker cannot
give.

## Tags

neural network, convolution, residual network, max pooling, leaky ReLU, floating point,
rounding error, IEEE 754, interval bound propagation

## Summary

- Contents: network graphs (sparse affine maps, ReLU, leaky ReLU, sums, max pooling) run in
  floating point, mixed precision
- Results: **every input in a box gives, in floating point, an output within the computed
  bounds**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt Rounds qabs upQ downQ qabs_eq le_upQ downQ_le)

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

/-- **The meaning of an operation run in floating point** with the precisions `P`: `y` may be its
output, from the vectors of the nodes before it. The sigmoid, tanh and softmax have no model
(`False`); the checks refuse them. -/
def GOp.RunF (P : Prec) (vals : Array (Array ℚ)) : GOp → Array ℚ → Prop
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
  | .sigmoid _, _ | .tanh _, _ | .softmax _, _ => False

/-- `out` may be the vectors of all the nodes, the operations run in floating point after the
nodes `vals`. -/
def GRunF (P : Prec) : List GOp → Array (Array ℚ) → Array (Array ℚ) → Prop
  | [], vals, out => out = vals
  | op :: ops, vals, out => ∃ y, op.RunF P vals y ∧ GRunF P ops (vals.push y) out

/-- `y` may be the output of the network graph at the input `x`, run in floating point with the
precisions `P`: the vector of its last node. -/
def GEvalF (P : Prec) (ops : List GOp) (x y : Array ℚ) : Prop :=
  ∃ vals, GRunF P ops #[x] vals ∧ y = nodeQ vals ops.length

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

/-- **One entry of a leaky ReLU, as run**: between `leakyLoF` and `leakyHiF`, if
`leakyOkF`. -/
lemma leaky_bound {P : Prec} {a lo hi x y : ℚ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hok : leakyOkF P a lo hi = true) (hy : LeakyF P a x y) :
    leakyLoF P a lo hi ≤ y ∧ y ≤ leakyHiF P a lo hi := by
  obtain ⟨m1, m2⟩ := leakyR_mem (a := a) h1 h2
  unfold leakyLoF leakyHiF
  cases hk : leakyExact a
  · simp only [leakyOkF, hk, Bool.false_or] at hok
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hE0 : 0 ≤ leakyErr P a lo := by
      unfold leakyErr
      split_ifs
      · exact addErr_nonneg (by rw [qabs_eq]; exact abs_nonneg _) hok
      · exact le_rfl
    have err : |y - leakyR a x| ≤ leakyErr P a lo := by
      rcases hy.cases with hy | ⟨-, hx, e, hr⟩
      · rw [hy, sub_self, abs_zero]; exact hE0
      · have hlo : lo < 0 := lt_of_le_of_lt h1 hx
        have hax : |a * x| ≤ qabs (a * lo) := by
          rw [qabs_eq, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_le_abs_of_nonpos hx.le h1) (abs_nonneg a)
        simp only [leakyErr, hlo, ↓reduceIte, e]
        exact addF_err hax hok hr
    have := abs_le.1 err
    exact ⟨(downQ_le _).trans (by linarith), le_trans (by linarith) (le_upQ _)⟩
  · simp only [↓reduceIte]
    rcases hy.cases with hy | ⟨hk', -⟩
    · rw [hy]; exact ⟨m1, m2⟩
    · rw [hk] at hk'; exact absurd hk' (by decide)

/-- **One operation, as run in floating point**: if every node before it lies in its box and
its conditions hold, every output it may give lies in the propagated box. -/
theorem GOp.boxF_mem (P : Prec) (op : GOp) {vals : Array (Array ℚ)}
    {bs : Array (Array ℚ × Array ℚ)}
    (h : ∀ i, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i)) (hok : op.okF P bs = true)
    {y : Array ℚ} (hy : op.RunF P vals y) : BoxQ (op.boxF P bs).1 (op.boxF P bs).2 y := by
  cases op with
  | affine s rows b =>
    exact rows_memS (h s).at0 rows.toList b.toList y.toList hok hy
  | relu s =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.boxF, BoxQ, Array.toList_map]
    exact inBox_map_mono (fun _ _ hab => max_le_max le_rfl hab) (h s)
  | leaky s a =>
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => leaky_bound h1 h2 hok hr) (h s) hok hy
  | add a b =>
    simp only [GOp.okF, Bool.and_eq_true] at hok
    exact inBox_elem (fun _ _ _ _ h1 h2 hok hr => add_bound h1 h2 hok hr)
      (inBox_add (h a) (h b)) hok.2 hy
  | maxpool s groups =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.boxF, BoxQ, Array.toList_map]
    exact inBox_maxpool (h s).at0 groups.toList
  | sigmoid _ | tanh _ | softmax _ => simp [GOp.okF] at hok

/-- One step of the runs: pushing an operation's output and its box keeps every node in its
box. -/
lemma push_memF (P : Prec) (op : GOp) {vals : Array (Array ℚ)}
    {bs : Array (Array ℚ × Array ℚ)} (hs : vals.size = bs.size)
    (h : ∀ i, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i)) (hok : op.okF P bs = true)
    {y : Array ℚ} (hy : op.RunF P vals y) (i : ℕ) :
    BoxQ (nodeB (bs.push (op.boxF P bs)) i).1 (nodeB (bs.push (op.boxF P bs)) i).2
      (nodeQ (vals.push y) i) := by
  unfold nodeB nodeQ
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.getElem?_push]
  by_cases hi : i = bs.size
  · subst hi
    simp only [↓reduceIte, hs, Option.getD_some]
    exact op.boxF_mem P h hok hy
  · have hi' : ¬ i = vals.size := by omega
    simp only [hi, hi', ↓reduceIte]
    have := h i
    unfold nodeB nodeQ at this
    rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at this

/-- The flag of the propagation only goes from true to false. -/
lemma gStepF_flag (P : Prec) : ∀ (ops : List GOp) (r : Bool × Array (Array ℚ × Array ℚ)),
    (ops.foldl (gStepF P) r).1 = true → r.1 = true
  | [], _, h => h
  | op :: ops, r, h => by
    have := gStepF_flag P ops _ h
    simp only [gStepF, Bool.and_eq_true] at this
    exact this.1

/-- **Every node lies in its box**: along a run of the operations in floating point, if every
one met its conditions. -/
theorem gRunF_mem (P : Prec) : ∀ (ops : List GOp) (vals out : Array (Array ℚ))
    (r : Bool × Array (Array ℚ × Array ℚ)), vals.size = r.2.size →
    (∀ i, BoxQ (nodeB r.2 i).1 (nodeB r.2 i).2 (nodeQ vals i)) →
    (ops.foldl (gStepF P) r).1 = true → GRunF P ops vals out →
    ∀ i, BoxQ (nodeB (ops.foldl (gStepF P) r).2 i).1 (nodeB (ops.foldl (gStepF P) r).2 i).2
      (nodeQ out i)
  | [], _, _, _, _, h, _, hrun => by simp only [GRunF] at hrun; subst hrun; exact h
  | op :: ops, vals, out, r, hs, h, hok, hrun => by
    obtain ⟨y, hy, hrun⟩ := hrun
    simp only [List.foldl_cons] at hok ⊢
    have h1 := gStepF_flag P ops _ hok
    simp only [gStepF, Bool.and_eq_true] at h1
    exact gRunF_mem P ops _ out _ (by simp [gStepF, hs]) (push_memF P op hs h h1.2 hy) hok hrun

/-- **Every input in the box gives, in floating point, outputs in the propagated box**,
whatever the roundings the model allows and the order of the sums, if every operation met its
conditions. -/
theorem gEvalF_mem_gBoundsF (P : Prec) (ops : List GOp) {l u x y : Array ℚ} (hx : BoxQ l u x)
    (hok : (gBoundsF P ops l u).1 = true) (hy : GEvalF P ops x y) :
    BoxQ (gBoundsF P ops l u).2.1 (gBoundsF P ops l u).2.2 y := by
  obtain ⟨vals, hrun, rfl⟩ := hy
  have h0 : ∀ i, BoxQ (nodeB #[(l, u)] i).1 (nodeB #[(l, u)] i).2 (nodeQ #[x] i) := by
    intro i
    rcases i with _ | i
    · exact hx
    · simp [nodeB, nodeQ, BoxQ, InBox]
  exact gRunF_mem P ops #[x] vals (true, #[(l, u)]) rfl h0 hok hrun ops.length

/-- **Bounds by cells, in floating point**: if every cell passes its checks and its propagated
box lies inside `[A, B]`, every input in the box `[l, u]` gives, in floating point, outputs in
`[A, B]`. -/
theorem gEvalF_mem_of_cells (P : Prec) (ops : List GOp) {l u A B : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gBoundsF P ops c.1.toArray c.2.toArray).1 = true ∧
      Within (gBoundsF P ops c.1.toArray c.2.toArray).2.1.toList
        (gBoundsF P ops c.1.toArray c.2.toArray).2.2.toList A B)
    {x : List ℚ} {y : Array ℚ} (hx : InBox l u x) (hy : GEvalF P ops x.toArray y) :
    InBox A B y.toList := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact InBox.mono (h c hc).2 (gEvalF_mem_gBoundsF P ops hcx (h c hc).1 hy)

end NeuralNet

end Englib
