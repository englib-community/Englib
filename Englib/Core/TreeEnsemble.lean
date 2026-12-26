/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.TreeEnsemble.Defs
public import Englib.Core.NeuralNet.FloatGap

/-!
# Ensembles of decision trees: bounds, winners and trends over a box

Most models of tabular data in industry are sums of decision trees: random forests, gradient
boosting (XGBoost, LightGBM). This module proves what such a model does **for every input of a
box**: a linear claim on its outputs, one output always above another, a trend ("raising the
pressure never lowers the risk"), in exact arithmetic and as a program computes it.

**The model** (`Model`). A tree tests one input against a threshold (a *cut*) at each node and ends
at a leaf, a number. An input goes left when it is below the cut (`Law.lt`, the rule of XGBoost), or
at most the cut (`Law.le`, the rule of LightGBM); a missing value goes to the side that the node
names. Output `c` is `(base c + Σ (the leaves of its trees)) / divisor`.

**Places.** A tree reads an input only through the number of cuts it has passed, its *place*
(`eval_eq_at`). So a box of real inputs becomes a finite box of whole numbers, and every
comparison after that is one of small whole numbers.

**A bound.** The sum of the largest leaves that each tree can reach in a box bounds the sum of the
trees. That is loose, since no input need reach all these leaves together. The exact maximum
is hard to find (the problem is NP-complete, Kantchelian et al. 2016), but a program can search for
it by splitting the box at the cuts, and the splits are the proof (`Splits`): on each part of the
box, the trees lose the branches that cannot be reached and the bound falls. Any splits give a
true bound (`Splits.check_sound`), so the search is not trusted.

**A trend** needs no split of the values of the input that rises. When input `j` passes from
one place to the next, a tree changes only if it tests that very cut, and its change is again a tree
over the other inputs (`Tree.diff`, `Tree.diff_at`). So the trend holds if, for each cut of input
`j` inside the box, the sum of these changes keeps its sign: a bound as above, with the few trees
that hold that cut. Often each tree follows the trend alone (as with the monotone constraints of the
libraries). This needs no search at all, and the trend then survives rounding exactly
(`Model.trend_monotone`).

**Rounding.** `Model.Runs` describes the program: it adds a base value and the leaves in a
floating-point format, in any order and grouping (`Float.TSum`), and divides if there is a divisor.
The error bound (`outErr_sound`) is taken off the room of each claim.

## Main definitions

* `TreeEnsemble.Tree`, `TreeEnsemble.Model`, `TreeEnsemble.Range`: trees, ensembles, boxes.
* `TreeEnsemble.Model.output`, `TreeEnsemble.Model.Runs`: an output, exact and as run.
* `TreeEnsemble.Splits.check`, `TreeEnsemble.stepOk`, `TreeEnsemble.Model.check`: the checks.

## Main statements

* `TreeEnsemble.Model.claim_holds`: **every input of the box meets every claim**, as run.
* `TreeEnsemble.Model.trend_holds`, `TreeEnsemble.Model.trend_runs`: **a trend**, exact and as run.
* `TreeEnsemble.Model.trend_monotone`: **a trend of each tree alone holds as run, with no
  tolerance**, for a program that adds in a fixed order with a monotone rounding.
* `TreeEnsemble.InBox.rounded`: inputs that the program rounds first stay in the box.

## Implementation notes

The leaves are turned into natural numbers in a common unit, rounded up (`Tree.toI`): the check adds
and compares machine words. The unit is exact whenever the numbers are short enough.

Not covered: categorical splits (sets of values), leaves that are linear functions, vector
leaves, claims that link the output to the inputs (`output ≤ a · x`), boxes cut by constraints
between inputs, and the link functions after the sum (the sigmoid is increasing, so a claim on a
probability is a claim on the sum at another bound).

## References

* [A. Kantchelian, J. D. Tygar, A. Joseph, *Evasion and hardening of tree ensemble classifiers*,
  ICML 2016, arXiv:1509.07892][kantchelian2016]
* [H. Chen et al., *Robustness verification of tree-based models*, NeurIPS 2019,
  arXiv:1906.03849][chen2019trees]

## Tags

decision tree, random forest, gradient boosting, monotonicity, robustness, branch and bound

## Summary

- Contents: decision trees, random forests and boosted ensembles over a box of inputs, exact or
  run in floating point, with missing values
- Results: **linear claims, one output above another, and trends, proved for every input of the
  box** by splits of the box
-/

@[expose] public section

namespace Englib

namespace TreeEnsemble

open _root_.Englib.Float (Fmt Rounds TSum qabs powUp upQ qabs_eq le_upQ pow_le_inv)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### What the model computes -/

/-- An input `v` goes left at the cut `c`. -/
def Law.Left (law : Law) (v : K) (c : ℚ) : Prop :=
  match law with
  | .lt => v < c
  | .le => v ≤ c

open Classical in
/-- **The value of a tree** on the input `x` (`none`: a missing value). -/
noncomputable def Tree.eval (law : Law) (cuts : Array (Array ℚ)) (x : ℕ → Option K) : Tree → ℚ
  | .leaf v => v
  | .node j k ml l r =>
    if (match x j with
      | none => ml = true
      | some v => law.Left v ((cuts.getD j #[]).getD k 0))
    then l.eval law cuts x else r.eval law cuts x

/-- The values of the trees of output `c` on the input `x`, in the order of the model. -/
noncomputable def Model.leaves (M : Model) (x : ℕ → Option K) (c : ℕ) : List ℚ :=
  (M.trees.filter fun p => p.1 = c).map fun p => p.2.eval M.law M.cuts x

/-- **The output `c` of the ensemble** on the input `x`, in exact arithmetic. -/
noncomputable def Model.output (M : Model) (x : ℕ → Option K) (c : ℕ) : ℚ :=
  (M.base.getD c 0 + (M.leaves x c).sum) / M.divisor

/-- The input `v` lies in the range `r`. -/
def Range.Has (r : Range) : Option K → Prop
  | none => r.miss ≠ .never
  | some v => r.miss ≠ .always ∧ (∀ q ∈ r.lo, ((q : ℚ) : K) ≤ v) ∧ ∀ q ∈ r.hi, v ≤ ((q : ℚ) : K)

/-- The input `x` lies in the box: each of its values lies in its range. -/
def InBox (box : Array Range) (x : ℕ → Option K) : Prop :=
  ∀ (j : ℕ) (r : Range), box[j]? = some r → r.Has (x j)

/-- `y` may be what a program gives for `Σ l / D`: exactly (`F = none`), or adding the terms in the
format `F`, in any order and grouping, each addition rounded, then dividing by `D` (not at all if
that is 1), rounded too. -/
def SumRuns (F : Option Fmt) (D : ℕ) (l : List ℚ) (y : ℚ) : Prop :=
  match F with
  | none => y = l.sum / D
  | some F => ∃ s, TSum F l s ∧ if D = 1 then y = s else Rounds F (s / D) y

/-- **`y` may be the output `c` of the program** on the input `x`: a base value within `e c` of the
model's and the values of the trees, summed and divided by the divisor as `SumRuns` says. -/
def Model.Runs (M : Model) (F : Option Fmt) (e : Array ℚ) (x : ℕ → Option K) (c : ℕ) (y : ℚ) :
    Prop :=
  ∃ b : ℚ, |b - M.base.getD c 0| ≤ e.getD c 0 ∧ SumRuns F M.divisor (b :: M.leaves x c) y

/-! ### Places -/

omit [IsStrictOrderedRing K] in
/-- Going left is decided the same way on a fraction and by the checker. -/
lemma Law.leftQ_iff (law : Law) (v c : ℚ) : law.leftQ v c = true ↔ law.Left v c := by
  cases law <;> simp [Law.leftQ, Law.Left]

open Classical in
/-- The place of `v` among the cuts `cs`: how many send it right. -/
noncomputable def rank (law : Law) (cs : List ℚ) (v : K) : ℕ :=
  cs.countP fun c => decide (¬ law.Left v c)

/-- The place of a fraction is the one the checker computes. -/
lemma rankQ_eq (law : Law) (cs : Array ℚ) (q : ℚ) :
    rankQ law cs q = rank law cs.toList ((q : ℚ) : K) := by
  unfold rankQ rank
  refine List.countP_congr fun c _ => ?_
  have h : law.Left ((q : ℚ) : K) c ↔ law.Left q c := by
    cases law <;> simp [Law.Left]
  simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, h, law.leftQ_iff]

omit [IsStrictOrderedRing K] in
/-- A larger input has passed at least as many cuts. -/
lemma rank_mono (law : Law) (cs : List ℚ) {v w : K} (h : v ≤ w) :
    rank law cs v ≤ rank law cs w := by
  classical
  refine List.countP_mono_left fun c _ hc => ?_
  simp only [decide_eq_true_eq] at hc ⊢
  refine fun hw => hc ?_
  cases law
  · exact lt_of_le_of_lt h hw
  · exact le_trans h hw

omit [IsStrictOrderedRing K] in
/-- An input passes at most all the cuts. -/
lemma rank_le (law : Law) (cs : List ℚ) (v : K) : rank law cs v ≤ cs.length :=
  List.countP_le_length

/-- The checker's test of the order of the cuts. -/
lemma pairwise_of_increasing : ∀ {l : List ℚ}, increasing l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_increasing h.2
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.1 ih).1 c hc)

/-- **Going left is a comparison of places**: with increasing cuts, `v` goes left at cut `k`
exactly when it has passed at most `k` cuts. -/
lemma left_iff_rank (law : Law) (v : K) : ∀ {cs : List ℚ} (_ : cs.Pairwise (· < ·)) {k : ℕ}
    (hk : k < cs.length), law.Left v cs[k] ↔ rank law cs v ≤ k
  | [], _, k, hk => absurd hk (by simp)
  | c :: cs, hp, k, hk => by
    classical
    obtain ⟨hc, hp'⟩ := List.pairwise_cons.1 hp
    by_cases h : law.Left v c
    · have h0 : rank law (c :: cs) v = 0 := by
        refine List.countP_eq_zero.2 fun d hd => ?_
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        rcases List.mem_cons.1 hd with rfl | hd
        · exact h
        · have hcd : ((c : ℚ) : K) < d := by exact_mod_cast hc d hd
          cases law
          · exact lt_trans h hcd
          · exact (lt_of_le_of_lt h hcd).le
      rw [h0]
      refine iff_of_true ?_ (Nat.zero_le _)
      cases k with
      | zero => exact h
      | succ k =>
        have hcd : ((c : ℚ) : K) < cs[k]'(by simpa using hk) := by
          exact_mod_cast hc _ (List.getElem_mem _)
        cases law
        · exact lt_trans h hcd
        · exact (lt_of_le_of_lt h hcd).le
    · have h1 : rank law (c :: cs) v = rank law cs v + 1 := by
        unfold rank
        rw [List.countP_cons_of_pos (by simpa using h)]
      rw [h1]
      cases k with
      | zero => exact iff_of_false h (by omega)
      | succ k =>
        have := left_iff_rank law v hp' (k := k) (by simpa using hk)
        simpa using this

/-- The places of the input `x`. -/
noncomputable def places (M : Model) (x : ℕ → Option K) (j : ℕ) : Option ℕ :=
  (x j).map (rank M.law (M.cuts.getD j #[]).toList)

/-- **A tree depends on its input only through the places** (`Tree.at`). -/
lemma eval_eq_at (M : Model) (hc : ∀ cs ∈ M.cuts, increasing cs.toList = true)
    (x : ℕ → Option K) : ∀ t : Tree, t.ok M.cuts = true →
    t.eval M.law M.cuts x = t.at (places M x)
  | .leaf v, _ => rfl
  | .node j k ml l r, h => by
    simp only [Tree.ok, Bool.and_eq_true] at h
    obtain ⟨⟨hj, hl⟩, hr⟩ := h
    simp only [Tree.eval, Tree.at, eval_eq_at M hc x l hl, eval_eq_at M hc x r hr]
    congr 1
    cases hcs : M.cuts[j]? with
    | none => simp [hcs] at hj
    | some cs =>
      simp only [hcs, decide_eq_true_eq] at hj
      have hget : M.cuts.getD j #[] = cs := by simp [Array.getD_eq_getD_getElem?, hcs]
      have hinc := pairwise_of_increasing (hc cs (Array.mem_of_getElem? hcs))
      cases hx : x j with
      | none => simp [places, goes, hx]
      | some v =>
        have := left_iff_rank M.law v hinc (k := k) (by simpa using hj)
        simp only [places, goes, hx, hget, Option.map_some, decide_eq_true_eq, eq_iff_iff]
        rw [← this]
        simp [Array.getD_eq_getD_getElem?, hj]

/-! ### Sets of places -/

/-- The place `v` lies in the set. -/
def Dom.Has (d : Dom) : Option ℕ → Prop
  | none => d.miss = true
  | some m => d.lo ≤ m ∧ m ≤ d.hi

/-- The places `n` lie in the box `B`. -/
def InDoms (B : Array Dom) (n : ℕ → Option ℕ) : Prop :=
  ∀ (j : ℕ) (d : Dom), B[j]? = some d → d.Has (n j)

lemma Dom.Has.left {d : Dom} {k : ℕ} {ml : Bool} {v : Option ℕ} (h : d.Has v)
    (hg : goes k ml v = true) : (d.left k ml).Has v ∧ d.canL k ml = true := by
  cases v with
  | none => simp_all [Dom.Has, goes, Dom.left, Dom.canL]
  | some m =>
    simp only [Dom.Has, goes, decide_eq_true_eq, Dom.left, Dom.canL, Bool.or_eq_true,
      Bool.and_eq_true] at *
    omega

lemma Dom.Has.right {d : Dom} {k : ℕ} {ml : Bool} {v : Option ℕ} (h : d.Has v)
    (hg : goes k ml v = false) : (d.right k ml).Has v ∧ d.canR k ml = true := by
  cases v with
  | none => simp_all [Dom.Has, goes, Dom.right, Dom.canR]
  | some m =>
    simp only [Dom.Has, goes, decide_eq_false_iff_not, Dom.right, Dom.canR, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at *
    omega

/-- A place of the box lies in the set of its input. -/
lemma InDoms.has {B : Array Dom} {n : ℕ → Option ℕ} (h : InDoms B n) {j : ℕ} {d : Dom}
    (hj : B[j]? = some d) : d.Has (n j) := h j d hj

/-- Narrowing one input of the box. -/
lemma InDoms.set {B : Array Dom} {n : ℕ → Option ℕ} (h : InDoms B n) {j : ℕ} {d : Dom}
    (hd : d.Has (n j)) : InDoms (B.set! j d) n := by
  intro i e he
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at he
  split at he
  · rename_i hij
    subst hij
    split at he
    · cases he; exact hd
    · cases he
  · exact h i e he

/-- **A box of inputs is a box of places.** -/
lemma InBox.doms {M : Model} {box : Array Range} {x : ℕ → Option K} (h : InBox box x) :
    InDoms (doms M box) (places M x) := by
  intro j d hd
  simp only [TreeEnsemble.doms, Array.getElem?_mapIdx, Option.map_eq_some_iff] at hd
  obtain ⟨r, hr, rfl⟩ := hd
  have hx := h j r hr
  simp only [places]
  cases hv : x j with
  | none =>
    rw [hv] at hx
    simp only [Range.Has] at hx
    simp only [Option.map_none, Dom.Has, Range.dom]
    cases hm : r.miss <;> simp_all
  | some v =>
    rw [hv] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have key : (r.dom M.law (M.cuts.getD j #[])).lo =
          (r.lo.map (rankQ M.law (M.cuts.getD j #[]))).getD 0 ∧
        (r.dom M.law (M.cuts.getD j #[])).hi =
          (r.hi.map (rankQ M.law (M.cuts.getD j #[]))).getD (M.cuts.getD j #[]).size := by
      unfold Range.dom
      cases hm : r.miss <;> simp_all
    simp only [Option.map_some, Dom.Has, key]
    constructor
    · cases hl : r.lo with
      | none => simp
      | some q =>
        simp only [Option.map_some, Option.getD_some, rankQ_eq (K := K)]
        exact rank_mono _ _ (h2 q hl)
    · cases hl : r.hi with
      | none => simpa using rank_le M.law (M.cuts.getD j #[]).toList v
      | some q =>
        simp only [Option.map_some, Option.getD_some, rankQ_eq (K := K)]
        exact rank_mono _ _ (h3 q hl)

/-! ### Trees in a box -/

/-- Pruning does not change the value of a tree in the box. -/
lemma Tree.prune_at {n : ℕ → Option ℕ} : ∀ (t : Tree) {B : Array Dom}, InDoms B n →
    (t.prune B).at n = t.at n
  | .leaf _, _, _ => rfl
  | .node j k ml l r, B, h => by
    unfold Tree.prune
    cases hB : B[j]? with
    | none => simp only [Tree.at, l.prune_at h, r.prune_at h]
    | some d =>
      have hd := h.has hB
      dsimp only
      cases hg : goes k ml (n j) with
      | true =>
        obtain ⟨h1, h2⟩ := hd.left hg
        have h3 := l.prune_at h
        have h4 := l.prune_at (h.set h1)
        split <;> simp_all [Tree.at]
      | false =>
        obtain ⟨h1, h2⟩ := hd.right hg
        have h3 := r.prune_at h
        have h4 := r.prune_at (h.set h1)
        split <;> simp_all [Tree.at]

/-- Each node bounds the leaves below it. -/
def ITree.Wf : ITree → Prop
  | .leaf _ => True
  | .node m _ _ _ l r => l.top ≤ m ∧ r.top ≤ m ∧ l.Wf ∧ r.Wf

lemma ITree.Wf.mk {j k : ℕ} {ml : Bool} {l r : ITree} (hl : l.Wf) (hr : r.Wf) :
    (ITree.mk j k ml l r).Wf := ⟨le_max_left _ _, le_max_right _ _, hl, hr⟩

lemma ITree.at_le_top (n : ℕ → Option ℕ) : ∀ {t : ITree}, t.Wf → t.at n ≤ t.top
  | .leaf _, _ => le_rfl
  | .node m j k ml l r, h => by
    simp only [ITree.at, ITree.top]
    split
    · exact (ITree.at_le_top n h.2.2.1).trans h.1
    · exact (ITree.at_le_top n h.2.2.2).trans h.2.1

/-- Narrowing one input keeps the bounds and the values in the box. -/
lemma ITree.cut_spec {n : ℕ → Option ℕ} {j : ℕ} {d : Dom} (hd : d.Has (n j)) :
    ∀ {t : ITree}, t.Wf → (t.cut j d).Wf ∧ (t.cut j d).at n = t.at n
  | .leaf _, _ => ⟨trivial, rfl⟩
  | .node m i k ml l r, h => by
    obtain ⟨wl, el⟩ := ITree.cut_spec hd h.2.2.1
    obtain ⟨wr, er⟩ := ITree.cut_spec hd h.2.2.2
    unfold ITree.cut
    split
    · rename_i hij
      subst hij
      cases hg : goes k ml (n i) with
      | true =>
        obtain ⟨-, h2⟩ := hd.left hg
        split
        · exact ⟨wl, by simp [ITree.at, hg, el]⟩
        · simp_all
        · exact ⟨.mk wl wr, by simp [ITree.mk, ITree.at, hg, el]⟩
      | false =>
        obtain ⟨-, h2⟩ := hd.right hg
        split
        · simp_all
        · exact ⟨wr, by simp [ITree.at, hg, er]⟩
        · exact ⟨.mk wl wr, by simp [ITree.mk, ITree.at, hg, er]⟩
    · exact ⟨.mk wl wr, by simp [ITree.mk, ITree.at, el, er]⟩

/-- The sum of the trees at the places `n`. -/
def sumAt (n : ℕ → Option ℕ) (ts : List ITree) : ℕ := (ts.map fun t => t.at n).sum

lemma cutAll_spec {n : ℕ → Option ℕ} {j : ℕ} {d : Dom} (hd : d.Has (n j)) :
    ∀ (ts : List ITree) (acc : ℕ), (∀ t ∈ ts, t.Wf) →
      (∀ t ∈ (cutAll j d ts acc).1, t.Wf) ∧
        (cutAll j d ts acc).2 + sumAt n (cutAll j d ts acc).1 = acc + sumAt n ts
  | [], acc, _ => ⟨by simp [cutAll], rfl⟩
  | t :: ts, acc, h => by
    obtain ⟨wt, et⟩ := ITree.cut_spec hd (h t (by simp))
    have hts : ∀ t ∈ ts, t.Wf := fun s hs => h s (by simp [hs])
    unfold cutAll
    split
    · rename_i v hv
      obtain ⟨w, e⟩ := cutAll_spec hd ts (acc + v) hts
      refine ⟨w, ?_⟩
      rw [hv] at et
      simp only [ITree.at] at et
      rw [e, et]
      simp [sumAt, Nat.add_assoc]
    · obtain ⟨w, e⟩ := cutAll_spec hd ts acc hts
      refine ⟨fun s hs => ?_, ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact wt
        · exact w s hs
      · simp only [sumAt, List.map_cons, List.sum_cons, et] at e ⊢
        omega

lemma le_topSum {n : ℕ → Option ℕ} : ∀ (ts : List ITree) (acc : ℕ), (∀ t ∈ ts, t.Wf) →
    acc + sumAt n ts ≤ topSum ts acc
  | [], acc, _ => by simp [sumAt, topSum]
  | t :: ts, acc, h => by
    have h1 := le_topSum (n := n) ts (acc + t.top) fun s hs => h s (by simp [hs])
    have h2 := ITree.at_le_top n (h t (by simp))
    simp only [sumAt, List.map_cons, List.sum_cons, topSum] at h1 ⊢
    omega

/-- **A proof by splits that passes the check is right**: `acc` plus the sum of the trees is at
most `b` at every place of the box. -/
theorem Splits.check_sound {n : ℕ → Option ℕ} : ∀ (p : Splits) {B : Array Dom}
    {ts : List ITree} {acc b : ℕ}, p.check B ts acc b = true → (∀ t ∈ ts, t.Wf) → InDoms B n →
      acc + sumAt n ts ≤ b
  | .leaf, B, ts, acc, b, h, hw, _ => by
    simp only [Splits.check, decide_eq_true_eq] at h
    exact (le_topSum ts acc hw).trans h
  | .split j k ml p q, B, ts, acc, b, h, hw, hB => by
    unfold Splits.check at h
    cases hj : B[j]? with
    | none => simp [hj] at h
    | some d =>
      simp only [hj, Bool.and_eq_true] at h
      have hd := hB.has hj
      cases hg : goes k ml (n j) with
      | true =>
        have h1 := (hd.left hg).1
        obtain ⟨w, e⟩ := cutAll_spec h1 ts acc hw
        rw [← e]
        exact p.check_sound h.1 w (hB.set h1)
      | false =>
        have h1 := (hd.right hg).1
        obtain ⟨w, e⟩ := cutAll_spec h1 ts acc hw
        rw [← e]
        exact q.check_sound h.2 w (hB.set h1)

/-! ### Units -/

lemma Tree.toI_wf (S : ℕ) (w : ℚ) (m : ℤ) : ∀ t : Tree, (t.toI S w m).Wf
  | .leaf _ => trivial
  | .node _ _ _ l r => .mk (l.toI_wf S w m) (r.toI_wf S w m)

lemma le_up (S : ℕ) (x : ℚ) : x * S ≤ up S x := by
  exact Rat.le_ceil

lemma Tree.le_toI (n : ℕ → Option ℕ) (S : ℕ) (w : ℚ) (m : ℤ) : ∀ t : Tree,
    w * t.at n * S ≤ m + ((t.toI S w m).at n : ℕ)
  | .leaf v => by
    simp only [Tree.at, Tree.toI, ITree.at]
    refine (le_up S (w * v)).trans ?_
    have : up S (w * v) ≤ m + ((up S (w * v) - m).toNat : ℤ) := by omega
    exact_mod_cast this
  | .node j k ml l r => by
    simp only [Tree.at, Tree.toI, ITree.mk, ITree.at]
    split
    · exact l.le_toI n S w m
    · exact r.le_toI n S w m

/-- `Σ w · t` at the places `n`. -/
def total (n : ℕ → Option ℕ) (ts : List (ℚ × Tree)) : ℚ := (ts.map fun p => p.1 * p.2.at n).sum

lemma toIs_spec (n : ℕ → Option ℕ) (S : ℕ) : ∀ ts : List (ℚ × Tree),
    (∀ t ∈ (toIs S ts).1, t.Wf) ∧ total n ts * S ≤ (toIs S ts).2 + (sumAt n (toIs S ts).1 : ℕ)
  | [] => by simp [toIs, total, sumAt]
  | (w, t) :: ts => by
    obtain ⟨h1, h2⟩ := toIs_spec n S ts
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact t.toI_wf S w _
      · exact h1 s hs
    · have := t.le_toI n S w (t.least S w)
      simp only [total, List.map_cons, List.sum_cons, toIs, sumAt] at h2 ⊢
      push_cast at h2 ⊢
      linarith

/-- **The check of a bound is right**: `Σ w · t ≤ β` at every place of the box, `<` if
`strict`. -/
theorem boundOk_sound {S : ℕ} {B : Array Dom} {ts : List (ℚ × Tree)} {β : ℚ} {strict : Bool}
    {p : Splits} (h : boundOk S B ts β strict p = true) {n : ℕ → Option ℕ} (hn : InDoms B n) :
    total n ts ≤ β ∧ (strict = true → total n ts < β) := by
  simp only [boundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hS, hb⟩, hc⟩ := h
  obtain ⟨h1, h2⟩ := toIs_spec n S ts
  have h3 := p.check_sound hc h1 hn
  rw [zero_add] at h3
  have h4 : (toIs S ts).2 + (sumAt n (toIs S ts).1 : ℤ) ≤ units S β strict := by omega
  have h5 : total n ts * S ≤ (units S β strict : ℚ) := h2.trans (by exact_mod_cast h4)
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  cases strict with
  | true =>
    have h6 : ((units S β true : ℤ) : ℚ) < β * S := by
      have := Rat.ceil_lt (x := β * (S : ℚ))
      simp only [units, ite_true]
      push_cast
      linarith
    have := lt_of_mul_lt_mul_right (h5.trans_lt h6) hS'.le
    exact ⟨this.le, fun _ => this⟩
  | false =>
    have h6 : ((units S β false : ℤ) : ℚ) ≤ β * S := by
      simpa [units] using Rat.floor_le (a := β * (S : ℚ))
    exact ⟨le_of_mul_le_mul_right (h5.trans h6) hS', by simp⟩

/-! ### Passing one cut -/

/-- The places `n` with input `j` at the place `m`. -/
def put (n : ℕ → Option ℕ) (j m : ℕ) : ℕ → Option ℕ := Function.update n j (some m)

lemma Tree.fix_at (n : ℕ → Option ℕ) (j m : ℕ) : ∀ t : Tree,
    (t.fix j m).at n = t.at (put n j m)
  | .leaf _ => rfl
  | .node i k ml l r => by
    unfold Tree.fix
    split
    · rename_i h
      subst h
      split <;> simp_all [Tree.at, put, goes, l.fix_at n, r.fix_at n]
    · rename_i h
      simp [Tree.at, put, h, l.fix_at n j m, r.fix_at n j m]

lemma Tree.from_at (n : ℕ → Option ℕ) (a : ℚ) : ∀ t : Tree, (t.from a).at n = a - t.at n
  | .leaf _ => rfl
  | .node i k ml l r => by
    simp only [Tree.from, Tree.at, l.from_at n a, r.from_at n a]
    split <;> rfl

lemma Tree.sub_at {n : ℕ → Option ℕ} : ∀ (a b : Tree) {B : Array Dom}, InDoms B n →
    (a.sub b B).at n = a.at n - b.at n
  | .leaf v, b, B, h => by rw [Tree.sub, Tree.from_at, b.prune_at h]; rfl
  | .node j k ml l r, b, B, h => by
    unfold Tree.sub
    cases hB : B[j]? with
    | none =>
      simp only [Tree.at, l.sub_at b h, r.sub_at b h]
      split <;> rfl
    | some d =>
      have hd := h.has hB
      dsimp only
      cases hg : goes k ml (n j) with
      | true =>
        obtain ⟨h1, h2⟩ := hd.left hg
        have h3 := l.sub_at b h
        have h4 := l.sub_at b (h.set h1)
        split <;> simp_all [Tree.at]
      | false =>
        obtain ⟨h1, h2⟩ := hd.right hg
        have h3 := r.sub_at b h
        have h4 := r.sub_at b (h.set h1)
        split <;> simp_all [Tree.at]

/-- **The difference tree is the change of the tree when input `j` passes from the place `m` to
the next one.** -/
lemma Tree.diff_at {n : ℕ → Option ℕ} {B : Array Dom} (h : InDoms B n) (j m : ℕ) : ∀ t : Tree,
    ((t.diff B j m).map (Tree.at n)).getD 0 = t.at (put n j m) - t.at (put n j (m + 1))
  | .leaf v => by simp [Tree.diff, Tree.at]
  | .node i k ml l r => by
    have hl := l.diff_at h j m
    have hr := r.diff_at h j m
    unfold Tree.diff
    split
    · rename_i hij
      subst hij
      split
      · rename_i h1
        rw [hl]
        simp [Tree.at, put, goes, h1.le, Nat.succ_le_of_lt h1]
      · split
        · rename_i h1 h2
          rw [hr]
          simp [Tree.at, put, goes, show ¬ m ≤ k by omega, show ¬ m + 1 ≤ k by omega]
        · have : m = k := by omega
          subst this
          simp only [Option.map_some, Option.getD_some, Tree.sub_at _ _ h, Tree.fix_at]
          simp [Tree.at, put, goes]
    · rename_i hij
      have e : ∀ m, goes k ml (put n j m i) = goes k ml (n i) := fun m => by simp [put, hij]
      simp only [Tree.at, e]
      cases ha : l.diff B j m <;> cases hb : r.diff B j m <;>
        rw [ha] at hl <;> rw [hb] at hr <;>
        cases hg : goes k ml (n i) <;> simp_all [Tree.at]

lemma Tree.nonpos_at (n : ℕ → Option ℕ) (w : ℚ) : ∀ t : Tree, t.nonpos w = true →
    w * t.at n ≤ 0
  | .leaf v, h => by
    simp only [Tree.nonpos, decide_eq_true_eq] at h
    exact h
  | .node j k ml l r, h => by
    simp only [Tree.nonpos, Bool.and_eq_true] at h
    simp only [Tree.at]
    split
    · exact l.nonpos_at n w h.1
    · exact r.nonpos_at n w h.2

lemma steps_total {n : ℕ → Option ℕ} {B : Array Dom} (h : InDoms B n) (j m : ℕ) :
    ∀ ts : List (ℚ × Tree), total n (steps B j m ts) =
      total (put n j m) ts - total (put n j (m + 1)) ts
  | [] => by simp [steps, total]
  | (w, t) :: ts => by
    have ih := steps_total h j m ts
    have hd := t.diff_at h j m
    simp only [steps, total, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    cases hx : t.diff B j m with
    | none =>
      rw [hx] at hd
      simp only [Option.map_none, Option.getD_none] at hd ⊢
      have e : t.at (put n j m) = t.at (put n j (m + 1)) := by linarith
      rw [ih, e]
      ring
    | some s =>
      rw [hx] at hd
      simp only [Option.map_some, Option.getD_some, List.map_cons, List.sum_cons] at hd ⊢
      rw [ih, hd]
      ring

/-- **The check of a step of a trend is right**: passing from the place `m` of input `j` to the
next one never lowers `Σ w · t`. -/
theorem stepOk_sound {B : Array Dom} {j : ℕ} {ts : List (ℚ × Tree)} {m : ℕ}
    {how : Option Splits} (h : stepOk B j ts m how = true) {n : ℕ → Option ℕ}
    (hn : InDoms B n) : total (put n j m) ts ≤ total (put n j (m + 1)) ts := by
  have e := steps_total hn j m ts
  suffices h' : total n (steps B j m ts) ≤ 0 by linarith
  cases how with
  | none =>
    simp only [stepOk, List.all_eq_true] at h
    have aux : ∀ l : List (ℚ × Tree), (∀ p ∈ l, p.2.nonpos p.1 = true) → total n l ≤ 0 := by
      intro l hl
      induction l with
      | nil => simp [total]
      | cons p l ih =>
        have h1 := p.2.nonpos_at n p.1 (hl p (by simp))
        have h2 := ih fun q hq => hl q (by simp [hq])
        simp only [total, List.map_cons, List.sum_cons] at h2 ⊢
        linarith
    exact aux _ h
  | some p => exact (boundOk_sound h hn).1

/-- With `how = none`, each tree alone never lowers `w · t`. -/
theorem stepOk_each {B : Array Dom} {j : ℕ} {ts : List (ℚ × Tree)} {m : ℕ}
    (h : stepOk B j ts m none = true) {n : ℕ → Option ℕ}
    (hn : InDoms B n) {p : ℚ × Tree} (hp : p ∈ ts) :
    p.1 * p.2.at (put n j m) ≤ p.1 * p.2.at (put n j (m + 1)) := by
  have hd := p.2.diff_at hn j m
  simp only [stepOk, List.all_eq_true, steps, List.mem_filterMap] at h
  cases hx : p.2.diff B j m with
  | none =>
    rw [hx] at hd
    simp only [Option.map_none, Option.getD_none] at hd
    rw [show p.2.at (put n j m) = p.2.at (put n j (m + 1)) by linarith]
  | some s =>
    rw [hx] at hd
    simp only [Option.map_some, Option.getD_some] at hd
    have := s.nonpos_at n p.1 (h (p.1, s) ⟨p, hp, by simp [hx]⟩)
    rw [hd] at this
    linarith

/-- From one step to any number of steps inside the box. -/
lemma le_of_steps {f : ℕ → ℚ} {lo hi : ℕ}
    (h : ∀ m ∈ List.range' lo (hi - lo), f m ≤ f (m + 1)) {a b : ℕ} (ha : lo ≤ a) (hab : a ≤ b)
    (hb : b ≤ hi) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (h b (by simp only [List.mem_range'_1]; omega))

/-! ### The outputs -/

/-- Weighted sums of the trees of each output are sums over the trees. -/
lemma sum_weigh (n : ℕ → Option ℕ) (D : ℕ) (w : Array ℚ) (N : ℕ) : ∀ ts : List (ℕ × Tree),
    (∀ p ∈ ts, p.1 < N) →
    total n (weigh D w ts) = ((List.range N).map fun c => w.getD c 0 *
      ((((ts.filter fun p => p.1 = c).map fun p => p.2.at n).sum) / D)).sum
  | [], _ => by simp [weigh, total]
  | (c, t) :: ts, h => by
    have ih := sum_weigh n D w N ts fun p hp => h p (by simp [hp])
    have hc : c < N := h (c, t) (by simp)
    have e1 : total n (weigh D w ((c, t) :: ts)) =
        w.getD c 0 / D * t.at n + total n (weigh D w ts) := by
      unfold weigh
      by_cases h0 : w.getD c 0 = 0
      · rw [List.filterMap_cons_none (by simp only [h0, ite_true])]
        simp [h0]
      · rw [List.filterMap_cons_some (b := (w.getD c 0 / D, t)) (by simp only [h0, ite_false])]
        simp [total]
    have e2 : ∀ d, w.getD d 0 * (((((c, t) :: ts).filter fun p => p.1 = d).map
          fun p => p.2.at n).sum / D) =
        (if d = c then w.getD c 0 / D * t.at n else 0) +
          w.getD d 0 * (((ts.filter fun p => p.1 = d).map fun p => p.2.at n).sum / D) := by
      intro d
      by_cases hd : c = d
      · subst hd; simp; ring
      · simp [hd, Ne.symm hd]
    simp only [e1, ih, e2, List.sum_map_add]
    congr 1
    have aux : ∀ (l : List ℕ) (a : ℚ), l.Nodup →
        (l.map fun d => if d = c then a else 0).sum = if c ∈ l then a else 0 := by
      intro l a hl
      induction l with
      | nil => simp
      | cons d l ih =>
        obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
        rw [List.map_cons, List.sum_cons, ih h2]
        by_cases hd : d = c
        · subst hd; simp [h1]
        · simp [hd, Ne.symm hd]
    rw [aux _ _ List.nodup_range, ite_eq_left (List.mem_range.2 hc)]

/-- Parts of a well-formed model. -/
lemma Model.ok_spec {M : Model} (h : M.ok = true) :
    0 < M.divisor ∧ (∀ cs ∈ M.cuts, increasing cs.toList = true) ∧
      ∀ p ∈ M.trees, p.1 < M.base.size ∧ p.2.ok M.cuts = true := by
  simp only [Model.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Array.all_eq_true]
    at h
  refine ⟨h.1.1, fun cs hcs => ?_, h.2⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hcs
  exact h.1.2 i hi

/-- The values of the trees of an output, from the trees restricted to the box. -/
lemma Model.leaves_eq {M : Model} (h : M.ok = true) {B : Array Dom} {x : ℕ → Option K}
    (hB : InDoms B (places M x)) (c : ℕ) :
    M.leaves x c =
      ((M.pruned B).filter fun p => p.1 = c).map fun p => p.2.at (places M x) := by
  obtain ⟨-, hc, ht⟩ := M.ok_spec h
  unfold Model.leaves Model.pruned
  rw [List.filter_map, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  have hp' := (List.mem_filter.1 hp).1
  simp only [Function.comp_apply, Tree.prune_at _ hB]
  exact eval_eq_at M hc x p.2 (ht p hp').2

/-- `Σ w c · output c`, split into the base values and the weighted trees. -/
lemma Model.output_sum {M : Model} (h : M.ok = true) {B : Array Dom} {x : ℕ → Option K}
    (hB : InDoms B (places M x)) (w : Array ℚ) :
    ((List.range M.base.size).map fun c => w.getD c 0 * M.output x c).sum =
      ((List.range M.base.size).map fun c => w.getD c 0 * (M.base.getD c 0 / M.divisor)).sum +
        total (places M x) (weigh M.divisor w (M.pruned B)) := by
  have hlt : ∀ p ∈ M.pruned B, p.1 < M.base.size := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ((M.ok_spec h).2.2 q hq).1
  rw [sum_weigh _ _ _ _ _ hlt, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [Model.output, M.leaves_eq h hB]
  ring

/-! ### The program as run -/

lemma Tree.pos_spec (n : ℕ → Option ℕ) : ∀ t : Tree, max 0 (t.at n) ≤ t.pos
  | .leaf v => (max_comm _ _).le
  | .node j k ml l r => by
    simp only [Tree.at, Tree.pos]
    split
    · exact (l.pos_spec n).trans (le_max_left _ _)
    · exact (r.pos_spec n).trans (le_max_right _ _)

lemma Tree.neg_spec (n : ℕ → Option ℕ) : ∀ t : Tree, max 0 (-t.at n) ≤ t.neg
  | .leaf v => (max_comm _ _).le
  | .node j k ml l r => by
    simp only [Tree.at, Tree.neg]
    split
    · exact (l.neg_spec n).trans (le_max_left _ _)
    · exact (r.neg_spec n).trans (le_max_right _ _)

open NeuralNet (posSum negSum tsum_errPN abs_sum_le_max posSum_cons negSum_cons) in
/-- **The error bound of the checker holds**: `y` as run is within `E` of the exact output. -/
theorem outErr_sound {F : Option Fmt} {D : ℕ} (hD : 0 < D) {b e : ℚ} {ts : List Tree} {E : ℚ}
    (h : outErr F D b e ts = some E) (n : ℕ → Option ℕ) {b' y : ℚ} (hb : |b' - b| ≤ e)
    (hy : SumRuns F D (b' :: ts.map (Tree.at n)) y) :
    |y - (b + (ts.map (Tree.at n)).sum) / D| ≤ E := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hbase : |(b' + (ts.map (Tree.at n)).sum) / D - (b + (ts.map (Tree.at n)).sum) / D| ≤
      e / D := by
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hD']
    exact div_le_div_of_nonneg_right hb hD'.le
  cases F with
  | none =>
    simp only [outErr, Option.some.injEq] at h
    subst h
    simp only [SumRuns, List.sum_cons] at hy
    rw [hy]
    exact hbase
  | some F =>
    obtain ⟨s, hs, hy⟩ := hy
    simp only [outErr] at h
    obtain ⟨E₁, h1, h⟩ := Option.bind_eq_some_iff.1 h
    set M := max (max b 0 + (ts.map Tree.pos).sum) (max (-b) 0 + (ts.map Tree.neg).sum) + e
      with hM
    have hp : posSum (b' :: ts.map (Tree.at n)) ≤ M := by
      rw [posSum_cons]
      have h2 : posSum (ts.map (Tree.at n)) ≤ (ts.map Tree.pos).sum := by
        rw [posSum, List.map_map]
        exact List.sum_le_sum fun t _ => t.pos_spec n
      have h3 : max 0 b' ≤ max b 0 + e := by
        have := abs_le.1 hb
        have h0 := (abs_nonneg _).trans hb
        refine max_le (by positivity) ?_
        linarith [le_max_left b 0]
      have := le_max_left (max b 0 + (ts.map Tree.pos).sum) (max (-b) 0 + (ts.map Tree.neg).sum)
      linarith
    have hn : negSum (b' :: ts.map (Tree.at n)) ≤ M := by
      rw [negSum_cons]
      have h2 : negSum (ts.map (Tree.at n)) ≤ (ts.map Tree.neg).sum := by
        rw [negSum, List.map_map]
        exact List.sum_le_sum fun t _ => t.neg_spec n
      have h3 : max 0 (-b') ≤ max (-b) 0 + e := by
        have := abs_le.1 hb
        have h0 := (abs_nonneg _).trans hb
        refine max_le (by positivity) ?_
        linarith [le_max_left (-b) 0]
      have := le_max_right (max b 0 + (ts.map Tree.pos).sum)
        (max (-b) 0 + (ts.map Tree.neg).sum)
      linarith
    have hM0 : 0 ≤ M := (NeuralNet.posSum_nonneg _).trans hp
    simp only [sumErr] at h1
    split at h1
    case isFalse => cases h1
    rename_i hc
    obtain ⟨hu, he, hnu, hmax⟩ := hc
    simp only [Option.some.injEq] at h1
    have hP := Float.pow_le_powUp hu hnu
    have hlen : (b' :: ts.map (Tree.at n)).length - 1 = ts.length := by simp
    have hne : (0 : ℚ) ≤ ts.length * F.eta := by positivity
    have hs' := tsum_errPN hu he hs hp hn (by
      rw [hlen]
      exact (mul_le_mul_of_nonneg_right hP (by positivity)).trans hmax)
    rw [hlen, List.sum_cons] at hs'
    have hE : |s - (b' + (ts.map (Tree.at n)).sum)| ≤ E₁ := by
      refine hs'.trans ?_
      rw [← h1]
      have h4 := mul_le_mul_of_nonneg_right hP hM0
      have h5 := mul_le_mul_of_nonneg_right hP hne
      nlinarith
    split at h
    · rename_i h1'
      rw [ite_eq_left h1'] at hy
      simp only [Option.some.injEq] at h
      rw [← h]
      subst h1' hy
      simp only [Nat.cast_one, div_one] at hbase ⊢
      have := abs_sub_le y (b' + (ts.map (Tree.at n)).sum) (b + (ts.map (Tree.at n)).sum)
      linarith
    · rename_i h1'
      rw [ite_eq_right h1'] at hy
      split at h
      case isFalse => cases h
      rename_i hmax2
      simp only [Option.some.injEq] at h
      have hsM : |s| ≤ M + E₁ := by
        have h6 : |b' + (ts.map (Tree.at n)).sum| ≤ M := by
          have := abs_sum_le_max hp hn
          rwa [List.sum_cons] at this
        have := abs_sub_abs_le_abs_sub s (b' + (ts.map (Tree.at n)).sum)
        linarith
      have hsD : |s / D| ≤ (M + E₁) / D := by
        rw [abs_div, abs_of_pos hD']
        exact div_le_div_of_nonneg_right hsM hD'.le
      have h7 := hy (hsD.trans hmax2)
      have h8 : |s / D - (b' + (ts.map (Tree.at n)).sum) / D| ≤ E₁ / D := by
        rw [← sub_div, abs_div, abs_of_pos hD']
        exact div_le_div_of_nonneg_right hE hD'.le
      have h9 := mul_le_mul_of_nonneg_left hsD hu
      have h10 := abs_sub_le y (s / D) ((b' + (ts.map (Tree.at n)).sum) / D)
      have h11 := abs_sub_le y ((b' + (ts.map (Tree.at n)).sum) / D)
        ((b + (ts.map (Tree.at n)).sum) / D)
      have h12 : (e + E₁) / (D : ℚ) = e / D + E₁ / D := add_div _ _ _
      rw [← h]
      linarith

/-- **Every output as run is within its error of the exact one.** -/
theorem Model.Runs.err {M : Model} (hM : M.ok = true) {F : Option Fmt} {e : Array ℚ}
    {B : Array Dom} {errs : Array ℚ} (he : errors F M e (M.pruned B) = errs.toList.map some)
    {x : ℕ → Option K} (hB : InDoms B (places M x)) {c : ℕ} {y : ℚ} (hc : c < M.base.size)
    (h : M.Runs F e x c y) : |y - M.output x c| ≤ errs.getD c 0 := by
  have h1 := congrArg (fun l => l[c]?) he
  simp only [errors, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Array.getElem?_toList] at h1
  cases hE : errs[c]? with
  | none => simp [hE] at h1
  | some E =>
    simp only [hE, Option.map_some, Option.some.injEq] at h1
    have hl : M.leaves x c = (((M.pruned B).filter fun p => p.1 = c).map Prod.snd).map
        (Tree.at (places M x)) := by
      rw [M.leaves_eq hM hB, List.map_map]; rfl
    obtain ⟨b, hb, hr⟩ := h
    have := outErr_sound (M.ok_spec hM).1 h1 (places M x) hb (y := y) (hl ▸ hr)
    rw [← hl] at this
    simpa [Model.output, Array.getD_eq_getD_getElem?, hE] using this

/-- Errors of the outputs, weighted. -/
lemma abs_weighted_le {N : ℕ} {w errs : Array ℚ} (hN : errs.size = N) {y z : ℕ → ℚ}
    (h : ∀ c < N, |y c - z c| ≤ errs.getD c 0) :
    |((List.range N).map fun c => w.getD c 0 * y c).sum -
      ((List.range N).map fun c => w.getD c 0 * z c).sum| ≤ slack w errs := by
  rw [slack, hN]
  have aux : ∀ l : List ℕ, (∀ c ∈ l, |y c - z c| ≤ errs.getD c 0) →
      |(l.map fun c => w.getD c 0 * y c).sum - (l.map fun c => w.getD c 0 * z c).sum| ≤
        (l.map fun c => qabs (w.getD c 0) * errs.getD c 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons c l ih =>
      have h1 := ih fun d hd => hl d (by simp [hd])
      have h2 := mul_le_mul_of_nonneg_left (hl c (by simp)) (abs_nonneg (w.getD c 0))
      rw [← abs_mul] at h2
      simp only [List.map_cons, List.sum_cons, qabs_eq] at h1 ⊢
      refine le_trans ?_ (add_le_add h2 h1)
      refine le_of_eq_of_le ?_ (abs_add_le _ _)
      congr 1
      ring
  exact aux _ fun c hc => h c (List.mem_range.1 hc)

/-! ### What a checked certificate proves -/

/-- The parts of the check. -/
lemma Model.check_spec {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) :
    M.ok = true ∧ errors F M e (M.pruned (doms M box)) = errs.toList.map some ∧
      errs.size = M.base.size ∧
      (∀ C ∈ claims, C.ok M (doms M box) (M.pruned (doms M box)) errs = true) ∧
      ∀ T ∈ trends, T.ok (doms M box) M.divisor (M.pruned (doms M box)) errs = true := by
  simp only [Model.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, h3, h4⟩
  have := congrArg List.length h2
  simpa [errors] using this.symm

/-- **Every claim holds on the whole box**: for every input `x` of the box and every outputs `y`
that the program may give on it, `Σ w c · y c ≤ bound` (`<` if the claim is strict). -/
theorem Model.claim_holds {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) {C : Claim} (hC : C ∈ claims)
    {x : ℕ → Option K} (hx : InBox box x) {y : ℕ → ℚ}
    (hy : ∀ c < M.base.size, M.Runs F e x c (y c)) :
    ((List.range M.base.size).map fun c => C.w.getD c 0 * y c).sum ≤ C.bound ∧
      (C.strict = true →
        ((List.range M.base.size).map fun c => C.w.getD c 0 * y c).sum < C.bound) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := M.check_spec h
  have hB := hx.doms (M := M)
  have hb := boundOk_sound (h4 C hC) hB
  have he := abs_weighted_le (w := C.w) h3 fun c hc => (hy c hc).err h1 h2 hB hc
  rw [M.output_sum h1 hB] at he
  have := (abs_le.1 he).2
  simp only [room] at hb
  exact ⟨by linarith [hb.1], fun hs => by linarith [hb.2 hs]⟩

omit [IsStrictOrderedRing K] in
/-- Two inputs that differ only in input `j`: their places. -/
lemma places_put {M : Model} {x x' : ℕ → Option K} {j : ℕ} (hne : ∀ i, i ≠ j → x' i = x i)
    {v v' : K} (hv : x j = some v) (hv' : x' j = some v') :
    places M x = put (places M x) j (rank M.law (M.cuts.getD j #[]).toList v) ∧
      places M x' = put (places M x) j (rank M.law (M.cuts.getD j #[]).toList v') := by
  constructor <;> funext i <;> by_cases hi : i = j
  · subst hi; simp [put, places, hv]
  · simp [put, hi]
  · subst hi; simp [put, places, hv']
  · simp [put, hi, places, hne i hi]

/-- The common part of the theorems on trends: from steps to any rise of input `j`. -/
lemma Trend.rises {M : Model} {box : Array Range} {errs : Array ℚ} {T : Trend}
    (h : T.ok (doms M box) M.divisor (M.pruned (doms M box)) errs = true)
    {x x' : ℕ → Option K} (hx : InBox box x) (hx' : InBox box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') {f : (ℕ → Option ℕ) → ℚ}
    (hf : ∀ m, stepOk (doms M box) T.j (weigh M.divisor T.w (M.pruned (doms M box))) m (T.how m) =
      true → f (put (places M x) T.j m) ≤ f (put (places M x) T.j (m + 1))) :
    f (places M x) ≤ f (places M x') := by
  unfold Trend.ok at h
  cases hd : (doms M box)[T.j]? with
  | none => simp [hd] at h
  | some d =>
    simp only [hd, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨e1, e2⟩ := places_put (M := M) hne hv hv'
    have a1 := (hx.doms (M := M)).has hd
    have a2 := (hx'.doms (M := M)).has hd
    simp only [places, hv, hv', Option.map_some, Dom.Has] at a1 a2
    have := le_of_steps (f := fun m => f (put (places M x) T.j m)) (lo := d.lo) (hi := d.hi)
      (fun m hm => hf m (h.2 m hm)) a1.1 (rank_mono _ _ hle) a2.2
    rwa [e2, show f (places M x) =
      f (put (places M x) T.j (rank M.law (M.cuts.getD T.j #[]).toList v)) by rw [← e1]]

/-- **Every trend holds on the whole box, in exact arithmetic**: if the inputs `x` and `x'` of
the box differ only in input `j`, a number in both and at least as large in `x'`, then
`Σ w c · output c` is at least as large on `x'`. -/
theorem Model.trend_holds {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) {T : Trend} (hT : T ∈ trends)
    {x x' : ℕ → Option K} (hx : InBox box x) (hx' : InBox box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') :
    ((List.range M.base.size).map fun c => T.w.getD c 0 * M.output x c).sum ≤
      ((List.range M.base.size).map fun c => T.w.getD c 0 * M.output x' c).sum := by
  obtain ⟨h1, -, -, -, h5⟩ := M.check_spec h
  have hB := hx.doms (M := M)
  rw [M.output_sum h1 hB, M.output_sum h1 (hx'.doms (M := M))]
  have := T.rises (h5 T hT) hx hx' hne hv hv' hle
    (f := fun n => total n (weigh M.divisor T.w (M.pruned (doms M box))))
    fun m hm => stepOk_sound hm hB
  linarith

/-- **Every trend holds for the program as run**, up to rounding: the outputs `y` on `x` and `y'`
on `x'` satisfy `Σ w c · y c ≤ Σ w c · y' c + 2 slack`, where `slack = Σ |w c| · errs c`; and
within the tolerance `tol` of the certificate, unless the trend is claimed for each tree alone
(then see `Model.trend_monotone`). -/
theorem Model.trend_runs {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) {T : Trend} (hT : T ∈ trends)
    {x x' : ℕ → Option K} (hx : InBox box x) (hx' : InBox box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') {y y' : ℕ → ℚ} (hy : ∀ c < M.base.size, M.Runs F e x c (y c))
    (hy' : ∀ c < M.base.size, M.Runs F e x' c (y' c)) :
    ((List.range M.base.size).map fun c => T.w.getD c 0 * y c).sum ≤
        ((List.range M.base.size).map fun c => T.w.getD c 0 * y' c).sum + 2 * slack T.w errs ∧
      (T.each = false → ((List.range M.base.size).map fun c => T.w.getD c 0 * y c).sum ≤
        ((List.range M.base.size).map fun c => T.w.getD c 0 * y' c).sum + T.tol) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := M.check_spec h
  have ht := M.trend_holds h hT hx hx' hne hv hv' hle
  have e1 := abs_le.1 (abs_weighted_le (w := T.w) h3
    fun c hc => (hy c hc).err h1 h2 (hx.doms (M := M)) hc)
  have e2 := abs_le.1 (abs_weighted_le (w := T.w) h3
    fun c hc => (hy' c hc).err h1 h2 (hx'.doms (M := M)) hc)
  refine ⟨by linarith, fun he => ?_⟩
  have htol : 2 * slack T.w errs ≤ T.tol := by
    have := h5 T hT
    unfold Trend.ok at this
    split at this
    · cases this
    · simp only [he, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
  linarith

/-- **With `each`, every tree alone follows the trend**: `w c · tree` is at least as large on
`x'`, for every tree of every output `c`. -/
theorem Model.trend_each {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) {T : Trend} (hT : T ∈ trends)
    (heach : T.each = true) {x x' : ℕ → Option K} (hx : InBox box x) (hx' : InBox box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') {p : ℕ × Tree} (hp : p ∈ M.trees) :
    T.w.getD p.1 0 * p.2.eval M.law M.cuts x ≤ T.w.getD p.1 0 * p.2.eval M.law M.cuts x' := by
  obtain ⟨h1, -, -, -, h5⟩ := M.check_spec h
  obtain ⟨hD, hc, ht⟩ := M.ok_spec h1
  by_cases h0 : T.w.getD p.1 0 = 0
  · simp [h0]
  have hB := hx.doms (M := M)
  have hD' : (0 : ℚ) < M.divisor := by exact_mod_cast hD
  have hmem : (T.w.getD p.1 0 / M.divisor, p.2.prune (doms M box)) ∈
      weigh M.divisor T.w (M.pruned (doms M box)) :=
    List.mem_filterMap.2 ⟨(p.1, p.2.prune (doms M box)), List.mem_map.2 ⟨p, hp, rfl⟩,
      by simp only [h0, ite_false]⟩
  have := T.rises (h5 T hT) hx hx' hne hv hv' hle
    (f := fun n => T.w.getD p.1 0 / M.divisor * (p.2.prune (doms M box)).at n) fun m hm => by
      simp only [Trend.how, heach, ite_true] at hm
      exact stepOk_each hm hB hmem
  rw [Tree.prune_at _ hB, Tree.prune_at _ (hx'.doms (M := M))] at this
  rw [eval_eq_at M hc x p.2 (ht p hp).2, eval_eq_at M hc x' p.2 (ht p hp).2]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at this
  exact (div_le_div_iff_of_pos_right hD').1 this

/-! ### Trends that survive rounding -/

/-- A fixed order of the additions of a program: a term of the list, or a sum of two parts. -/
inductive Order where
  /-- The term number `i` of the list. -/
  | term (i : ℕ)
  /-- The sum of two parts. -/
  | add (a b : Order)

/-- The sum of the terms `l` in a fixed order, each addition rounded by `rnd`. -/
def Order.run (rnd : ℚ → ℚ) (l : List ℚ) : Order → ℚ
  | .term i => l.getD i 0
  | .add a b => rnd (a.run rnd l + b.run rnd l)

/-- **A sum in a fixed order with a monotone rounding is monotone in its terms.** -/
lemma Order.run_mono {rnd : ℚ → ℚ} (hr : Monotone rnd) {l l' : List ℚ}
    (h : ∀ i, l.getD i 0 ≤ l'.getD i 0) : ∀ o : Order, o.run rnd l ≤ o.run rnd l'
  | .term i => h i
  | .add a b => hr (add_le_add (a.run_mono hr h) (b.run_mono hr h))

/-- The output `c` of a program that adds the base value `b` and the trees in the fixed order `o`,
each addition rounded by `rnd`, and rounds the quotient by the divisor (if it is not 1). -/
noncomputable def Model.fixedRun (M : Model) (rnd : ℚ → ℚ) (o : Order) (b : ℚ)
    (x : ℕ → Option K) (c : ℕ) : ℚ :=
  let s := o.run rnd (b :: M.leaves x c)
  if M.divisor = 1 then s else rnd (s / M.divisor)

/-- **A trend of each tree alone survives rounding, with no tolerance**: a program that adds the
trees of output `c` in a fixed order, with a monotone rounding (as every rounding of IEEE 754 is:
`roundRaw_mono` for rounding to nearest), gives on `x'` an output at least as large as on `x`
when `w c > 0`, at most as large when `w c < 0`. -/
theorem Model.trend_monotone {M : Model} {F : Option Fmt} {e : Array ℚ} {box : Array Range}
    {errs : Array ℚ} {claims : List Claim} {trends : List Trend}
    (h : M.check F e box errs claims trends = true) {T : Trend} (hT : T ∈ trends)
    (heach : T.each = true) {x x' : ℕ → Option K} (hx : InBox box x) (hx' : InBox box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') {rnd : ℚ → ℚ} (hr : Monotone rnd) (o : Order) (b : ℚ) (c : ℕ) :
    (0 < T.w.getD c 0 → M.fixedRun rnd o b x c ≤ M.fixedRun rnd o b x' c) ∧
      (T.w.getD c 0 < 0 → M.fixedRun rnd o b x' c ≤ M.fixedRun rnd o b x c) := by
  have hD : (0 : ℚ) ≤ M.divisor := Nat.cast_nonneg _
  have ht := fun p hp => M.trend_each h hT heach hx hx' hne hv hv' hle (p := p) hp
  have key : ∀ {z z' : ℕ → Option K}, (∀ p ∈ M.trees, p.1 = c →
      p.2.eval M.law M.cuts z ≤ p.2.eval M.law M.cuts z') →
      M.fixedRun rnd o b z c ≤ M.fixedRun rnd o b z' c := by
    intro z z' hz
    have h1 : ∀ i, (b :: M.leaves z c).getD i 0 ≤ (b :: M.leaves z' c).getD i 0 := by
      intro i
      cases i with
      | zero => simp
      | succ i =>
        have e1 : ∀ z : ℕ → Option K, (b :: M.leaves z c).getD (i + 1) 0 =
            (((M.trees.filter fun p => p.1 = c)[i]?).map
              fun p => p.2.eval M.law M.cuts z).getD 0 := fun z => by
          simp [Model.leaves]
        rw [e1, e1]
        cases hi : (M.trees.filter fun p => p.1 = c)[i]? with
        | none => exact le_rfl
        | some p =>
          have := List.mem_filter.1 (List.mem_of_getElem? hi)
          exact hz p this.1 (by simpa using this.2)
    have h2 := o.run_mono hr h1
    simp only [Model.fixedRun]
    split
    · exact h2
    · exact hr (div_le_div_of_nonneg_right h2 hD)
  constructor
  · intro hw
    exact key fun p hp hpc => le_of_mul_le_mul_left (hpc ▸ ht p hp) hw
  · intro hw
    exact key fun p hp hpc => by
      have := ht p hp
      rw [hpc] at this
      exact (mul_le_mul_left_of_neg hw).1 this

/-- **Rounding to nearest is monotone.** -/
theorem roundRaw_mono (B : _root_.Englib.Float.Binary) (hp : 1 ≤ B.p) : Monotone B.roundRaw := by
  intro x y hxy
  by_contra hlt
  rw [not_le] at hlt
  have h1 := B.roundRaw_nearest x (B.isFloat_roundRaw hp y)
  have h2 := B.roundRaw_nearest y (B.isFloat_roundRaw hp x)
  have hne : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
  have hxy' := lt_of_le_of_ne hxy hne
  have h1' := sq_le_sq.2 h1
  have h2' := sq_le_sq.2 h2
  nlinarith

omit [IsStrictOrderedRing K] in
/-- **Inputs that the program rounds first**: if the box is closed under the rounding `rnd` of the
inputs (`rnd` is monotone and keeps the ends of the box, as when they are numbers of the format),
the rounded input lies in the box too, so every claim holds for it. -/
theorem InBox.rounded {box : Array Range} {x : ℕ → Option K} (h : InBox box x)
    {rnd : K → ℚ} (hr : Monotone rnd)
    (hfix : ∀ (j : ℕ) (r : Range), box[j]? = some r → ∀ q : ℚ, (q ∈ r.lo ∨ q ∈ r.hi) →
      rnd ((q : ℚ) : K) = q) :
    InBox box fun j => (x j).map rnd := by
  intro j r hj
  have h1 := h j r hj
  cases hx : x j with
  | none => simpa [hx, Range.Has] using h1
  | some v =>
    rw [hx] at h1
    obtain ⟨a, b, c⟩ := h1
    simp only [hx, Option.map_some, Range.Has]
    refine ⟨a, fun q hq => ?_, fun q hq => ?_⟩
    · have := hr (b q hq)
      rw [hfix j r hj q (.inl hq)] at this
      exact_mod_cast this
    · have := hr (c q hq)
      rw [hfix j r hj q (.inr hq)] at this
      exact_mod_cast this

end TreeEnsemble

end Englib
