/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat
public import Englib.Core.NeuralNet.GraphVnnlib
public import Englib.Core.NeuralNet.ReluGraph.Defs

/-!
# Proofs of dense ReLU networks, checked as those of a graph

`Englib.Core.NeuralNet.Farkas` checks properties of dense ReLU networks and finds one backward bound
at a time. A dense network is also a graph of affine maps and ReLUs, and
`Englib.Core.NeuralNet.GraphFast` finds hundreds of bounds in one sweep. So a proof made of splits,
ranges and backward bounds is first checked as one for the graph; if that does not pass (it rounds a
little more, and takes no multipliers of single facts), `Farkas` decides as before.

The network, its box and its claims are those of `Farkas`, over the rational numbers: a run of the
graph over the real numbers, from a rational input, gives the same output.

## Main definitions

* `ReluGraph.opsFrom`: the graph of a dense network. `ReluGraph.treeOf`: the proof for it.
* `ReluGraph.check`, `ReluGraph.unsatB`: the checks of a claim and of a VNN-LIB property.

## Main statements

* `ReluGraph.opsFrom_eval`: **the graph computes the network**.
* `ReluGraph.sound_all`, `ReluGraph.sound_any`, `ReluGraph.unsat_sound`: what a passing check shows,
  as for `Farkas` and `Vnnlib`.
* `ReluGraph.check_of_check`, `ReluGraph.unsatB_of_unsatB`: **nothing is refused for the speed**.

## Tags

neural network, ReLU, verification, backward bounds, performance, checker

## Summary

- Contents: proofs about dense ReLU networks checked with many backward bounds in one sweep
- Results: **the same guarantee as the check of one bound at a time**, and nothing that it accepts
  is refused
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace ReluGraph

open Farkas (Query Extra AnyClaim PTree)
open GraphProof (dotR rowL castA at0_castA)

/-! ### The network -/

/-- A dot product with a real vector that holds the rational numbers `x`, from entry `k`. -/
lemma dot_at (X : Array ℝ) : ∀ (w x : List ℚ) (k : ℕ),
    (∀ j, at0 X (k + j) = ((x.getD j 0 : ℚ) : ℝ)) →
      ((w.zipIdx k).map fun p => (p.1 : ℝ) * at0 X p.2).sum = ((dot w x : ℚ) : ℝ)
  | [], x, k, _ => by simp [dot]
  | a :: w, [], k, h => by
    have h0 := h 0
    have ih := dot_at X w [] (k + 1) fun j => by
      have := h (j + 1); rwa [show k + (j + 1) = k + 1 + j by ring] at this
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    simp only [Nat.add_zero] at h0
    simp [h0, dot]
  | a :: w, b :: x, k, h => by
    have h0 := h 0
    have ih := dot_at X w x (k + 1) fun j => by
      have := h (j + 1); rwa [show k + (j + 1) = k + 1 + j by ring] at this
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    simp only [Nat.add_zero] at h0
    simp [h0, dot]

lemma at0_list (x : List ℚ) (j : ℕ) : at0 (castA x.toArray) j = ((x.getD j 0 : ℚ) : ℝ) := by
  rw [at0_castA]; simp [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- A sparse row gives the dot product. -/
lemma sparse_eval (row x : List ℚ) :
    sdotR (sparse row) (castA x.toArray) = ((dot row x : ℚ) : ℝ) := by
  have hz : ∀ l : List (ℕ × ℚ), ((l.filter fun p => p.2 != 0).map
      fun p => (p.2 : ℝ) * at0 (castA x.toArray) p.1).sum =
      (l.map fun p => (p.2 : ℝ) * at0 (castA x.toArray) p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      by_cases h : p.2 = 0
      · simp [h, ih]
      · simp [h, ih]
  rw [GraphProof.sdotR_eq, sparse, hz, List.map_map,
    ← dot_at (castA x.toArray) row x 0 fun j => by rw [Nat.zero_add, at0_list]]
  rfl

/-- An affine map of the graph gives the layer. -/
lemma affineOp_eval (L : Layer) {i : ℕ} {vals : Array (Array ℝ)} {x : List ℚ}
    (h : node vals i = castA x.toArray) :
    (affineOp i L).evalR vals = castA (affine L x).toArray := by
  unfold affineOp GOp.evalR
  dsimp only
  rw [h]
  apply Array.toList_inj.1
  simp only [castA, affine, Array.toList_zipWith, Array.toList_map, List.map_zipWith,
    List.zipWith_map_left]
  congr 1
  funext row b
  have := sparse_eval row x
  unfold castA at this
  rw [this]; push_cast; ring

/-- The last node. -/
lemma node_push (vals : Array (Array ℝ)) (v : Array ℝ) : node (vals.push v) vals.size = v := by
  simp [node, Array.getD_eq_getD_getElem?]

/-- What going through operations adds. -/
noncomputable def run (ops : List GOp) (vals : Array (Array ℝ)) : Array (Array ℝ) :=
  ops.foldl (fun vals op => vals.push (op.evalR vals)) vals

/-- **The graph computes the network**, from any node that holds its input. -/
lemma run_eval : ∀ (net : List Layer) (i : ℕ) (vals : Array (Array ℝ)) (x : List ℚ), net ≠ [] →
    vals.size = i + 1 → node vals i = castA x.toArray →
      node (run (opsFrom i net) vals) (i + (opsFrom i net).length) = castA (eval net x).toArray
  | [], _, _, _, h, _, _ => absurd rfl h
  | [L], i, vals, x, _, hs, hx => by
    simp only [opsFrom, run, List.foldl_cons, List.foldl_nil, List.length_singleton, eval]
    rw [affineOp_eval L hx, ← hs, node_push]
  | L :: L' :: Ls, i, vals, x, _, hs, hx => by
    have h1 : node (vals.push ((affineOp i L).evalR vals)) (i + 1) =
        castA (affine L x).toArray := by
      rw [affineOp_eval L hx, ← hs, node_push]
    have h2 : (GOp.relu (i + 1)).evalR (vals.push ((affineOp i L).evalR vals)) =
        castA (relu (affine L x)).toArray := by
      rw [GOp.evalR, h1]
      apply Array.toList_inj.1
      simp only [castA, relu, Array.toList_map, List.map_map]
      congr 1
      funext a; simp
    have h3 : node ((vals.push ((affineOp i L).evalR vals)).push
        ((GOp.relu (i + 1)).evalR (vals.push ((affineOp i L).evalR vals)))) (i + 2) =
        castA (relu (affine L x)).toArray := by
      have := node_push (vals.push ((affineOp i L).evalR vals)) (castA (relu (affine L x)).toArray)
      rw [h2]; rwa [Array.size_push, hs] at this
    have := run_eval (L' :: Ls) (i + 2) _ (relu (affine L x)) (by simp) (by simp [hs]) h3
    rw [show eval (L :: L' :: Ls) x = eval (L' :: Ls) (relu (affine L x)) from rfl, ← this]
    simp only [opsFrom, run, List.foldl_cons, List.length_cons]
    congr 1
    omega

/-- **The graph of a dense network computes it.** -/
theorem opsFrom_eval {net : List Layer} (hn : net ≠ []) (x : List ℚ) :
    gEval (opsFrom 0 net) (castA x.toArray) = castA (eval net x).toArray := by
  have := run_eval net 0 #[castA x.toArray] x hn rfl rfl
  rwa [Nat.zero_add] at this

/-! ### Claims -/

lemma rowL_cast (y : List ℚ) : ∀ (c : List ℚ) (k : ℕ),
    rowL k c (castA y.toArray) = ((dot c (y.drop k) : ℚ) : ℝ)
  | [], k => by simp [rowL, dot]
  | a :: c, k => by
    rw [rowL, rowL_cast y c (k + 1), at0_list]
    by_cases h : k < y.length
    · have e : dot (a :: c) (y.drop k) = a * y[k] + dot c (y.drop (k + 1)) := by
        rw [List.drop_eq_getElem_cons h]; rfl
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      push_cast; rfl
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp [dot, List.getD_eq_getElem?_getD, h]

lemma dotR_cast (c y : List ℚ) : dotR c (castA y.toArray) = ((dot c y : ℚ) : ℝ) := by
  rw [dotR, rowL_cast, List.drop_zero]

lemma holds_cast (v : AnyClaim) (x y : List ℚ) :
    GraphProof.Holds v (castA x.toArray) (castA y.toArray) ↔ v.Holds x y := by
  unfold GraphProof.Holds AnyClaim.Holds
  rw [dotR_cast, dotR_cast]
  split_ifs <;> norm_cast

lemma dot_neg_left : ∀ a x : List ℚ, dot (a.map (- ·)) x = -dot a x
  | [], x => by simp [dot]
  | a :: as, [] => by simp [dot]
  | a :: as, b :: x => by
    have := dot_neg_left as x
    simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this]; ring

/-- An input that meets the constraints breaks none of them. -/
lemma not_broken {A : List (List ℚ)} {b x y : List ℚ} (hP : Farkas.InPoly A b x) :
    ∀ v ∈ List.zipWith broken A b, ¬ v.Holds x y := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.length_zipWith] at hi
  have := hP i (by omega) (by omega)
  rw [List.getElem_zipWith]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < A.length by omega),
    List.getElem?_eq_getElem (show i < b.length by omega), Option.getD_some] at this
  simp only [broken, AnyClaim.Holds, ite_true, dot_neg_left, not_lt]
  simpa [dot] using this

/-- The parts of the query for the graph. -/
lemma queryOf_eq {ops : Array GOp} {Q : Query} {X : Extra} {q : GraphProof.Query}
    (h : queryOf ops Q X = some q) :
    q.ops = ops ∧ q.lo = Q.lo.toArray ∧ q.hi = Q.hi.toArray ∧
      (X.any = [] → q.any = [] ∧ q.claims = Farkas.claims Q X) ∧
      (X.any ≠ [] → q.any = X.any ++ List.zipWith broken X.A X.b) := by
  unfold queryOf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    rw [List.isEmpty_iff] at h1
    exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h1 h⟩
  · obtain rfl := Option.some.inj h
    rw [List.isEmpty_iff] at h1
    exact ⟨rfl, rfl, rfl, fun h => absurd h h1, fun _ => rfl⟩

/-- A claim of the query for the graph that holds is one of those of the `relu-proof`. -/
lemma any_of_query {X : Extra} {x y : List ℚ} (hP : Farkas.InPoly X.A X.b x)
    (h : ∃ v ∈ X.any ++ List.zipWith broken X.A X.b,
      GraphProof.Holds v (castA x.toArray) (castA y.toArray)) : ∃ v ∈ X.any, v.Holds x y := by
  obtain ⟨v, hv, h⟩ := h
  rw [holds_cast] at h
  rcases List.mem_append.1 hv with hv | hv
  · exact ⟨v, hv, h⟩
  · exact absurd h (not_broken hP v hv)

/-! ### The checks -/

variable {Q : Query} {X : Extra}

lemma quick_parts {t : PTree} (h : quick Q X t = true) : ∃ (t' : GraphProof.Tree)
    (q : GraphProof.Query), queryOf (opsFrom 0 Q.net).toArray Q X = some q ∧ Q.net ≠ [] ∧
      GraphFast.check q t' = true := by
  unfold quick at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · next t' _ =>
    split at h
    · exact absurd h (by simp)
    · next q hq =>
      rw [Bool.and_eq_true] at h
      exact ⟨t', q, hq, by simpa using h.1, h.2⟩

/-- **If the check passes, every input in the box that meets the input constraints meets every
claim** (`Farkas.sound_all`). -/
theorem sound_all {t : PTree} (h : check Q X t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : Farkas.InPoly X.A X.b x) :
    ∀ cd ∈ Farkas.claims Q X, dot cd.1 (eval Q.net x) ≤ cd.2 := by
  unfold check at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  swap
  · exact Farkas.sound_all h hx hP
  intro cd hcd
  have ha : X.any = [] := by
    by_contra ha
    simp [Farkas.claims, ha] at hcd
  obtain ⟨t', q, hq, hn, hc⟩ := quick_parts h
  obtain ⟨h1, h2, h3, h4, -⟩ := queryOf_eq hq
  obtain ⟨h5, h6⟩ := h4 ha
  have := GraphFast.sound_all hc h5 (x := castA x.toArray)
    (by rw [h2, h3]; exact boxA_of_inBox hx) cd (by rwa [h6])
  rw [h1, opsFrom_eval hn, dotR_cast] at this
  exact_mod_cast this

/-- **If the check passes, every input in the box that meets the input constraints meets at least
one of the claims `X.any`**, when there are some (`Farkas.sound_any`). -/
theorem sound_any {t : PTree} (h : check Q X t = true) (ha : X.any ≠ []) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : Farkas.InPoly X.A X.b x) :
    ∃ v ∈ X.any, v.Holds x (eval Q.net x) := by
  unfold check at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  swap
  · exact Farkas.sound_any h ha hx hP
  obtain ⟨t', q, hq, hn, hc⟩ := quick_parts h
  obtain ⟨h1, h2, h3, -, h4⟩ := queryOf_eq hq
  have := GraphFast.sound_any hc (by rw [h4 ha]; simp [ha]) (x := castA x.toArray)
    (by rw [h2, h3]; exact boxA_of_inBox hx)
  rw [h1, opsFrom_eval hn, h4 ha] at this
  exact any_of_query hP this

/-- **Nothing is refused for the speed**: what `Farkas.check` accepts passes. -/
theorem check_of_check {t : PTree} (h : Farkas.check (Farkas.prep Q X) t = true) :
    check Q X t = true := by
  simp [check, h]

/-! ### Properties in the format VNN-LIB -/

open Vnnlib (Atom Formula)

/-- A disjunct that the quick check takes: its query for the graph. -/
lemma jobOf_some {ops : Array GOp} {net : List Layer} {n m : ℕ} {c : List Atom}
    {t : Option PTree} {j : GraphFast.Job} (h : jobOf ops net n m c t = some (some j)) :
    ∃ Q X, Vnnlib.mkCase net n m c = some (Q, X) ∧ queryOf ops Q X = some j.1 := by
  unfold jobOf at h
  split at h
  · exact absurd h (by simp)
  · next Q X hQ =>
    split_ifs at h
    · exact absurd h (by simp)
    · split at h
      · next t' q _ hq =>
        simp only [Option.some.injEq] at h
        exact ⟨Q, X, hQ, by rw [← h]; exact hq⟩
      · exact absurd h (by simp)

lemma unsatQuick_sound {net : List Layer} {n m : ℕ} {fs : List Formula}
    {ts : List (Option PTree)} (h : unsatQuick net n m fs ts = true) {x : List ℚ}
    (hx : x.length = n) : ¬ ∀ f ∈ fs, f.Holds x (eval net x) := by
  intro hf
  unfold unsatQuick at h
  split at h
  · exact absurd h (by simp)
  · next D hD =>
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hl⟩, hsome⟩, hw⟩, hall⟩ := h
    have hn' : net ≠ [] := by simpa using hn
    obtain ⟨c, hc, ha⟩ := Vnnlib.dnf_sound _ D hD (Vnnlib.conj_holds hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < (D.zip ts).length := by rw [List.length_zip, ← hl]; simpa using hi
    have hmem := List.getElem_mem hi'
    rw [List.getElem_zip] at hmem
    have h1 := hsome _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h1
    dsimp only at hj
    cases j with
    | none =>
      -- the box is empty
      unfold jobOf at hj
      split at hj
      · exact absurd hj (by simp)
      · next Q X hQ =>
        obtain ⟨-, hbox, -⟩ := Vnnlib.mkCase_sound hQ hx ha
        rw [Vnnlib.emptyBox, Vnnlib.emptyBox_false hbox] at hj
        simp only [Bool.false_eq_true, ite_false] at hj
        split at hj <;> simp at hj
    | some j =>
      obtain ⟨Q, X, hQ, hq⟩ := jobOf_some hj
      obtain ⟨-, hbox, hpoly, hne, hcl⟩ := Vnnlib.mkCase_sound hQ hx ha
      obtain ⟨q1, q2, q3, -, q4⟩ := queryOf_eq hq
      have hin : j ∈ ((D.zip ts).map fun p =>
          jobOf (opsFrom 0 net).toArray net n m p.1 p.2).filterMap fun j => j.join :=
        List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, by rw [hj]; rfl⟩
      obtain ⟨g1, g2⟩ := GraphVnnlib.byBox_spec D.length (((D.zip ts).map fun p =>
        jobOf (opsFrom 0 net).toArray net n m p.1 p.2).filterMap fun j => j.join)
      obtain ⟨g, hg, hjg⟩ := g1 _ hin
      obtain ⟨g3, g4⟩ := g2 g hg
      have hgo : ∀ q ∈ g, q.1.ops = (opsFrom 0 net).toArray ∧ q.1.lo = Q.lo.toArray ∧
          q.1.hi = Q.hi.toArray := fun q hq' => by
        rw [← q2, ← q3]
        refine ⟨?_, g4 q hq' _ hjg⟩
        obtain ⟨p, hp1, hp2⟩ := List.mem_filterMap.1 (g3 q hq')
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp1
        rw [Option.join_eq_some_iff] at hp2
        obtain ⟨Q', X', -, hq''⟩ := jobOf_some hp2
        exact (queryOf_eq hq'').1
      have := GraphFast.jobsOk_sound hw hgo (hall g hg) (x := castA x.toArray)
        (boxA_of_inBox hbox) j hjg (by rw [q4 hne]; simp [hne])
      rw [opsFrom_eval hn', q4 hne] at this
      obtain ⟨v, hv, h'⟩ := any_of_query hpoly this
      exact hcl v hv h'

/-- **If the check passes, the query is `unsat`** (`Vnnlib.unsat_sound`): no input `x` of the
network (a list of `n` fractions), with the output that the network gives it in exact arithmetic,
meets all the assertions. -/
theorem unsat_sound {net : List Layer} {n m : ℕ} {fs : List Formula} {ts : List (Option PTree)}
    (h : unsatB net n m fs ts = true) {x : List ℚ} (hx : x.length = n) :
    ¬ ∀ f ∈ fs, f.Holds x (eval net x) := by
  unfold unsatB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact unsatQuick_sound h hx
  · exact Vnnlib.unsat_sound h hx

/-- **Nothing is refused for the speed**: what `Vnnlib.unsatB` accepts passes. -/
theorem unsatB_of_unsatB {net : List Layer} {n m : ℕ} {fs : List Formula}
    {ts : List (Option PTree)} (h : Vnnlib.unsatB net n m fs ts = true) :
    unsatB net n m fs ts = true := by
  simp [unsatB, h]

end ReluGraph

end NeuralNet

end Englib
