/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphDeployed.Defs
public import Englib.Core.NeuralNet.GraphFloat
public import Englib.Core.NeuralNet.GraphFast
public import Englib.Core.NeuralNet.SoftmaxError

/-!
# Properties of network graphs as run in floating point

`Englib.Core.NeuralNet.GraphProof` proves linear properties of a network graph over the real
numbers. A device rounds every product and every sum. This module proves the same properties for
the outputs **as computed** in floating point, with the model of `Englib.Core.NeuralNet.GraphFloat`:
any rounding that the model allows, and any order of the sums.

**The method.** On the boxes, each output of an operation is its exact value, for the inputs as
computed, plus an error at most `errF`
(`rowErrA` for a row). When a linear form is carried back, an operation then costs
`Σ |A_j| E_j` (`GraphProof.errCost`), with the coefficients `A_j` that reach it. So the errors are
weighed by what they really do to the claim, and errors that go through a residual connection
partly cancel. They are bounded again each time the proof narrows the boxes. A softmax as run is
within `softErrs` of the exact softmax of its inputs (`Englib.Core.NeuralNet.SoftmaxError`), so it
has the planes of the exact one, moved by these errors.

## Main statements

* `GraphProof.run_float`: a run in floating point meets the model of errors `arithF`.
* `GraphProof.soundF_all`: **if the check passes, every output that the network may give in floating
  point, at every input of the box, meets every claim**.
* `GraphProof.soundF_any`: the same for at least one of several claims.

## Tags

neural network, convolution, floating point, rounding error, bound propagation

## Summary

- Contents: linear properties of network graphs as run in floating point, by case splits and
  backward linear bounds that carry the rounding errors
- Results: **a passing check proves the property for every output the device may compute**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

open Finset

/-! ### A run in floating point -/

/-- An operation as run reads its nodes only. -/
lemma runF_congr {P : Prec} {L : Lib} {vals vals' : Array (Array ℚ)} (op : GOp)
    (h : ∀ s ∈ reads op, nodeQ vals s = nodeQ vals' s) {y : Array ℚ} (hy : op.RunF P L vals y) :
    op.RunF P L vals' y := by
  cases op <;> simp only [reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [GOp.RunF, h] at hy ⊢ <;> exact hy

lemma nodeQ_push (vals : Array (Array ℚ)) (v : Array ℚ) (k : ℕ) :
    nodeQ (vals.push v) k = if k = vals.size then v else nodeQ vals k := by
  simp only [nodeQ, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

/-- Along a run, the nodes before stay, and each operation gives the next one. -/
lemma gRunF_step {P : Prec} {L : Lib} : ∀ (ops : List GOp) (vals out : Array (Array ℚ)),
    GRunF P L ops vals out → out.size = vals.size + ops.length ∧
      (∀ k < vals.size, nodeQ out k = nodeQ vals k) ∧
      ∀ i (hi : i < ops.length), (∀ s ∈ reads ops[i], s < vals.size + i) →
        ops[i].RunF P L out (nodeQ out (vals.size + i))
  | [], vals, out, h => by
    simp only [GRunF] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩
  | op :: ops, vals, out, h => by
    obtain ⟨y, hy, hrun⟩ := h
    obtain ⟨h0, h1, h2⟩ := gRunF_step ops (vals.push y) out hrun
    have h3 : ∀ k < vals.size, nodeQ out k = nodeQ vals k := fun k hk => by
      rw [h1 k (by rw [Array.size_push]; omega), nodeQ_push, ite_eq_right (by omega)]
    refine ⟨by rw [h0, Array.size_push, List.length_cons]; omega, h3, fun i hi hs => ?_⟩
    rcases i with _ | i
    · have : nodeQ out (vals.size + 0) = y := by
        rw [Nat.add_zero, h1 _ (by rw [Array.size_push]; omega), nodeQ_push, ite_eq_left rfl]
      rw [this]
      exact runF_congr op (fun s hs' => (h3 s (by simpa using hs s hs')).symm) hy
    · have := h2 i (by simpa using hi) fun s hs' => by
        have := hs s (by simpa using hs')
        rw [Array.size_push]; omega
      rw [Array.size_push] at this
      simpa [show vals.size + (i + 1) = vals.size + 1 + i by omega] using this

/-! ### The errors of one operation -/

/-- A row over the real numbers is the dot product of its weights and its entries. -/
lemma sdotR_cast (row : Array (ℕ × ℚ)) (x : Array ℚ) :
    sdotR row (castA x) = (dot (rowW row.toList) (rowX row.toList x) : ℚ) := by
  unfold sdotR
  rw [← Array.foldl_toList]
  suffices key : ∀ (ps : List (ℕ × ℚ)) (a : ℝ),
      ps.foldl (fun s p => s + (p.2 : ℝ) * at0 (castA x) p.1) a =
        a + (dot (rowW ps) (rowX ps x) : ℚ) by
    rw [key, zero_add]
  intro ps
  induction ps with
  | nil => intro a; simp [rowW, rowX, dot]
  | cons p ps ih =>
    intro a
    rw [List.foldl_cons, ih, at0_castA]
    simp only [rowW, rowX, List.map_cons, dot, List.zipWith_cons_cons, List.sum_cons,
      Rat.cast_add, Rat.cast_mul]
    ring

lemma le_ofGrid_up {a : ℚ} {z : ℝ} (h : z ≤ (a : ℝ)) :
    z ≤ ((ofGrid (up gridBits a) : ℚ) : ℝ) := by
  rw [ofGrid_cast, le_div_iff₀ (two_pow_pos _)]
  exact (mul_le_mul_of_nonneg_right h (two_pow_pos _).le).trans (le_up _ _)

lemma ofGrid_zero : ofGrid 0 = 0 := by simp [ofGrid]

/-- The size of the terms of a row over the box, from integers: `M` bounds the entries on the grid
`g`, and `D` is a common denominator of the weights. -/
lemma sumAbs_le_mag {l u : Array ℚ} {M : Array ℤ} {D : ℕ} {g : ℝ} (hD : 0 < D)
    (hM : ∀ k, |((at0 l k : ℚ) : ℝ)| * g ≤ ((at0 M k : ℤ) : ℝ) ∧
      |((at0 u k : ℚ) : ℝ)| * g ≤ ((at0 M k : ℤ) : ℝ)) :
    ∀ ps : List (ℕ × ℚ), (∀ p ∈ ps, p.2.den ∣ D) →
      (sumAbs (rowW ps) (rowX ps l) (rowX ps u) : ℝ) * D * g ≤
        ((ps.map fun p => |Farkas.overDen D p.2| * at0 M p.1).sum : ℤ)
  | [], _ => by simp [rowW, rowX, sumAbs]
  | p :: ps, h => by
    have ih := sumAbs_le_mag hD hM ps fun q hq => h q (by simp [hq])
    obtain ⟨m1, m2⟩ := hM p.1
    have e : (Farkas.overDen D p.2 : ℝ) = (p.2 : ℝ) * D := by
      exact_mod_cast Farkas.overDen_eq hD (h p (by simp))
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hw : (0 : ℝ) ≤ |(p.2 : ℝ)| * D := by positivity
    have c1 := mul_le_mul_of_nonneg_left m1 hw
    have c2 := mul_le_mul_of_nonneg_left m2 hw
    have hmax : (max (_root_.Englib.Float.qabs (p.2 * at0 l p.1))
        (_root_.Englib.Float.qabs (p.2 * at0 u p.1)) : ℚ) * (D : ℝ) * g ≤
          |(p.2 : ℝ)| * D * ((at0 M p.1 : ℤ) : ℝ) := by
      rw [_root_.Englib.Float.qabs_eq, _root_.Englib.Float.qabs_eq]
      push_cast
      rw [abs_mul, abs_mul]
      rcases max_choice (|(p.2 : ℝ)| * |((at0 l p.1 : ℚ) : ℝ)|)
        (|(p.2 : ℝ)| * |((at0 u p.1 : ℚ) : ℝ)|) with h | h <;> rw [h]
      · linarith
      · linarith
    simp only [rowW, rowX, List.map_cons, sumAbs, List.sum_cons] at ih ⊢
    push_cast at ih hmax ⊢
    rw [e, abs_mul, abs_of_pos hD']
    linarith

/-- The bound of `affineBounds` on the size of a row is at least that of `Rounded`. -/
lemma rowA_le_mag (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) {l u : Array ℚ}
    {x : Array ℝ} (hx : BoxA l u x) {j : ℕ} (h1 : j < rows.size) (h2 : j < b.size) :
    rowA (rowW rows[j].toList) b[j] (rowX rows[j].toList l) (rowX rows[j].toList u) ≤
      ofGrid ((affineBounds (intRows (.affine s rows b)) b l u).getD j default).2.2 := by
  suffices h : ((rowA (rowW rows[j].toList) b[j] (rowX rows[j].toList l)
      (rowX rows[j].toList u) : ℚ) : ℝ) ≤
      ((ofGrid ((affineBounds (intRows (.affine s rows b)) b l u).getD j default).2.2 : ℚ) : ℝ) by
    exact_mod_cast h
  obtain ⟨d1, d2⟩ := rowsDen_spec rows
  rw [← intRows_den s rows b] at d1 d2
  have hrow : (intRows (.affine s rows b)).row j =
      rows[j].map fun p => (p.1, Farkas.overDen (intRows (.affine s rows b)).den p.2) := by
    simp [intRows_get, intRows_den, overRow, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h1]
  have hden : 0 < (intRows (.affine s rows b)).den := d1
  have hdvd : ∀ p ∈ rows[j].toList, p.2.den ∣ (intRows (.affine s rows b)).den :=
    d2 rows[j] (by simp)
  rw [affineBounds_getD rows h1 h2, ofGrid_cast, le_div_iff₀ (two_pow_pos _), hrow]
  generalize (intRows (.affine s rows b)).den = D at hden hdvd ⊢
  have hg := grid_box hx
  have hs := (rowSums_spec (M := Array.zipWith (fun p q : ℤ => max (-p) q)
    (l.map (dn gridBits)) (u.map (up gridBits))) hg
    (rows[j].map fun p => (p.1, Farkas.overDen D p.2))).2.2
  have hM : ∀ k, |((at0 l k : ℚ) : ℝ)| * 2 ^ gridBits ≤ ((at0 (Array.zipWith
        (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits))) k : ℤ) : ℝ) ∧
      |((at0 u k : ℚ) : ℝ)| * 2 ^ gridBits ≤ ((at0 (Array.zipWith
        (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits))) k : ℤ) : ℝ) := by
    intro k
    obtain ⟨x1, x2, x3⟩ := hx
    rw [at0_zipWith', Array.size_map, Array.size_map]
    have hp := two_pow_pos gridBits
    by_cases hk : k < x.size
    · rw [ite_eq_left ⟨by omega, by omega⟩, at0_map, at0_map, ite_eq_left (by omega),
        ite_eq_left (by omega)]
      have a1 := dn_le gridBits (at0 l k)
      have a2 := le_up gridBits (at0 u k)
      have a3 := mul_le_mul_of_nonneg_right ((x3 k).1.trans (x3 k).2) hp.le
      push_cast
      have b1 := le_max_left (-(dn gridBits (at0 l k) : ℝ)) (up gridBits (at0 u k) : ℝ)
      have b2 := le_max_right (-(dn gridBits (at0 l k) : ℝ)) (up gridBits (at0 u k) : ℝ)
      constructor
      · rcases abs_choice ((at0 l k : ℚ) : ℝ) with h | h <;> rw [h] <;> linarith
      · rcases abs_choice ((at0 u k : ℚ) : ℝ) with h | h <;> rw [h] <;> linarith
    · rw [ite_eq_right (by omega), at0_out (x := l) (by omega), at0_out (x := u) (by omega)]
      simp
  have key := sumAbs_le_mag hden hM rows[j].toList hdvd
  rw [Array.toList_map, List.map_map] at hs
  generalize rowSums (l.map (dn gridBits)) (u.map (up gridBits)) (Array.zipWith
    (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits)))
    (rows[j].map fun p => (p.1, Farkas.overDen D p.2)) = S at hs ⊢
  have hs' : ((rows[j].toList.map fun p => |Farkas.overDen D p.2| * at0 (Array.zipWith
      (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits))) p.1).sum : ℤ) =
      S.2.2 := hs.symm
  rw [hs'] at key
  have hD' : (0 : ℝ) < D := by exact_mod_cast hden
  have e1 := le_neg_ediv (a := S.2.2) (D := D) (by exact_mod_cast hden)
  have e2 := le_up gridBits (_root_.Englib.Float.qabs b[j])
  have e3 : (sumAbs (rowW rows[j].toList) (rowX rows[j].toList l) (rowX rows[j].toList u) : ℝ) *
      2 ^ gridBits ≤ S.2.2 / D := by
    rw [le_div_iff₀ hD']; linarith
  unfold rowBounds rowA
  push_cast at e1 e2 e3 ⊢
  linarith

/-- **An affine map as run in floating point**: its output lies in the box of `arithF`, and within
its errors of the exact one. -/
theorem affineF_mem {P : Prec} {L : Lib} {bs : Boxes} {vals : Array (Array ℚ)} (s : ℕ)
    (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ)
    (hB : BoxQ (nodeB bs s).1 (nodeB bs s).2 (nodeQ vals s)) {y : Array ℚ}
    (hy : (GOp.affine s rows b).RunF P L vals y) {r : (Array ℚ × Array ℚ) × Array ℤ}
    (hr : (arithF P L).step (intRows (.affine s rows b)) bs (.affine s rows b) = some r) :
    BoxA r.1.1 r.1.2 (castA y) ∧ ∀ j,
      |at0 (castA y) j - at0 ((GOp.affine s rows b).evalR (vals.map castA)) j| ≤
        ((ofGrid (at0 r.2 j) : ℚ) : ℝ) := by
  have hx := boxA_cast.2 hB
  simp only [GOp.RunF] at hy
  obtain ⟨hl, h⟩ := forall₂_getD hy
  have hsz : y.size = min rows.size b.size := by simpa using hl.symm
  simp only [arithF] at hr
  obtain ⟨m1, m2⟩ := affineBounds_mem s rows b hx
  have hmag := fun j h1 h2 => rowA_le_mag s rows b hx (j := j) h1 h2
  generalize affineBounds (intRows (.affine s rows b)) b (nodeB bs s).1 (nodeB bs s).2 = q
    at hr m1 m2 hmag
  simp only [Array.size_zipWith] at m1 m2
  split_ifs at hr with hok
  obtain rfl := (Option.some.inj hr).symm
  simp only [List.all_eq_true, List.mem_range] at hok
  have hn : ∀ j (hj : j < rows.size), ((intRows (.affine s rows b)).row j).size =
      rows[j].size := fun j hj => by
    simp [intRows_get, overRow, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  -- the error of each row
  have key : ∀ j, |at0 (castA y) j - at0 ((GOp.affine s rows b).evalR (vals.map castA)) j| ≤
      ((ofGrid (at0 (q.mapIdx fun i q => up gridBits (rowErrA P
        ((intRows (.affine s rows b)).row i).size (ofGrid q.2.2))) j) : ℚ) : ℝ) := by
    intro j
    simp only [GOp.evalR, node_cast]
    rw [at0_castA, at0_zipWith]
    split_ifs with hj
    · have hj' : j < (rows.toList.zip b.toList).length := by simp; omega
      have hyj := h j hj'
      simp only [List.getElem_zip, Array.getElem_toList, at0_toList] at hyj
      have hokj := hok j (by omega)
      rw [hn j hj.1] at hokj
      have hnp : rows[j].size = nProd (rowW rows[j].toList)
          (rowX rows[j].toList (nodeB bs s).1) := by simp [nProd, rowW, rowX]
      rw [hnp] at hokj
      have := neuron_errA (rowX_inBox hB.at0 rows[j].toList) (hmag j hj.1 hj.2) hokj hyj
      rw [← hnp] at this
      have hq : at0 (q.mapIdx fun i q => up gridBits (rowErrA P
          ((intRows (.affine s rows b)).row i).size (ofGrid q.2.2))) j =
          up gridBits (rowErrA P rows[j].size (ofGrid (q.getD j default).2.2)) := by
        have hjq : j < q.size := by omega
        rw [← hn j hj.1]
        simp [at0, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjq]
      rw [hq]
      refine le_ofGrid_up ?_
      rw [sdotR_cast]
      exact_mod_cast this
    · rw [at0_out (x := y) (by omega), at0_out (x := Array.mapIdx _ q) (by simp; omega),
        ofGrid_zero]
      simp
  refine ⟨⟨by simp [castA_size, hsz, m1], by simp [castA_size, hsz, m1], fun j => ?_⟩, key⟩
  have hkj := abs_le.1 (key j)
  rw [at0_zipWith, at0_zipWith]
  by_cases hj : j < q.size
  · obtain ⟨b1, b2⟩ := m2 j (by omega)
    have hev : at0 ((GOp.affine s rows b).evalR (vals.map castA)) j = at0 (Array.zipWith
        (fun row (bi : ℚ) => (bi : ℝ) + sdotR row (castA (nodeQ vals s))) rows b) j := by
      simp only [GOp.evalR, node_cast]
    rw [← hev] at b1 b2
    have e1 : q.getD j default = q[j] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
    rw [e1] at b1 b2
    rw [dite_eq_left_of_eq_true (eq_true ⟨hj, by simpa using hj⟩),
      dite_eq_left_of_eq_true (eq_true ⟨hj, by simpa using hj⟩)]
    have e2 := at0_eq (q.mapIdx fun i q => up gridBits (rowErrA P
      ((intRows (.affine s rows b)).row i).size (ofGrid q.2.2))) j
    rw [dite_eq_left_of_eq_true (eq_true (by simpa using hj))] at e2
    rw [← e2, ofGrid_cast, ofGrid_cast]
    rw [ofGrid_cast] at b1 b2 hkj
    push_cast
    rw [sub_div, add_div]
    exact ⟨by linarith, by linarith⟩
  · rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)), at0_out (x := castA y)
        (by rw [castA_size]; omega)]
    simp

/-- **The errors of exact results rounded one by one** are within `roundErr`. -/
lemma roundErr_le {P : Prec} {bs : Boxes} {vals : Array (Array ℚ)} {op : GOp} {v y : Array ℚ}
    (hv : BoxQ (op.box bs).1 (op.box bs).2 v) (he : castA v = op.evalR (vals.map castA))
    (hok : (List.zipWith (fun lo hi => addOk P (amax lo hi)) (op.box bs).1.toList
      (op.box bs).2.toList).all id = true)
    (hy : List.Forall₂ (AddF P) v.toList y.toList) (j : ℕ) :
    |at0 (castA y) j - at0 (op.evalR (vals.map castA)) j| ≤
      ((ofGrid (at0 (roundErr P bs op) j) : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := boxQ_iff.1 hv
  obtain ⟨hl, h⟩ := forall₂_getD hy
  simp only [Array.length_toList] at hl
  rw [← he, at0_castA, at0_castA]
  unfold roundErr
  dsimp only
  rw [at0_zipWith]
  split_ifs with hj
  · have hyj := h j (by simp; omega)
    have hj' : j < v.size := by omega
    simp only [Array.getElem_toList, at0_toList] at hyj
    have e : v[j] = at0 v j := by rw [at0_eq]; simp [hj']
    rw [e] at hyj
    simp only [List.all_eq_true, id_eq] at hok
    have hokj := hok (addOk P (amax (op.box bs).1[j] (op.box bs).2[j])) (by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [hj], by simp⟩)
    have h3j := h3 j
    rw [at0_eq (op.box bs).1, at0_eq (op.box bs).2] at h3j
    simp only [hj.1, hj.2, dite_true] at h3j
    refine le_ofGrid_up ?_
    exact_mod_cast addF_err (abs_le_amax h3j.1 h3j.2) hokj hyj
  · rw [at0_out (x := y) (by omega), at0_out (x := v) (by omega)]
    simp [ofGrid_zero]

/-- **The rounding errors of one operation** that is not affine: on values in the boxes, each entry
of its output as run is within `errF` of the exact one. -/
theorem errF_le {P : Prec} {L : Lib} {bs : Boxes} {vals : Array (Array ℚ)} (op : GOp)
    (hB : ∀ i ∈ reads op, BoxQ (nodeB bs i).1 (nodeB bs i).2 (nodeQ vals i))
    (hs : isSmooth op = false) (ha : ∀ s rows b, op ≠ .affine s rows b)
    (hok : op.okF P L bs = true) {y : Array ℚ} (hy : op.RunF P L vals y) (j : ℕ) :
    |at0 (castA y) j - at0 (op.evalR (vals.map castA)) j| ≤
      ((ofGrid (at0 (errF P bs op) j) : ℚ) : ℝ) := by
  have h00 : at0 (#[] : Array ℤ) j = 0 := by simp [at0]
  cases op with
  | affine s rows b => exact absurd rfl (ha s rows b)
  | relu s =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.evalR, errF, node_cast]
    rw [at0_castA, at0_map, at0_map, castA_size, at0_castA]
    split_ifs <;> simp [h00, ofGrid_zero]
  | leaky s a =>
    simp only [GOp.RunF] at hy
    obtain ⟨hl, h⟩ := forall₂_getD hy
    have hsz : y.size = (nodeQ vals s).size := by simpa using hl.symm
    simp only [GOp.evalR, errF, node_cast]
    rw [at0_castA, at0_map, castA_size, at0_castA]
    by_cases hj : j < (nodeQ vals s).size
    · have hb := (hB s (by simp [reads])).at0 j
      have hyj := h j (by simpa using hj)
      simp only [Array.getElem_toList, at0_toList] at hyj
      have hx : (nodeQ vals s)[j] = at0 (nodeQ vals s) j := by rw [at0_eq]; simp [hj]
      rw [hx] at hyj
      rw [ite_eq_left hj, ← leakyR_cast]
      cases hk : leakyExact a with
      | true =>
        rcases hyj.cases with hy | ⟨hk', -⟩
        · rw [hy]; simp [h00, ofGrid_zero]
        · rw [hk] at hk'; exact absurd hk' (by decide)
      | false =>
        have hsl : (nodeB bs s).1.size = (nodeQ vals s).size := by
          simpa using ((inBox_iff _ _ _).1 (hB s (by simp [reads]))).1
        simp only [GOp.okF, List.all_eq_true, id_eq] at hok
        have hsu : (nodeB bs s).2.size = (nodeQ vals s).size := by
          simpa using ((inBox_iff _ _ _).1 (hB s (by simp [reads]))).2.1
        have hokj := hok (leakyOkF P a (at0 (nodeB bs s).1 j) (at0 (nodeB bs s).2 j)) (by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hsl, hsu, hj], by simp [at0_eq, hsl, hsu, hj]⟩)
        simp only [Bool.false_eq_true, ite_false]
        rw [at0_map, ite_eq_left (by omega)]
        refine le_ofGrid_up ?_
        exact_mod_cast leaky_err hb.1 hk hokj hyj
    · rw [ite_eq_right hj, at0_out (x := y) (by omega)]
      split_ifs with hk
      · simp [h00, ofGrid_zero]
      · rw [at0_out (x := Array.map _ _)]
        · simp [ofGrid_zero]
        · have := ((inBox_iff _ _ _).1 (hB s (by simp [reads]))).1
          simp only [Array.length_toList] at this
          simp; omega
  | add a b =>
    simp only [GOp.RunF] at hy
    obtain ⟨hl, h⟩ := forall₂_getD hy
    have hsz : y.size = min (nodeQ vals a).size (nodeQ vals b).size := by simpa using hl.symm
    simp only [GOp.evalR, errF, node_cast]
    have ba := (inBox_iff _ _ _).1 (hB a (by simp [reads]))
    have bb := (inBox_iff _ _ _).1 (hB b (by simp [reads]))
    simp only [Array.length_toList, at0_toList] at ba bb
    simp only [GOp.okF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at hok
    rw [at0_castA, at0_zipWith', castA_size, castA_size, at0_castA, at0_castA, at0_rangeMap]
    by_cases hj : j < (nodeQ vals a).size ∧ j < (nodeQ vals b).size
    · have hyj := h j (by simp; omega)
      have e : (List.zipWith (· + ·) (nodeQ vals a).toList (nodeQ vals b).toList)[j]'(by
          simp; omega) = at0 (nodeQ vals a) j + at0 (nodeQ vals b) j := by
        simp [at0_eq, hj.1, hj.2]
      rw [e, at0_toList] at hyj
      have hokj := hok.2 (addOk P (amax (at0 (nodeB bs a).1 j + at0 (nodeB bs b).1 j)
          (at0 (nodeB bs a).2 j + at0 (nodeB bs b).2 j))) (by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [ba.1, ba.2.1, bb.1, bb.2.1, hj],
          by simp [at0_eq, ba.1, ba.2.1, bb.1, bb.2.1, hj]⟩)
      rw [ite_eq_left hj, ite_eq_left (by omega)]
      refine le_ofGrid_up ?_
      have := addF_err (abs_le_amax (add_le_add (ba.2.2 j).1 (bb.2.2 j).1)
        (add_le_add (ba.2.2 j).2 (bb.2.2 j).2)) hokj hyj
      exact_mod_cast this
    · have hsab : (nodeQ vals a).size = (nodeQ vals b).size := by
        rw [← ba.1, ← bb.1]; exact hok.1
      rw [ite_eq_right hj, at0_out (x := y) (by omega), ite_eq_right (by omega)]
      simp [ofGrid_zero]
  | mul a b =>
    simp only [GOp.okF, roundOk, Bool.and_eq_true] at hok
    exact roundErr_le (exact_mem hB hok.1 (mul_cast vals a b)) (mul_cast vals a b) hok.2 hy j
  | square s =>
    simp only [GOp.okF, roundOk, Bool.and_eq_true] at hok
    exact roundErr_le (exact_mem hB hok.1 (square_cast vals s)) (square_cast vals s) hok.2 hy j
  | maxpool s groups =>
    simp only [GOp.RunF] at hy
    subst hy
    simp only [GOp.evalR, errF, node_cast]
    rw [at0_castA, at0_map', at0_map']
    split_ifs with hj
    · have hc : ∀ g, (gmax (nodeQ vals s) g : ℝ) = gmaxR (castA (nodeQ vals s)) g := fun g =>
        le_antisymm (gmax_le_gmaxR (fun k => (at0_castA _ k).ge) g)
          (gmaxR_le_gmax (fun k => (at0_castA _ k).le) g)
      rw [hc]; simp [h00, ofGrid_zero]
    · simp [h00, ofGrid_zero]
  | sigmoid _ => simp [isSmooth] at hs
  | tanh _ => simp [isSmooth] at hs
  | softmax _ => simp [isSmooth] at hs
  | softrows _ _ => simp [isSmooth] at hs
  | exp _ => simp [isSmooth] at hs
  | recip _ => simp [isSmooth] at hs
  | sin _ => simp [isSmooth] at hs
  | cos _ => simp [isSmooth] at hs

/-- **The value of a library function lies between the lines**, moved apart by its declared
error. -/
lemma libLines_hold {P : Prec} {c : Option ℚ} {r r' : SmoothLine.Lines} {z f : ℝ} {y : ℚ}
    (hf : |f| ≤ 1) (hr : r.Holds z f) (h : libLines P r c = some r')
    (hy : ∀ a, c = some a → LibF P a f y) : r'.Holds z y := by
  cases c with
  | none => simp [libLines] at h
  | some c =>
    simp only [libLines] at h
    split_ifs at h with hc
    obtain ⟨h0, hu, he, ho⟩ := hc
    obtain rfl := Option.some.inj h
    obtain ⟨t, ht, hO⟩ := hy c rfl
    refine hr.widen ?_
    have hu' : (0 : ℝ) ≤ P.acc.u := by exact_mod_cast hu
    have h0' : (0 : ℝ) ≤ c := by exact_mod_cast h0
    -- the library's own error
    have e1 : |(t : ℝ) - f| ≤ (libErr P.acc c 1 : ℚ) := by
      refine ht.trans ?_
      unfold libErr
      push_cast
      have := mul_le_mul_of_nonneg_left hf hu'
      exact mul_le_mul_of_nonneg_left (by linarith) h0'
    -- then the rounding of the output
    have e2 : |t| ≤ 1 + libErr P.acc c 1 := by
      have h1 := abs_sub_abs_le_abs_sub (t : ℝ) f
      have : |(t : ℝ)| ≤ ((1 + libErr P.acc c 1 : ℚ) : ℝ) := by push_cast at e1 ⊢; linarith
      exact_mod_cast this
    have e3 : |(y : ℝ) - t| ≤ (outErr P (1 + libErr P.acc c 1) : ℚ) := by
      exact_mod_cast out_err e2 ho hO
    have := abs_add_le ((y : ℝ) - t) (t - f)
    rw [sub_add_sub_cancel] at this
    unfold libErr1
    push_cast at e1 e3 ⊢
    linarith

/-- **The exponential as run lies between its lines**, moved apart by its declared error and its
rounding. -/
lemma expLinesF_hold {P : Prec} {c : Option ℚ} {l u x y : ℚ} {r : SmoothLine.Lines} (h1 : l ≤ x)
    (h2 : x ≤ u) (hr : expLinesF P l u c = some r) (hy : ExpF P c x y) :
    r.Holds (x : ℝ) (y : ℝ) := by
  cases c with
  | none => simp [expLinesF] at hr
  | some c =>
    simp only [expLinesF] at hr
    split_ifs at hr with hok
    obtain rfl := Option.some.inj hr
    obtain ⟨t, -, -, t2, t3⟩ := expF_err h2 hok hy
    refine (SmoothLine.expLines_mem (by exact_mod_cast h1) (by exact_mod_cast h2)).widen ?_
    have t3' : |(y : ℝ) - t| ≤ (outErr P (expTop P.acc c u) : ℚ) := by exact_mod_cast t3
    have := abs_add_le ((y : ℝ) - t) (t - Real.exp x)
    rw [sub_add_sub_cancel] at this
    push_cast at t2 t3' ⊢
    linarith

/-- The reciprocal as run, entry by entry. -/
lemma recip_entry {P : Prec} {x y : Array ℚ}
    (h : List.Forall₂ (AddF P) (x.map (1 / ·)).toList y.toList) {j : ℕ} (hj : j < x.size) :
    AddF P (1 / at0 x j) (at0 y j) := by
  have := (forall₂_getD h).2 j (by simpa using hj)
  rw [at0_toList] at this
  simpa [at0_eq, hj] using this

/-- **The reciprocal as run lies between its lines**, moved apart by its rounding. -/
lemma recipLinesF_hold {P : Prec} {l u x y : ℚ} {r : SmoothLine.Lines} (h1 : l ≤ x)
    (h2 : x ≤ u) (hr : recipLinesF P l u = some r) (hy : AddF P (1 / x) y) :
    r.Holds (x : ℝ) (y : ℝ) := by
  simp only [recipLinesF] at hr
  split_ifs at hr with hok
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
  refine (SmoothLine.recipLines_mem hr' (by exact_mod_cast h1) (by exact_mod_cast h2)).widen ?_
  have h0 : noZero l u = true := by
    unfold SmoothLine.recipLines at hr'
    unfold noZero
    split_ifs at hr' with h h' <;> simp [*]
  obtain ⟨m1, m2⟩ := recip_mem h0 (x := (x : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
  have e := addF_err (abs_le_amax (p := 1 / u) (q := 1 / l) (x := 1 / x)
    (by exact_mod_cast m1) (by exact_mod_cast m2)) hok hy
  exact_mod_cast e

lemma abs_sigR_le (x : ℝ) : |sigR x| ≤ 1 := by
  rw [SmoothLine.sigR_eq, abs_of_nonneg (Real.sigmoid_nonneg x)]; exact Real.sigmoid_le_one x

lemma rowAt_castA (n : ℕ) (x : Array ℚ) (k : ℕ) : rowAt n (castA x) k = castA (rowAt n x k) := by
  refine Array.ext (by simp [rowAt, castA]) fun j h1 h2 => ?_
  have a : (rowAt n (castA x) k)[j] = at0 (castA x) (k * n + j) := by simp [rowAt]
  have b : (castA (rowAt n x k))[j] = ((at0 x (k * n + j) : ℚ) : ℝ) := by simp [castA, rowAt]
  rw [a, b, at0_castA]

lemma boxQ_rowAt (n k : ℕ) {l u x : Array ℚ} (h : BoxQ l u x) :
    BoxQ (rowAt n l k) (rowAt n u k) (rowAt n x k) := by
  obtain ⟨-, -, h3⟩ := boxQ_iff.1 h
  refine boxQ_iff.2 ⟨by simp [rowAt], by simp [rowAt], fun t => ?_⟩
  simp only [rowAt, at0_rangeMap]
  split_ifs
  · exact h3 _
  · exact ⟨le_rfl, le_rfl⟩

lemma softF_size {P : Prec} {shift : Bool} {c : ℚ} {x y : List ℚ} (h : SoftF P shift c x y) :
    y.length = x.length := by
  obtain ⟨m, z, e, S, -, hz, he, -, hq⟩ := h
  rw [← hq.length_eq, ← he.length_eq, ← hz.length_eq]

/-- A softmax as run has as many outputs as inputs, and so has the exact one. -/
lemma soft_size {P : Prec} {L : Lib} {vals : Array (Array ℚ)} {s : ℕ} {op : GOp}
    (hop : op = .softmax s ∨ ∃ n, op = .softrows s n) {y : Array ℚ} (hy : op.RunF P L vals y) :
    (castA y).size = (nodeQ vals s).size ∧
      (op.evalR (vals.map castA)).size = (nodeQ vals s).size := by
  rcases hop with rfl | ⟨n, rfl⟩ <;> simp only [GOp.RunF] at hy <;>
    rcases hc : L.exp with _ | c <;> simp only [hc] at hy
  · exact ⟨by rw [castA_size]; simpa using softF_size hy,
      by simp [GOp.evalR, softR, node_cast, castA_size]⟩
  · exact ⟨by rw [castA_size, hy.1], by simp [GOp.evalR, ofRows_size, node_cast, castA_size]⟩

/-- **The errors of a softmax as run**, where `softErrs` bounds them. -/
lemma softErrs_le {P : Prec} {L : Lib} {bs : Boxes} {vals : Array (Array ℚ)} {s : ℕ} {op : GOp}
    (hop : op = .softmax s ∨ ∃ n, op = .softrows s n)
    (hB : BoxQ (nodeB bs s).1 (nodeB bs s).2 (nodeQ vals s)) (hok : op.okF P L bs = true)
    {y : Array ℚ} (hy : op.RunF P L vals y)
    (hE : (softErrs P L (softLen (nodeB bs s).1.size op) (nodeB bs s).1
      (nodeB bs s).2).isEmpty = false) (j : ℕ) :
    |at0 (castA y) j - at0 (op.evalR (vals.map castA)) j| ≤
      ((ofGrid (at0 (softErrs P L (softLen (nodeB bs s).1.size op) (nodeB bs s).1
        (nodeB bs s).2) j) : ℚ) : ℝ) := by
  obtain ⟨b1, b2, b3⟩ := boxQ_iff.1 hB
  unfold softErrs at hE ⊢
  rcases hc : L.exp with _ | c <;> simp only [hc] at hE ⊢
  · simp at hE
  split_ifs at hE ⊢ with hW
  · simp only [Bool.and_eq_true] at hW
    obtain ⟨hsh, hW⟩ := hW
    rw [Array.all_eq_true] at hW
    -- one row at a time
    have row : ∀ {n k t : ℕ} {z : Array ℚ}, n = softLen (nodeB bs s).1.size op →
        k < (nodeB bs s).1.size / n → t < n →
        SoftF P true c (rowAt n (nodeQ vals s) k).toList z.toList →
        |at0 (castA z) t - at0 (softR (rowAt n (castA (nodeQ vals s)) k)) t| ≤
          (SoftmaxError.total P c (SoftmaxError.width (rowAt n (nodeB bs s).1 k).toList
            (rowAt n (nodeB bs s).2 k).toList) n : ℚ) := by
      intro n k t z hn hk ht hz
      subst hn
      have hbox : BoxQ (rowAt (softLen (nodeB bs s).1.size op) (nodeB bs s).1 k)
          (rowAt (softLen (nodeB bs s).1.size op) (nodeB bs s).2 k)
          (rowAt (softLen (nodeB bs s).1.size op) (nodeQ vals s) k) := boxQ_rowAt _ _ hB
      have hsz : (rowAt (softLen (nodeB bs s).1.size op) (nodeQ vals s) k).size =
          softLen (nodeB bs s).1.size op := by simp [rowAt]
      have h := SoftmaxError.soft_err hbox (by
        have := hW k (by simpa using hk)
        rw [hsz]; simpa using this) hz (j := t) (by rw [hsz]; exact ht)
      rwa [hsz, ← rowAt_castA] at h
    have grid : ∀ {n : ℕ} {z : ℝ}, 0 < n → n = softLen (nodeB bs s).1.size op →
        j < (nodeB bs s).1.size → j / n < (nodeB bs s).1.size / n →
        z ≤ (SoftmaxError.total P c (SoftmaxError.width (rowAt n (nodeB bs s).1 (j / n)).toList
            (rowAt n (nodeB bs s).2 (j / n)).toList) n : ℚ) →
        z ≤ ((ofGrid (at0 ((Array.range (nodeB bs s).1.size).map fun j =>
          (((Array.range ((nodeB bs s).1.size / n)).map fun k =>
            SoftmaxError.width (rowAt n (nodeB bs s).1 k).toList
              (rowAt n (nodeB bs s).2 k).toList).map fun w =>
                up gridBits (SoftmaxError.total P c w n)).getD (j / n) 0) j) : ℚ) : ℝ) := by
      intro n z _ _ hj hk h
      rw [at0_rangeMap, ite_eq_left hj]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hk,
        ite_true, Option.map_some, Option.getD_some]
      exact le_ofGrid_up h
    by_cases hj : j < (nodeB bs s).1.size
    · rcases hop with rfl | ⟨n, rfl⟩
      · simp only [softLen] at row grid ⊢
        simp only [GOp.RunF, hc, hsh] at hy
        have hn0 : 0 < (nodeB bs s).1.size := by omega
        refine grid hn0 rfl hj (by
          rw [Nat.div_eq_of_lt hj]; exact Nat.div_pos le_rfl hn0) ?_
        have e : rowAt (nodeB bs s).1.size (nodeQ vals s) 0 = nodeQ vals s := by
          refine Array.ext (by simp [rowAt, b1]) fun k h1 h2 => ?_
          simp [rowAt, at0_eq, h2]
        have := row (n := (nodeB bs s).1.size) (k := 0) (t := j) (z := y) rfl
          (Nat.div_pos le_rfl hn0) hj (by rw [e]; exact hy)
        rw [rowAt_castA, e] at this
        rw [Nat.div_eq_of_lt hj]
        simpa [GOp.evalR, node_cast] using this
      · simp only [softLen] at row grid ⊢
        simp only [GOp.RunF, hc, hsh] at hy
        simp only [GOp.okF, hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨hn0, -⟩, hmod⟩ := hok
        have hk : j / n < (nodeB bs s).1.size / n := by
          rw [Nat.div_lt_iff_lt_mul hn0, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
          exact hj
        refine grid hn0 rfl hj hk ?_
        have := row (n := n) (k := j / n) (t := j % n) rfl hk (Nat.mod_lt j hn0)
          (hy.2 (j / n) (b1 ▸ hk))
        have e1 : at0 (castA (rowAt n y (j / n))) (j % n) = at0 (castA y) j := by
          rw [at0_castA, at0_castA]
          simp only [rowAt, at0_rangeMap, ite_eq_left (Nat.mod_lt j hn0)]
          rw [mul_comm, Nat.div_add_mod]
        rw [e1] at this
        simp only [GOp.evalR, node_cast, at0_ofRows, castA_size, ← b1, ite_eq_left hj]
        exact this
    · have hys := soft_size hop hy
      rw [← b1] at hys
      rw [at0_out (by rw [hys.1]; omega), at0_out (by rw [hys.2]; omega), at0_rangeMap,
        ite_eq_right hj]
      simp [ofGrid_zero]
  · simp at hE

/-- **A softmax as run**: its output lies in the box of `softStep`, and within its errors of the
exact one, where they are bounded. -/
lemma softStep_mem {P : Prec} {L : Lib} {bs : Boxes} {vals : Array (Array ℚ)} {op : GOp}
    (hB : ∀ s ∈ reads op, BoxQ (nodeB bs s).1 (nodeB bs s).2 (nodeQ vals s))
    (hs : isSoft op = true) {y : Array ℚ} (hy : op.RunF P L vals y)
    {r : (Array ℚ × Array ℚ) × Array ℤ}
    (hr : (arithF P L).step (intRows op) bs op = some r) :
    BoxA r.1.1 r.1.2 (castA y) ∧ (HasErr op r.2 → ∀ j,
      |at0 (castA y) j - at0 (op.evalR (vals.map castA)) j| ≤ ((ofGrid (at0 r.2 j) : ℚ) : ℝ)) := by
  obtain ⟨s, hop⟩ : ∃ s, op = .softmax s ∨ ∃ n, op = .softrows s n := by
    cases op <;> simp [isSoft] at hs ⊢
  have hr' : (if op.okF P L bs then some (softStep P L bs s op) else none) = some r := by
    rcases hop with rfl | ⟨n, rfl⟩ <;> exact hr
  have hBs : BoxQ (nodeB bs s).1 (nodeB bs s).2 (nodeQ vals s) := hB s (by
    rcases hop with rfl | ⟨n, rfl⟩ <;> simp [reads])
  split_ifs at hr' with hok
  obtain rfl := (Option.some.inj hr').symm
  have hbox := boxA_cast.2 (GOp.boxF_mem P L op hB hok hy)
  have hexact : BoxA (op.box bs).1 (op.box bs).2 (op.evalR (vals.map castA)) := by
    refine GOp.box_mem op (fun i hi => by rw [node_cast]; exact boxA_cast.2 (hB i hi)) ?_
    rcases hop with rfl | ⟨n, rfl⟩ <;> rfl
  have err := softErrs_le hop hBs hok hy
  have hsize : (softErrs P L (softLen (nodeB bs s).1.size op) (nodeB bs s).1
      (nodeB bs s).2).isEmpty = false → (softErrs P L (softLen (nodeB bs s).1.size op)
        (nodeB bs s).1 (nodeB bs s).2).size = (nodeQ vals s).size := by
    rw [← (boxQ_iff.1 hBs).1]
    unfold softErrs
    rcases L.exp with _ | c <;> dsimp only
    · simp
    · split_ifs <;> simp
  have hys := soft_size hop hy
  unfold softStep
  dsimp only
  generalize softErrs P L (softLen (nodeB bs s).1.size op) (nodeB bs s).1 (nodeB bs s).2 = E
    at err hsize ⊢
  split_ifs with hE
  · refine ⟨hbox, fun h => ?_⟩
    rcases h with h | h
    · rcases hop with rfl | ⟨n, rfl⟩ <;> simp [isSmooth] at h
    · rw [hE] at h; exact absurd h.2 (by simp)
  · have err := err (by simpa using hE)
    have hsize := hsize (by simpa using hE)
    obtain ⟨x1, x2, x3⟩ := hexact
    obtain ⟨y1, y2, y3⟩ := hbox
    have h1 : ∀ j < (nodeQ vals s).size, at0 (Array.zipWith (fun q e => q - ofGrid e)
        (op.box bs).1 E) j = at0 (op.box bs).1 j - ofGrid (at0 E j) := fun j hj => by
      rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩), at0_eq, at0_eq,
        dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    have h2 : ∀ j < (nodeQ vals s).size, at0 (Array.zipWith (fun q e => q + ofGrid e)
        (op.box bs).2 E) j = at0 (op.box bs).2 j + ofGrid (at0 E j) := fun j hj => by
      rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩), at0_eq, at0_eq,
        dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    refine ⟨⟨by simp; omega, by simp; omega, fun j => ?_⟩, fun _ => err⟩
    dsimp only
    by_cases hj : j < (nodeQ vals s).size
    · rw [at0_zipWith', at0_zipWith', ite_eq_left ⟨by omega, by simp; omega⟩,
        ite_eq_left ⟨by omega, by simp; omega⟩, h1 j hj, h2 j hj]
      have e := abs_le.1 (err j)
      push_cast
      exact ⟨max_le (y3 j).1 (by linarith [(x3 j).1, e.1]),
        le_min (y3 j).2 (by linarith [(x3 j).2, e.2])⟩
    · rw [at0_out (x := Array.zipWith max _ _) (by simp; omega),
        at0_out (x := Array.zipWith min _ _) (by simp; omega), at0_out (x := castA y) (by omega)]
      simp

/-- **A run in floating point meets the model of errors `arithF`.** -/
theorem run_float {P : Prec} {L : Lib} {ops : Array GOp} (h : wellFormed ops = true)
    {x : Array ℚ} {vals : Array (Array ℚ)} (hr : GRunF P L ops.toList #[x] vals) :
    Run (arithF P L) ops (vals.map castA) := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hstep : ∀ i < ops.size, (ops.getD i default).RunF P L vals (nodeQ vals (i + 1)) := by
    intro i hi
    have hop : ops.getD i default = ops.toList[i]'(by simpa using hi) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
    have := (gRunF_step ops.toList #[x] vals hr).2.2 i (by simpa using hi) fun s hs => by
      have := h i hi s (by rw [hop]; exact hs)
      simp; omega
    rw [hop]
    simpa [Nat.add_comm] using this
  refine ⟨h, fun i hi bs hB r hr => ?_, fun i hi s hs j hj l u h1 h2 r hr => ?_,
    fun h => absurd h (by simp [arithF]), fun i hi h => ?_⟩
  · have hst := hstep i hi
    rw [node_cast]
    have hB' : ∀ s ∈ reads (ops.getD i default),
        BoxQ (nodeB bs s).1 (nodeB bs s).2 (nodeQ vals s) := fun s hs => by
      have := hB s hs
      rw [node_cast] at this
      exact boxA_cast.1 this
    generalize ops.getD i default = op at hr hst hB' ⊢
    by_cases ha : ∃ s rows b, op = .affine s rows b
    · obtain ⟨s, rows, b, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := affineF_mem s rows b (hB' s (by simp [reads])) hst hr
      exact ⟨h1, fun _ => h2⟩
    · push Not at ha
      by_cases hsf : isSoft op = true
      · exact softStep_mem hB' hsf hst hr
      · have hr' : (if op.okF P L bs then some (op.boxF P L bs, errF P bs op) else none) =
            some r := by
          cases op <;> first | exact absurd rfl (ha _ _ _) | exact absurd rfl hsf | exact hr
        split_ifs at hr' with hok
        obtain rfl := (Option.some.inj hr').symm
        exact ⟨boxA_cast.2 (GOp.boxF_mem P L op hB' hok hst),
          fun hs => errF_le op hB' (hs.resolve_right fun h => hsf h.1) ha hok hst⟩
  · have hst := hstep i hi
    rw [node_cast, castA_size] at hj
    rw [node_cast, at0_castA] at h1 h2 ⊢
    rw [node_cast, at0_castA]
    generalize ops.getD i default = op at hs hr hst
    -- the value of entry `j` as run, from the entry that it reads
    have entry : ∀ {R : ℚ → ℚ → Prop},
        List.Forall₂ R (nodeQ vals s).toList (nodeQ vals (i + 1)).toList →
          R (at0 (nodeQ vals s) j) (at0 (nodeQ vals (i + 1)) j) := fun hR => by
      have := (forall₂_getD hR).2 j (by simpa using hj)
      rw [at0_toList] at this
      simpa [at0_eq, hj] using this
    cases op <;> simp only [lineSrc, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
    · have hy := entry hst
      refine libLines_hold (abs_sigR_le _) (SmoothLine.sigLines_mem h1 h2) hr fun a ha => ?_
      simpa only [SigF, ha] using hy
    · have hy := entry hst
      refine libLines_hold (Real.abs_tanh_lt_one _).le (SmoothLine.tanhLines_mem h1 h2) hr
        fun a ha => ?_
      simpa only [TanhF, ha] using hy
    · exact expLinesF_hold (by exact_mod_cast h1) (by exact_mod_cast h2) hr (entry hst)
    · exact recipLinesF_hold (by exact_mod_cast h1) (by exact_mod_cast h2) hr
        (recip_entry hst hj)
    · have hy := entry hst
      refine libLines_hold (Real.abs_sin_le_one _) (SmoothLine.sinLines_mem h1 h2) hr
        fun a ha => ?_
      simpa only [OptF, ha] using hy
    · have hy := entry hst
      refine libLines_hold (Real.abs_cos_le_one _) (SmoothLine.cosLines_mem h1 h2) hr
        fun a ha => ?_
      simpa only [OptF, ha] using hy
  · have hst := hstep i hi
    rw [node_cast]
    generalize ops.getD i default = op at h hst ⊢
    obtain ⟨s, hop⟩ : ∃ s, op = .softmax s ∨ ∃ n, op = .softrows s n := by
      cases op <;> simp [isSoft] at h ⊢
    have := soft_size hop hst
    rw [this.1, this.2]

/-! ### The claims -/

variable {Q : Query}

/-- What a passing check says of a run in floating point that breaks every claim of `any`. -/
lemma checkF_sound {P : Prec} {L : Lib} {t : Tree} (h : checkF P L Q t = true) {x y : Array ℚ}
    (hx : BoxQ Q.lo Q.hi x) (hy : GEvalF P L Q.ops.toList x y)
    (hV : ∀ v ∈ Q.any, ¬ Holds v (castA x) (castA y)) :
    Q.any = [] ∧ ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (castA y) ≤ (Q.claims.getD k ([], 0)).2 := by
  have hw := GraphFast.wellFormed_of_check h
  obtain ⟨vals, hrun, rfl⟩ := hy
  have hR := run_float hw hrun
  obtain ⟨hs1, hs2, -⟩ := gRunF_step _ _ _ hrun
  have hin : nodeQ vals 0 = x := by
    rw [hs2 0 (by simp)]; simp [nodeQ]
  have hn : castA (nodeQ vals Q.ops.toList.length) = node (vals.map castA) Q.ops.size := by
    rw [node_cast]; simp
  rw [hn] at hV ⊢
  refine GraphFast.checkWith_sound h hR (by simp [hs1, Nat.add_comm]) ?_ ?_
  · rw [node_cast, hin]; exact boxA_cast.2 hx
  · rw [node_cast, hin]; exact hV

/-- **If the check passes, every output that the network may give in floating point, at every input
of the box, meets every claim**: `c · y ≤ d` for each claim `(c, d)`. -/
theorem soundF_all {P : Prec} {L : Lib} {t : Tree} (h : checkF P L Q t = true) (ha : Q.any = [])
    {x y : Array ℚ} (hx : BoxQ Q.lo Q.hi x) (hy : GEvalF P L Q.ops.toList x y) :
    ∀ cd ∈ Q.claims, dotR cd.1 (castA y) ≤ cd.2 := by
  intro cd hcd
  have := (checkF_sound h hx hy (by simp [ha])).2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcd
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this k hk

/-- **If the check passes, every output that the network may give in floating point, at every input
of the box, meets at least one of the claims `any`**, when there are some. -/
theorem soundF_any {P : Prec} {L : Lib} {t : Tree} (h : checkF P L Q t = true) (ha : Q.any ≠ [])
    {x y : Array ℚ} (hx : BoxQ Q.lo Q.hi x) (hy : GEvalF P L Q.ops.toList x y) :
    ∃ v ∈ Q.any, Holds v (castA x) (castA y) := by
  by_contra hV
  push Not at hV
  exact ha (checkF_sound h hx hy hV).1

end GraphProof

end NeuralNet

end Englib
