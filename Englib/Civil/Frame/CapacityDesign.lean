/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.CapacityDesign.Defs
public import Englib.Civil.Frame.Equilibrium
public import Englib.Core.Reliability.Hierarchy

/-!
# Plane frames: capacity design with demands proved from equilibrium

Capacity design (`Core.Reliability.Hierarchy`) needs, for each protected part (a beam's shear,
a column, a foundation), its demand as a linear function of the forces of the fuses (the
plastic hinges) and of the loads. Here that function is **proved from the frame's equilibrium**:
a free body is a set of multipliers of the equilibrium equations (of some members and some
nodes: a virtual displacement), and the check verifies that the multipliers turn the
equations into `demand = other + ∑ factor · fuse`, coefficient by coefficient. So in every state
of the frame in equilibrium with the loads, the demand is that function of the hinge moments and
load factors, whatever the elastic properties; with the fuses within their overstrength, every
protected part holds.

The fuses may be hinge moments (`ms`, `me` of a member) and the factors of variable load
patterns (the lateral loads, whose size at the mechanism is not known in advance: give them a
range). Reactions at supports are quantities too, so a foundation's demand is its reaction.

## Main definitions

* `Frame.Loading`, `Frame.Loaded`: supports, fixed loads and variable load patterns (in `Defs`).
* `Frame.val`, `Frame.evalT`: the frame's quantities by number, and linear forms in them.
* `Frame.FreeBody`, `Frame.identityB`: multipliers of the equations, and the identity check.
* `Frame.capacityB`: the hierarchy check with every demand proved by a free body.

## Main statements

* `Frame.evalT_eq_of_identityB`: **a checked free body proves its demand equal to its
  expression in every loaded state in equilibrium.**
* `Frame.capacity_holds`: **every protected part holds in every loaded state in equilibrium
  whose fuses are within their overstrength.**

## Implementation notes

A demand has such a free body only when it is fixed by the hinge moments and the loads: when
the frame stays statically indeterminate after the hinges, the demand depends on the members'
stiffness, no identity exists, and the certificate cannot be made (an elastic analysis is
another claim). The members carry no span loads (put a node where a load acts). The exactness
of the hierarchy check does not carry over: fuse forces that fail a part in the hierarchy may not
all be reachable in equilibrium.

## Tags

capacity design, plastic hinge, free body, virtual work, equilibrium, overstrength, frame

## Summary

- Contents: capacity design of plane frames with each protected part's demand proved from the
  frame's equilibrium (multipliers of the equations, a virtual displacement)
- Results: **every protected part holds in every state in equilibrium with the loads whose hinge
  moments and load factors are within their overstrength**

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Finset

namespace Englib

namespace Frame

variable {n m : ℕ} (F : Frame n m)

/-! ### The quantities by number -/

section Val

variable {nv : ℕ} (s : State n m) (lam : Fin nv → ℚ)

/-- The force `r` of member `j` (`0, 1, 2, 3`: `fx`, `fy`, `ms`, `me`). -/
def memberVal (j : Fin m) (r : ℕ) : ℚ :=
  match r with
  | 0 => s.fx j
  | 1 => s.fy j
  | 2 => s.ms j
  | _ => s.me j

/-- Number `idMember j r` is the force `r` of member `j`. -/
theorem val_member (j : Fin m) {r : ℕ} (hr : r < 4) :
    val s lam (idMember j r) = memberVal s j r := by
  have hq : idMember j r - 1 = 4 * j.val + r := by simp [idMember]; omega
  have hj : ((⟨(idMember j r - 1) / 4, by omega⟩ : Fin m)) = j := by ext; simp [hq]; omega
  have hm : (idMember j r - 1) % 4 = r := by omega
  have := j.isLt
  unfold val
  split_ifs with h0 h1
  · simp [idMember] at h0
  · simp only [hj, hm]; rfl
  all_goals exfalso; omega

/-- Number `idNode m i k` is the load plus reaction of node `i` in direction `k`. -/
theorem val_node (i : Fin n) (k : Fin 3) : val s lam (idNode m i k) = s.p i k := by
  have := i.isLt
  have := k.isLt
  unfold val
  split_ifs with h0 h1 h2
  · simp [idNode] at h0
  · simp [idNode] at h1; omega
  · congr 1
    · ext; simp [idNode]; omega
    · ext; simp [idNode]; omega
  all_goals exfalso; simp [idNode] at *; omega

/-- Number `idLam n m v` is the factor of load pattern `v`. -/
theorem val_lam (v : Fin nv) : val s lam (idLam n m v.val) = lam v := by
  have := v.isLt
  unfold val
  split_ifs with h0 h1 h2 h3
  · simp [idLam] at h0
  · simp [idLam] at h1; omega
  · simp [idLam] at h2; omega
  · congr 1; ext; simp [idLam]; omega
  · simp [idLam] at h3; omega

/-- Number `0` is the constant `1`. -/
theorem val_zero : val s lam 0 = 1 := by simp [val]

/-! ### Linear forms -/

/-- A form of two parts. -/
theorem evalT_append (T U : List (ℕ × ℚ)) :
    evalT s lam (T ++ U) = evalT s lam T + evalT s lam U := by
  simp [evalT]

/-- A form times `w`. -/
theorem evalT_scale (w : ℚ) (T : List (ℕ × ℚ)) :
    evalT s lam (scaleT w T) = w * evalT s lam T := by
  simp only [evalT, scaleT, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun t _ => by ring

/-- A form made of forms, one per element of a list. -/
theorem evalT_flatMap {α : Type} (L : List α) (g : α → List (ℕ × ℚ)) :
    evalT s lam (L.flatMap g) = (L.map fun a => evalT s lam (g a)).sum := by
  induction L with
  | nil => simp [evalT]
  | cons a L ih => simp only [List.flatMap_cons, evalT_append, ih, List.map_cons, List.sum_cons]

/-- Combining equal neighbours keeps the value. -/
theorem evalT_combine : ∀ T : List (ℕ × ℚ), evalT s lam (combine T) = evalT s lam T
  | [] => rfl
  | t :: T => by
    have ih := evalT_combine T
    simp only [combine]
    split
    · next s' R h =>
      rw [h] at ih
      split_ifs with he
      · simp only [evalT, List.map_cons, List.sum_cons] at ih ⊢
        rw [← ih, he]; ring
      · simp only [evalT, List.map_cons, List.sum_cons] at ih ⊢
        rw [← ih]
    · next h =>
      rw [h] at ih
      simp only [evalT, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢
      rw [← ih]

/-- Sorting keeps the value. -/
theorem evalT_mergeSort (T : List (ℕ × ℚ)) (le : ℕ × ℚ → ℕ × ℚ → Bool) :
    evalT s lam (T.mergeSort le) = evalT s lam T := by
  unfold evalT
  exact ((List.mergeSort_perm T le).map _).sum_eq

/-- A form whose coefficients are all `0` is `0`. -/
theorem evalT_zero :
    ∀ T : List (ℕ × ℚ), (T.all fun t => t.2 == 0) = true → evalT s lam T = 0
  | [], _ => rfl
  | t :: T, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [evalT, List.map_cons, List.sum_cons, h.1, zero_mul, zero_add]
    exact evalT_zero T h.2

end Val

/-! ### The members at each node -/

/-- One member added to the lists of its ends. -/
theorem incStep_get (A : Array (List (Fin m))) (hA : A.size = n) (j : Fin m) (i : Fin n) :
    let B := (let A := A.modify (F.start j) (j :: ·)
      if F.stop j = F.start j then A else A.modify (F.stop j) (j :: ·))
    B.size = n ∧ B[i.val]?.getD [] =
      if F.start j = i ∨ F.stop j = i then j :: A[i.val]?.getD [] else A[i.val]?.getD [] := by
  have hi : i.val < A.size := hA ▸ i.isLt
  by_cases hs : F.stop j = F.start j
  · simp only [hs, ite_true]
    refine ⟨by simp [hA], ?_⟩
    simp only [Array.getElem?_modify, Array.getElem?_eq_getElem hi]
    by_cases h1 : F.start j = i
    · simp [h1]
    · have : (F.start j).val ≠ i.val := fun e => h1 (Fin.ext e)
      simp [h1, this]
  · simp only [hs, ite_false]
    refine ⟨by simp [hA], ?_⟩
    simp only [Array.getElem?_modify, Array.getElem?_eq_getElem hi]
    by_cases h1 : F.start j = i
    · have h2 : F.stop j ≠ i := fun e => hs (e.trans h1.symm)
      have : (F.stop j).val ≠ i.val := fun e => h2 (Fin.ext e)
      simp [h1, this]
    · by_cases h2 : F.stop j = i
      · have : (F.start j).val ≠ i.val := fun e => h1 (Fin.ext e)
        simp [h2, this]
      · have e1 : (F.start j).val ≠ i.val := fun e => h1 (Fin.ext e)
        have e2 : (F.stop j).val ≠ i.val := fun e => h2 (Fin.ext e)
        simp [h1, h2, e1, e2]

/-- After some members, each node's list holds those of them at the node, last first. -/
theorem incFold_get (Lst : List (Fin m)) : ∀ (A : Array (List (Fin m))), A.size = n →
    ∀ i : Fin n,
      (Lst.foldl (fun A j =>
        let A := A.modify (F.start j) (j :: ·)
        if F.stop j = F.start j then A else A.modify (F.stop j) (j :: ·)) A).size = n ∧
      (Lst.foldl (fun A j =>
        let A := A.modify (F.start j) (j :: ·)
        if F.stop j = F.start j then A else A.modify (F.stop j) (j :: ·)) A)[i.val]?.getD [] =
        (Lst.filter fun j => decide (F.start j = i ∨ F.stop j = i)).reverse ++
          A[i.val]?.getD [] := by
  induction Lst with
  | nil => intro A hA i; simp [hA]
  | cons j Lst ih =>
    intro A hA i
    obtain ⟨hs, hv⟩ := F.incStep_get A hA j i
    obtain ⟨hs', hv'⟩ := ih _ hs i
    refine ⟨by simpa using hs', ?_⟩
    simp only [List.foldl_cons]
    rw [hv', hv]
    by_cases hj : F.start j = i ∨ F.stop j = i
    · simp [hj]
    · simp [hj]

/-- **The list of node `i`: each member at the node, once.** -/
theorem incArr_spec (i : Fin n) :
    (F.incArr.getD i.val []).Nodup ∧
      ∀ j, j ∈ F.incArr.getD i.val [] ↔ (F.start j = i ∨ F.stop j = i) := by
  obtain ⟨-, h⟩ := F.incFold_get (List.finRange m) (Array.replicate n []) (by simp) i
  rw [Array.getD_eq_getD_getElem?, incArr, h]
  simp only [Array.getElem?_replicate, i.isLt, ite_true, Option.getD_some, List.append_nil]
  refine ⟨(List.nodup_reverse).2 ((List.nodup_finRange m).filter _), fun j => ?_⟩
  simp

/-! ### Equilibrium with span loads and pinned members -/

/-- Balance of every member and every node of a frame whose members carry the span loads `sp`
and whose pinned members have no end moments: `Equilibrium` with the span loads added (each
member's moment balance about its start, and at its end node its force less its load). -/
structure SpanEquilibrium (sp : Spans m) (s : State n m) : Prop where
  /-- Moments of a member about its start. -/
  member : ∀ j, s.ms j + s.me j = F.dx j * s.fy j - F.dy j * s.fx j + sp.w j * F.lenSq j / 2
  /-- Horizontal forces at a node. -/
  nodeX : ∀ i, F.taken s.fx (fun j => -s.fx j - F.loadX sp j) i = s.px i
  /-- Vertical forces at a node. -/
  nodeY : ∀ i, F.taken s.fy (fun j => -s.fy j - F.loadY sp j) i = s.py i
  /-- Moments at a node. -/
  nodeM : ∀ i, F.taken s.ms s.me i = s.pm i
  /-- No moment at the start of a pinned member. -/
  pinS : ∀ j, sp.pinned j = true → s.ms j = 0
  /-- No moment at the end of a pinned member. -/
  pinE : ∀ j, sp.pinned j = true → s.me j = 0

/-- Without span loads or pinned members, it is `Equilibrium`. -/
theorem spanEquilibrium_none {s : State n m} (h : F.Equilibrium s) :
    F.SpanEquilibrium (Spans.none m) s where
  member j := by simp [Spans.none, h.member j]
  nodeX i := by simpa [loadX, Spans.none] using h.nodeX i
  nodeY i := by simpa [loadY, Spans.none] using h.nodeY i
  nodeM := h.nodeM
  pinS j hj := by simp [Spans.none] at hj
  pinE j hj := by simp [Spans.none] at hj

/-- **A fuse that is a member's axial force**: with `ℓ ≥ 0` and `L² ≤ ℓ²` (`L` the length), the
form `axialT` is the axial force `N` times `L / ℓ`, between `0` and `1`; so when `N` is
within a range `[lo, hi]` with `lo ≤ 0 ≤ hi`, the form is too. Here the axial force is
`N = -(fx dx + fy dy) / L` (tension positive), a real number. -/
theorem axial_scaled {nv : ℕ} (s : State n m) (lam : Fin nv → ℚ) (j : Fin m) {ℓ : ℚ}
    (hℓ : 0 < ℓ) (hL : F.lenSq j ≤ ℓ ^ 2) (hpos : 0 < F.lenSq j) {lo hi : ℝ} (hlo : lo ≤ 0)
    (hhi : 0 ≤ hi)
    (hN : lo ≤ -(s.fx j * F.dx j + s.fy j * F.dy j) / Real.sqrt (F.lenSq j) ∧
      -(s.fx j * F.dx j + s.fy j * F.dy j) / Real.sqrt (F.lenSq j) ≤ hi) :
    lo ≤ (evalT s lam (F.axialT j ℓ) : ℝ) ∧ (evalT s lam (F.axialT j ℓ) : ℝ) ≤ hi := by
  set N : ℝ := -(s.fx j * F.dx j + s.fy j * F.dy j) / Real.sqrt (F.lenSq j)
  set L : ℝ := Real.sqrt (F.lenSq j)
  have hLpos : 0 < L := Real.sqrt_pos.2 (by exact_mod_cast hpos)
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hLle : L ≤ ℓ := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hL
  have hval : (evalT s lam (F.axialT j ℓ) : ℝ) = N * (L / ℓ) := by
    simp only [axialT, evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      val_member s lam j (show 0 < 4 by omega), val_member s lam j (show 1 < 4 by omega),
      memberVal]
    push_cast
    simp only [N]
    field_simp
    ring
  have ht0 : 0 ≤ L / ℓ := by positivity
  have ht1 : L / ℓ ≤ 1 := (div_le_one hℓR).2 hLle
  rw [hval]
  obtain ⟨h1, h2⟩ := hN
  constructor
  · rcases le_total 0 N with hN0 | hN0
    · exact hlo.trans (mul_nonneg hN0 ht0)
    · nlinarith
  · rcases le_total 0 N with hN0 | hN0
    · nlinarith
    · exact (mul_nonpos_of_nonpos_of_nonneg hN0 ht0).trans hhi

/-! ### The equations are `0` in equilibrium -/

section Equations

variable {nv : ℕ} {s : State n m} {lam : Fin nv → ℚ} {sp : Spans m}

/-- The moment balance of a member is `0` in equilibrium. -/
theorem memberEqT_zero (h : F.SpanEquilibrium sp s) (j : Fin m) :
    evalT s lam (F.memberEqT sp j) = 0 := by
  simp only [memberEqT, evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    val_member s lam j (show 2 < 4 by omega), val_member s lam j (show 3 < 4 by omega),
    val_member s lam j (show 1 < 4 by omega), val_member s lam j (show 0 < 4 by omega),
    memberVal, val_zero]
  have := h.member j
  linarith

/-- What a member takes at a node in direction `k`. -/
def takeVal (sp : Spans m) (s : State n m) (i : Fin n) (k : Fin 3) (j : Fin m) : ℚ :=
  match k with
  | 0 => (if F.start j = i then s.fx j else 0) +
      if F.stop j = i then -s.fx j - F.loadX sp j else 0
  | 1 => (if F.start j = i then s.fy j else 0) +
      if F.stop j = i then -s.fy j - F.loadY sp j else 0
  | 2 => (if F.start j = i then s.ms j else 0) + if F.stop j = i then s.me j else 0

/-- The form of what a member takes, evaluated. -/
theorem evalT_takeT (i : Fin n) (k : Fin 3) (j : Fin m) :
    evalT s lam (F.takeT sp i k j) = F.takeVal sp s i k j := by
  have h0 := val_member s lam j (show 0 < 4 by omega)
  have h1 := val_member s lam j (show 1 < 4 by omega)
  have h2 := val_member s lam j (show 2 < 4 by omega)
  have h3 := val_member s lam j (show 3 < 4 by omega)
  have hz := val_zero s lam
  simp only [memberVal] at h0 h1 h2 h3
  match k with
  | 0 => by_cases a : F.start j = i <;> by_cases b : F.stop j = i <;>
      simp [takeT, takeVal, evalT, a, b, h0, hz] <;> ring
  | 1 => by_cases a : F.start j = i <;> by_cases b : F.stop j = i <;>
      simp [takeT, takeVal, evalT, a, b, h1, hz] <;> ring
  | 2 => by_cases a : F.start j = i <;> by_cases b : F.stop j = i <;>
      simp [takeT, takeVal, evalT, a, b, h2, h3]

/-- What the members take, summed over the list of the node, is the sum over all members. -/
theorem sum_inc_takeVal (i : Fin n) (k : Fin 3) :
    ((F.incArr.getD i.val []).map (F.takeVal sp s i k)).sum = ∑ j, F.takeVal sp s i k j := by
  obtain ⟨hnd, hmem⟩ := F.incArr_spec i
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have hn : ¬ (F.start j = i ∨ F.stop j = i) := fun h' =>
    hj (List.mem_toFinset.2 ((hmem j).2 h'))
  push Not at hn
  match k with
  | 0 => simp [takeVal, hn.1, hn.2]
  | 1 => simp [takeVal, hn.1, hn.2]
  | 2 => simp [takeVal, hn.1, hn.2]

/-- The sum over all members is what they take at the node. -/
theorem sum_takeVal (i : Fin n) (k : Fin 3) :
    ∑ j, F.takeVal sp s i k j =
      match k with
      | 0 => F.taken s.fx (fun j => -s.fx j - F.loadX sp j) i
      | 1 => F.taken s.fy (fun j => -s.fy j - F.loadY sp j) i
      | 2 => F.taken s.ms s.me i := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- The balance of a node is `0` in equilibrium. -/
theorem nodeEqT_zero (h : F.SpanEquilibrium sp s) (i : Fin n) (k : Fin 3) :
    evalT s lam (F.nodeEqT sp (F.incArr.getD i.val []) i k) = 0 := by
  rw [nodeEqT, evalT_append, evalT_flatMap]
  simp only [evalT_takeT]
  rw [F.sum_inc_takeVal i k, F.sum_takeVal i k]
  simp only [evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_node]
  match k with
  | 0 => simp only [State.p, h.nodeX i]; ring
  | 1 => simp only [State.p, h.nodeY i]; ring
  | 2 => simp only [State.p, h.nodeM i]; ring

/-- Where there is no support, the load equation is `0` for a loaded state. -/
theorem loadEqT_zero {L : Loading n} {lam : Fin L.nv → ℚ} (hL : Loaded L s lam) (i : Fin n)
    (k : Fin 3) (hk : L.restrained i k = false) :
    evalT s lam (loadEqT (m := m) L i k) = 0 := by
  rw [loadEqT, evalT_append]
  simp only [evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_node,
    val_zero, List.map_map, Function.comp_def, val_lam]
  rw [hL i k hk]
  have : ((List.finRange L.nv).map fun v => -L.pat v i k * lam v).sum =
      -((List.finRange L.nv).map fun v => lam v * L.pat v i k).sum := by
    rw [show ((List.finRange L.nv).map fun v => -L.pat v i k * lam v) =
        (List.finRange L.nv).map (fun v => (-1) * (lam v * L.pat v i k)) from
      List.map_congr_left fun v _ => by ring, List.sum_map_mul_left]
    ring
  rw [this]; ring

/-- **The equations times their multipliers are `0`** in every loaded state in equilibrium. -/
theorem comboT_zero {L : Loading n} {lam : Fin L.nv → ℚ} (h : F.SpanEquilibrium sp s)
    (hL : Loaded L s lam) (B : FreeBody n m) :
    evalT s lam (F.comboT L sp F.incArr B) = 0 := by
  rw [comboT, evalT_append, evalT_append, evalT_flatMap, evalT_flatMap, evalT_flatMap]
  have h1 : (B.members.map fun t => evalT s lam (scaleT t.2 (F.memberEqT sp t.1))) =
      B.members.map fun _ => 0 :=
    List.map_congr_left fun t _ => by rw [evalT_scale, F.memberEqT_zero h, mul_zero]
  have h2 : (B.nodes.map fun e => evalT s lam ((List.finRange 3).flatMap fun k =>
      scaleT (FreeBody.weight e.2 k) (F.nodeEqT sp (F.incArr.getD e.1.val []) e.1 k ++
        (if L.restrained e.1 k then [] else loadEqT (m := m) L e.1 k)))) =
      B.nodes.map fun _ => 0 := by
    refine List.map_congr_left fun e _ => ?_
    rw [evalT_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    rw [evalT_scale, evalT_append, F.nodeEqT_zero h]
    by_cases hk : L.restrained e.1 k
    · simp [hk, evalT]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rw [loadEqT_zero hL e.1 k (by simpa using hk)]; ring
  have h3 : (B.pins.map fun e => evalT s lam
      (if sp.pinned e.1 then [(idMember e.1 2, e.2.1), (idMember e.1 3, e.2.2)] else [])) =
      B.pins.map fun _ => 0 := by
    refine List.map_congr_left fun e _ => ?_
    by_cases hp : sp.pinned e.1
    · simp only [hp, ↓reduceIte, evalT, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, val_member s lam e.1 (show 2 < 4 by omega),
        val_member s lam e.1 (show 3 < 4 by omega), memberVal, h.pinS e.1 hp, h.pinE e.1 hp]
      ring
    · simp [hp, evalT]
  rw [h1, h2, h3]
  simp

end Equations

/-- **A checked free body proves its demand**: in every loaded state in equilibrium, the
demand equals its expression `rhs`. -/
theorem evalT_eq_of_identityB {L : Loading n} {sp : Spans m} {B : FreeBody n m}
    {demand rhs : List (ℕ × ℚ)} (hid : F.identityB L sp F.incArr B demand rhs = true)
    {s : State n m} {lam : Fin L.nv → ℚ} (h : F.SpanEquilibrium sp s) (hL : Loaded L s lam) :
    evalT s lam demand = evalT s lam rhs := by
  unfold identityB at hid
  have h0 := evalT_zero s lam _ hid
  rw [evalT_combine, evalT_mergeSort, evalT_append, evalT_append, evalT_scale, evalT_scale,
    F.comboT_zero h hL B] at h0
  linarith

/-- The form `rhsT` is the hierarchy's demand with the fuses' values. -/
theorem evalT_rhsT {nv f : ℕ} (s : State n m) (lam : Fin nv → ℚ)
    (fuseForm : Fin f → List (ℕ × ℚ)) (P : Hierarchy.Part f) :
    evalT s lam (rhsT fuseForm P) = P.demand fun k => evalT s lam (fuseForm k) := by
  have : evalT s lam (rhsT fuseForm P) =
      P.other * val s lam 0 + evalT s lam (P.terms.flatMap fun t => scaleT t.2 (fuseForm t.1))
      := by
    simp only [rhsT, evalT, List.map_cons, List.sum_cons]
  rw [this, evalT_flatMap, val_zero, mul_one]
  simp only [evalT_scale, Hierarchy.Part.demand]

/-- **Every protected part holds**: if the check passes, then in every state of the frame in
equilibrium with the loads (fixed loads, and the patterns times any factors), whose fuses (hinge
moments and load factors) are within their overstrength, the demand of every protected part, a
form in the frame's quantities, is within the part's strengths. -/
theorem capacity_holds {L : Loading n} {sp : Spans m} {f : ℕ}
    {fuseForm : Fin f → List (ℕ × ℚ)} {D : Hierarchy.Design f}
    {bodies : List (FreeBody n m × List (ℕ × ℚ))}
    (hc : F.capacityB L sp fuseForm D bodies = true) {s : State n m} {lam : Fin L.nv → ℚ}
    (h : F.SpanEquilibrium sp s) (hL : Loaded L s lam)
    (hx : D.Within fun k => evalT s lam (fuseForm k)) :
    ∀ e ∈ D.parts.zip bodies, (∀ l ∈ e.1.lo, l ≤ evalT s lam e.2.2) ∧
      evalT s lam e.2.2 ≤ e.1.hi := by
  simp only [capacityB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hok, -⟩, hall⟩ := hc
  intro e he
  have hP : e.1 ∈ D.parts := (List.of_mem_zip he).1
  have hid := hall e he
  rw [F.evalT_eq_of_identityB hid h hL, evalT_rhsT]
  exact D.within_parts hok hx e.1 hP

/-- Every protected part has its free body (the lists have the same length). -/
theorem capacity_length {L : Loading n} {sp : Spans m} {f : ℕ}
    {fuseForm : Fin f → List (ℕ × ℚ)} {D : Hierarchy.Design f}
    {bodies : List (FreeBody n m × List (ℕ × ℚ))}
    (hc : F.capacityB L sp fuseForm D bodies = true) : bodies.length = D.parts.length := by
  simp only [capacityB, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.2

end Frame

end Englib
