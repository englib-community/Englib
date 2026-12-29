/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Mold.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# A moulded part: what the check proves

If `checkMould` says yes, the mesh is a closed oriented surface (every directed edge once, with its
reverse once), it encloses a positive volume, and every triangle is on the right side of the plane
of parting, faces the right way for its half of the mould, and is drafted: the sine of the angle
between its plane and the pull direction is at least the stated one.

## Main statements

* `Mesh.Closed`, `closed_sound`: the combinatorial claim and its proof.
* `Mould.Right`, `checkMould_sound`: every triangle is in order, with the draft as a real number.

## What this does not say

The mesh may still cross itself, and a vertex may be shared by two rings of triangles: neither is
checked here (`Englib.Manufacturing.Mold.Surface` checks both, when asked, with proofs; a
triangle is not compared with the ones that share a corner with it). The conclusion that the two
halves of the mould open without touching the part holds for a surface that does not cross itself.

## Summary

- Contents: the soundness of the check of a triangle mesh for a two-part mould
- Results: **a closed oriented mesh whose every triangle faces the way of its half of the mould and
  is drafted by at least the stated angle**

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Mold

/-- The directed edges of the triangles, as pairs of vertices. -/
def Mesh.dedges (m : Mesh) : List (Nat × Nat) :=
  m.tris.toList.flatMap fun (a, b, c) => [(a, b), (b, c), (c, a)]

/-- **A closed oriented surface**: every directed edge of a triangle is used once, and the edge in
the other sense is the edge of another triangle. -/
def Mesh.Closed (m : Mesh) : Prop :=
  m.dedges.Nodup ∧ ∀ e ∈ m.dedges, (e.2, e.1) ∈ m.dedges

/-- The numbers of the edges are the numbers of the pairs. -/
lemma Mesh.edges_eq (m : Mesh) :
    m.edges = m.dedges.map fun e => edgeKey m.verts.size e.1 e.2 := by
  simp [Mesh.edges, Mesh.dedges, List.map_flatMap]

/-- The numbers of the reversed edges. -/
lemma Mesh.backEdges_eq (m : Mesh) :
    m.backEdges = m.dedges.map fun e => edgeKey m.verts.size e.2 e.1 := by
  simp [Mesh.backEdges, Mesh.dedges, List.map_flatMap]

/-- The number of an edge says its two ends, when they are vertices. -/
lemma edgeKey_inj {n a b a' b' : Nat} (hb : b < n) (hb' : b' < n)
    (h : edgeKey n a b = edgeKey n a' b') : a = a' ∧ b = b' := by
  unfold edgeKey at h
  have hn : 0 < n := by omega
  have m1 : (a * n + b) % n = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have m2 : (a' * n + b') % n = b' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
  have hbb : b = b' := by rw [← m1, ← m2, h]
  refine ⟨?_, hbb⟩
  subst hbb
  have : a * n = a' * n := by omega
  exact Nat.eq_of_mul_eq_mul_right hn this

/-- A strictly increasing list has no repetition. -/
lemma strictAsc_pairwise : ∀ l : List Nat, strictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictAsc_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- **The closed-surface check is right.** -/
theorem closed_sound {m : Mesh} (hv : m.valid = true) (h : m.closed = true) : m.Closed := by
  unfold Mesh.closed at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs, he⟩ := h
  have hp1 : (m.edges.mergeSort (· ≤ ·)).Perm m.edges := List.mergeSort_perm _ _
  have hp2 : (m.backEdges.mergeSort (· ≤ ·)).Perm m.backEdges := List.mergeSort_perm _ _
  have hnd : (m.edges.mergeSort (· ≤ ·)).Nodup := (strictAsc_pairwise _ hs).imp (fun h => h.ne)
  have hnd' : m.edges.Nodup := hp1.nodup_iff.1 hnd
  -- the vertices that the edges name are in the list
  have hlt : ∀ e ∈ m.dedges, e.1 < m.verts.size ∧ e.2 < m.verts.size := by
    intro e he'
    simp only [Mesh.dedges, List.mem_flatMap, Array.mem_toList_iff, List.mem_cons,
      List.not_mem_nil, or_false] at he'
    obtain ⟨⟨a, b, c⟩, ht, hmem⟩ := he'
    simp only [Mesh.valid, Array.all_eq_true_iff_forall_mem, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at hv
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, -⟩, -⟩, -⟩ := hv _ ht
    rcases hmem with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  rw [Mesh.edges_eq] at hnd'
  refine ⟨hnd'.of_map _, fun e he' => ?_⟩
  have hk : edgeKey m.verts.size e.1 e.2 ∈ m.backEdges := by
    have h1 : edgeKey m.verts.size e.1 e.2 ∈ m.edges := by
      rw [Mesh.edges_eq]; exact List.mem_map.2 ⟨e, he', rfl⟩
    have h2 := (hp1.mem_iff.2 h1)
    rw [he] at h2
    exact hp2.mem_iff.1 h2
  rw [Mesh.backEdges_eq] at hk
  obtain ⟨e', he'', hkk⟩ := List.mem_map.1 hk
  have := edgeKey_inj (hlt e he').2 (hlt e' he'').1 hkk.symm
  obtain ⟨h1, h2⟩ := this
  have : e' = (e.2, e.1) := Prod.ext h2.symm h1.symm
  rw [← this]
  exact he''

/-- **A triangle is in order**: its normal (twice its area, as a vector) `n` is not zero; its sine
with the pull direction `d` is at least `sn / sd` (in squares: `sn² |n|² |d|² ≤ sd² (n·d)²`); and
either every corner is in the upper half and `n·d ≥ 0` (it faces up) or every corner is in the
lower half and `n·d ≤ 0`. -/
def Mould.Right (M : Mould) (m : Mesh) (t : Nat × Nat × Nat) : Prop :=
  m.normal t ≠ ⟨0, 0, 0⟩ ∧
  ((M.sn : Int) ^ 2) * (m.normal t).dot (m.normal t) * M.pull.dot M.pull ≤
    ((M.sd : Int) ^ 2) * ((m.normal t).dot M.pull) ^ 2 ∧
  ((M.h0 ≤ M.h (m.v t.1) ∧ M.h0 ≤ M.h (m.v t.2.1) ∧ M.h0 ≤ M.h (m.v t.2.2) ∧
      0 ≤ (m.normal t).dot M.pull) ∨
    (M.h (m.v t.1) ≤ M.h0 ∧ M.h (m.v t.2.1) ≤ M.h0 ∧ M.h (m.v t.2.2) ≤ M.h0 ∧
      (m.normal t).dot M.pull ≤ 0))

/-- The check of a triangle is right. -/
lemma triOk_sound {M : Mould} {m : Mesh} {t : Nat × Nat × Nat} (h : M.triOk m t = true) :
    M.Right m t := by
  simp only [Mould.triOk, Mould.drafted, Mesh.upper, Mesh.lower, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hd⟩, hu | hl⟩ := h
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hu
    exact ⟨hn, hd, Or.inl ⟨h1, h2, h3, h4⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
    exact ⟨hn, hd, Or.inr ⟨h1, h2, h3, h4⟩⟩

/-- **The mould check is right.** If `checkMould` says yes, the mesh is a closed oriented surface of
positive volume (six times the volume is `m.six`), the pull direction is not zero, and every
triangle is in order. -/
theorem checkMould_sound {M : Mould} {m : Mesh} (h : checkMould M m = true) :
    m.Closed ∧ 0 < m.six ∧ 0 < M.pull.dot M.pull ∧ 0 < M.sd ∧ ∀ t ∈ m.tris, M.Right m t := by
  simp only [checkMould, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨hv, hc⟩, hvol⟩, hd⟩, hsd⟩, ht⟩ := h
  exact ⟨closed_sound hv hc, hvol, hd, hsd, fun t htm => triOk_sound (ht t htm)⟩

/-- **The draft is the angle** (as a real number): for a triangle in order, the square of the sine
of the angle between its plane and the pull direction, `(n·d)² / (|n|² |d|²)`, is at least
`(sn / sd)²`. A vertical wall has sine 0; a face perpendicular to the pull direction has 1. -/
theorem Mould.Right.sin_sq {M : Mould} {m : Mesh} {t : Nat × Nat × Nat} (h : M.Right m t)
    (hd : 0 < M.pull.dot M.pull) (hsd : 0 < M.sd) :
    ((M.sn : ℝ) / M.sd) ^ 2 ≤
      (((m.normal t).dot M.pull : Int) : ℝ) ^ 2 /
        ((((m.normal t).dot (m.normal t) : Int) : ℝ) * ((M.pull.dot M.pull : Int) : ℝ)) := by
  obtain ⟨hn, hle, -⟩ := h
  have hnn : 0 < (m.normal t).dot (m.normal t) := by
    unfold V3.dot
    have : (m.normal t).x ≠ 0 ∨ (m.normal t).y ≠ 0 ∨ (m.normal t).z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hn (by cases hh : m.normal t; simp_all)
    rcases this with h | h | h <;>
      nlinarith [mul_self_pos.2 h, mul_self_nonneg (m.normal t).x, mul_self_nonneg (m.normal t).y,
        mul_self_nonneg (m.normal t).z]
  have hnn' : (0 : ℝ) < (((m.normal t).dot (m.normal t) : Int) : ℝ) := by exact_mod_cast hnn
  have hdd : (0 : ℝ) < ((M.pull.dot M.pull : Int) : ℝ) := by exact_mod_cast hd
  have hsd' : (0 : ℝ) < M.sd := by exact_mod_cast hsd
  have hle' : ((M.sn : ℝ) ^ 2) * (((m.normal t).dot (m.normal t) : Int) : ℝ) *
      ((M.pull.dot M.pull : Int) : ℝ) ≤ ((M.sd : ℝ) ^ 2) *
      (((m.normal t).dot M.pull : Int) : ℝ) ^ 2 := by exact_mod_cast hle
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hle']

end Englib.Manufacturing.Mold
