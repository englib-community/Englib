/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Training.Defs

/-!
# Backpropagation in one type of numbers or another

If `f` keeps `0`, sums, differences, products and the sign of a number, then computing with `f`
of the numbers gives `f` of the results. So the checker may compute on binary fractions, whose
sums and products need no common divisor, and the theorems may read the same computation on
fractions or on real numbers.

## Main statements

* `Training.grad_map`, `Training.gradSum_map`.
-/

@[expose] public section

namespace Englib.Training

variable {α β : Type} {f : α → β}

/-- A binary operation kept by `f` is kept element by element. -/
theorem zipWith_map_keeps (g : α → α → α) (g' : β → β → β)
    (hg : ∀ a b, f (g a b) = g' (f a) (f b)) :
    ∀ a b : List α, (List.zipWith g a b).map f = List.zipWith g' (a.map f) (b.map f)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by simp [hg, zipWith_map_keeps g g' hg as bs]

variable [Zero α] [Add α] [Sub α] [Mul α] [LT α] [DecidableLT α]
  [Zero β] [Add β] [Sub β] [Mul β] [LT β] [DecidableLT β]

/-- A map of numbers that keeps what backpropagation uses. -/
structure Keeps (f : α → β) : Prop where
  /-- Zero. -/
  zero : f 0 = 0
  /-- Sums. -/
  add : ∀ a b, f (a + b) = f a + f b
  /-- Differences. -/
  sub : ∀ a b, f (a - b) = f a - f b
  /-- Products. -/
  mul : ∀ a b, f (a * b) = f a * f b
  /-- Which numbers are positive. -/
  pos : ∀ a, 0 < f a ↔ 0 < a

/-- `f` of every number of a layer. -/
def mapLayer (f : α → β) (L : Layer α) : Layer β := L.map fun r => (r.1.map f, f r.2)

/-- `f` of every number of a network. -/
def mapNet (f : α → β) (net : Net α) : Net β := net.map (mapLayer f)

omit [DecidableLT α] [DecidableLT β] in
theorem total_map (h : Keeps f) : ∀ l : List α, f (total l) = total (l.map f)
  | [] => h.zero
  | a :: l => by
    have ih := total_map h l
    simp only [total] at ih ⊢
    rw [List.foldr_cons, h.add, ih, List.map_cons, List.foldr_cons]

omit [DecidableLT α] [DecidableLT β] in
theorem dot_map (h : Keeps f) (a b : List α) : f (dot a b) = dot (a.map f) (b.map f) := by
  rw [dot, total_map h, zipWith_map_keeps (· * ·) (· * ·) h.mul]
  rfl

theorem relu_map (h : Keeps f) (z : α) : f (relu z) = relu (f z) := by
  unfold relu
  by_cases hz : 0 < z
  · rw [ite_eq_left hz, ite_eq_left ((h.pos z).mpr hz)]
  · rw [ite_eq_right hz, ite_eq_right fun k => hz ((h.pos z).mp k), h.zero]

omit [DecidableLT α] [DecidableLT β] in
theorem pre_map (h : Keeps f) (L : Layer α) (x : List α) :
    (pre L x).map f = pre (mapLayer f L) (x.map f) := by
  simp only [pre, mapLayer, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp [h.add, dot_map h]

theorem map_relu_map (h : Keeps f) (l : List α) : (l.map relu).map f = (l.map f).map relu := by
  simp only [List.map_map]
  exact List.map_congr_left fun z _ => by simp [relu_map h]

omit [DecidableLT α] [DecidableLT β] in
theorem back_map (h : Keeps f) (n : Nat) : ∀ (L : Layer α) (d : List α),
    (back n L d).map f = back n (mapLayer f L) (d.map f)
  | [], _ => by simp [back, mapLayer, h.zero]
  | _ :: _, [] => by simp [back, mapLayer, h.zero]
  | r :: L, d :: ds => by
    have ih := back_map h n L ds
    have e : (r.1.map (d * ·)).map f = (r.1.map f).map (f d * ·) := by
      simp [Function.comp_def, h.mul]
    simp only [back]
    rw [zipWith_map_keeps (· + ·) (· + ·) h.add, e, ih]
    rfl

omit [DecidableLT α] [DecidableLT β] in
theorem layerGrad_map (h : Keeps f) (x : List α) : ∀ (L : Layer α) (d : List α),
    mapLayer f (layerGrad x L d) = layerGrad (x.map f) (mapLayer f L) (d.map f)
  | [], _ => by simp [layerGrad, mapLayer]
  | _ :: _, [] => by simp [layerGrad, mapLayer]
  | r :: L, d :: ds => by
    have ih := layerGrad_map h x L ds
    simp only [layerGrad, mapLayer] at ih ⊢
    simp [ih, Function.comp_def, h.mul]

theorem select_map (h : Keeps f) : ∀ z g : List α,
    (List.zipWith (fun zi di => if 0 < zi then di else 0) z g).map f =
      List.zipWith (fun zi di => if 0 < zi then di else 0) (z.map f) (g.map f)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | z :: zs, g :: gs => by
    simp only [List.zipWith_cons_cons, List.map_cons, select_map h zs gs]
    congr 1
    by_cases hz : 0 < z
    · rw [ite_eq_left hz, ite_eq_left ((h.pos z).mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right fun k => hz ((h.pos z).mp k), h.zero]

/-- Backpropagation of the images is the image of backpropagation. -/
theorem grad_map (h : Keeps f) : ∀ (net : Net α) (x t : List α),
    mapNet f (grad net x t).1 = (grad (mapNet f net) (x.map f) (t.map f)).1 ∧
      (grad net x t).2.map f = (grad (mapNet f net) (x.map f) (t.map f)).2
  | [], x, t => by
    refine ⟨rfl, ?_⟩
    exact zipWith_map_keeps (· - ·) (· - ·) h.sub x t
  | [L], x, t => by
    have d : (List.zipWith (· - ·) (pre L x) t).map f =
        List.zipWith (· - ·) (pre (mapLayer f L) (x.map f)) (t.map f) := by
      rw [zipWith_map_keeps (· - ·) (· - ·) h.sub, pre_map h]
    have len : (x.map f).length = x.length := by simp
    constructor
    · simp only [grad, mapNet, List.map_cons, List.map_nil, layerGrad_map h, d]
    · simp only [grad, mapNet, List.map_cons, List.map_nil, back_map h, d, len]
  | L :: M :: rest, x, t => by
    obtain ⟨ih1, ih2⟩ := grad_map h (M :: rest) ((pre L x).map relu) t
    rw [map_relu_map h, pre_map h] at ih1 ih2
    have len : (x.map f).length = x.length := by simp
    simp only [mapNet, List.map_cons] at ih1 ih2 ⊢
    constructor
    · simp only [grad, List.map_cons, layerGrad_map h, select_map h, pre_map h, ih1, ih2]
    · simp only [grad, back_map h, select_map h, pre_map h, ih2, len]

omit [DecidableLT α] [DecidableLT β] in
theorem addNet_map (h : Keeps f) (a b : Net α) :
    mapNet f (addNet a b) = addNet (mapNet f a) (mapNet f b) := by
  have neuron : ∀ a b : Layer α, mapLayer f (List.zipWith
      (fun r s => (List.zipWith (· + ·) r.1 s.1, r.2 + s.2)) a b) =
      List.zipWith (fun r s => (List.zipWith (· + ·) r.1 s.1, r.2 + s.2))
        (mapLayer f a) (mapLayer f b) := by
    intro a
    induction a with
    | nil => simp [mapLayer]
    | cons r a ih =>
      intro b
      cases b with
      | nil => simp [mapLayer]
      | cons s b =>
        have := ih b
        simp only [mapLayer] at this ⊢
        simp [this, zipWith_map_keeps (· + ·) (· + ·) h.add, h.add]
  induction a generalizing b with
  | nil => simp [addNet, mapNet]
  | cons L a ih =>
    cases b with
    | nil => simp [addNet, mapNet]
    | cons M b =>
      have := ih b
      simp only [addNet, mapNet] at this ⊢
      simp [this, neuron]

omit [DecidableLT α] [DecidableLT β] in
theorem zeroNet_map (h : Keeps f) (a : Net α) : mapNet f (zeroNet a) = zeroNet (mapNet f a) := by
  simp [mapNet, mapLayer, zeroNet, Function.comp_def, h.zero]

/-- The summed derivatives of the images are the image of the summed derivatives. -/
theorem gradSum_map (h : Keeps f) (net : Net α) (batch : List (List α × List α)) :
    mapNet f (gradSum net batch) =
      gradSum (mapNet f net) (batch.map fun e => (e.1.map f, e.2.map f)) := by
  induction batch with
  | nil => exact zeroNet_map h net
  | cons e batch ih =>
    simp only [gradSum] at ih ⊢
    rw [List.foldr_cons, addNet_map h, ih, (grad_map h net e.1 e.2).1, List.map_cons,
      List.foldr_cons]

end Englib.Training
