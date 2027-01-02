/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Training.Map
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Basic.Real.Basic

/-!
# One training step of a ReLU network: backpropagation is the derivative

A training step computes the derivatives of a loss by the weights of the network, by
backpropagation, and moves the weights against them.

## Summary

- Contents: feed-forward ReLU networks, squared loss, backpropagation
- Results: **backpropagation gives the derivative of the loss in every direction**, where no hidden
  neuron computes exactly 0

## Method

The network is followed along a line `θ + ε Δ` of its parameters. By induction on the layers, for
inputs that move too, the derivative of the loss at `ε = 0` is the scalar product of the computed
derivatives with the movement of the parameters, plus that of the derivative by the inputs with
the movement of the inputs. A neuron that does not compute 0 stays on one side of the kink of
`max 0` for `ε` near 0.

## Main definitions

* `Training.grad`: backpropagation.
* `Training.loss`: `½ Σ (output − target)²`.
* `Training.move`: the network with parameters `θ + ε Δ`.
* `Training.pairing`: the sum of the products of two networks' numbers.

## Main statements

* `Training.hasDerivAt_loss`, `Training.hasDerivAt_batch`.
* `Training.cast_grad`: computing on fractions gives the same derivatives.
* `Training.nearNet_spec`: what the comparison of two networks means.

## Field

ANZSRC 2020 `461103`
-/

@[expose] public section

namespace Englib.Training

/-- The loss of one example. -/
noncomputable def loss (net : Net ℝ) (x t : List ℝ) : ℝ :=
  total ((List.zipWith (· - ·) (forward net x) t).map fun d => d ^ 2) / 2

/-- The network with each number moved by `ε` times that of `D`. -/
def move (ε : ℝ) (net D : Net ℝ) : Net ℝ := zipNet (fun w d => w + ε * d) net D

/-- The sum of the products of the numbers of two layers. -/
def layerPairing (a b : Layer ℝ) : ℝ :=
  total (List.zipWith (fun r s => dot r.1 s.1 + r.2 * s.2) a b)

/-- The sum of the products of the numbers of two networks. -/
def pairing (a b : Net ℝ) : ℝ := total (List.zipWith layerPairing a b)

/-- Two layers with the same numbers of neurons and weights. -/
def SameLayer (a b : Layer ℝ) : Prop :=
  List.Forall₂ (fun r s => r.1.length = s.1.length) a b

/-- Curves with their derivatives at 0. -/
def Moves (c : List (ℝ → ℝ)) (d : List ℝ) : Prop :=
  List.Forall₂ (fun f f' => HasDerivAt f f' 0) c d

/-- No hidden neuron computes exactly 0. -/
def Smooth : Net ℝ → List ℝ → Prop
  | L :: M :: rest, x => (∀ z ∈ pre L x, z ≠ 0) ∧ Smooth (M :: rest) ((pre L x).map relu)
  | _, _ => True

@[simp] lemma total_nil : total ([] : List ℝ) = 0 := rfl

@[simp] lemma total_cons (a : ℝ) (l : List ℝ) : total (a :: l) = a + total l := rfl

@[simp] lemma dot_nil_left (b : List ℝ) : dot [] b = 0 := rfl

@[simp] lemma dot_nil_right (a : List ℝ) : dot a [] = 0 := by cases a <;> rfl

@[simp] lemma dot_cons (a b : ℝ) (as bs : List ℝ) :
    dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

lemma dot_comm : ∀ a b : List ℝ, dot a b = dot b a
  | [], b => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by simp [dot_comm as bs, mul_comm]

lemma dot_map_mul (c : ℝ) : ∀ a b : List ℝ, dot (a.map (c * ·)) b = c * dot a b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by simp [dot_map_mul c as bs, mul_add, mul_assoc]

lemma dot_add : ∀ a b x : List ℝ, a.length = x.length → b.length = x.length →
    dot (List.zipWith (· + ·) a b) x = dot a x + dot b x
  | [], [], [], _, _ => by simp
  | [], _ :: _, [], _, h => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, [], _ :: _, _, h => by simp at h
  | a :: as, b :: bs, x :: xs, ha, hb => by
    simp only [List.zipWith_cons_cons, dot_cons,
      dot_add as bs xs (by simpa using ha) (by simpa using hb)]
    ring

lemma dot_replicate_zero : ∀ (n : ℕ) (x : List ℝ), dot (List.replicate n 0) x = 0
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, _ :: xs => by simp [List.replicate_succ, dot_replicate_zero n xs]

lemma length_back (n : ℕ) : ∀ (L : Layer ℝ) (d : List ℝ), (∀ r ∈ L, r.1.length = n) →
    (back n L d).length = n
  | [], _, _ => by simp [back]
  | _ :: _, [], _ => by simp [back]
  | r :: L, d :: ds, h => by
    simp [back, h r (by simp), length_back n L ds fun s hs => h s (by simp [hs])]

/-- The derivative of a scalar product of moving weights with moving inputs. -/
lemma hasDerivAt_dot : ∀ (w dw : List ℝ) (c : List (ℝ → ℝ)) (cd : List ℝ), w.length = dw.length →
    w.length = c.length → Moves c cd →
    HasDerivAt (fun ε => dot (List.zipWith (fun a d => a + ε * d) w dw) (c.map (· ε)))
      (dot dw (c.map (· 0)) + dot w cd) 0
  | [], [], [], _, _, _, h => by
    cases h
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | a :: w, d :: dw, f :: c, _, h1, h2, h => by
    obtain ⟨f', cd, hf, hc, rfl⟩ := List.forall₂_cons_left_iff.mp h
    have ih := hasDerivAt_dot w dw c cd (by simpa using h1) (by simpa using h2) hc
    have line : HasDerivAt (fun ε : ℝ => a + ε * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add a
    have head := line.fun_mul hf
    simp only [List.zipWith_cons_cons, List.map_cons, dot_cons]
    refine (head.fun_add ih).congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring

/-- The movement of what a layer computes before `max 0`. -/
def preCurves (L D : Layer ℝ) (c : List (ℝ → ℝ)) : List (ℝ → ℝ) :=
  List.zipWith (fun r s ε => dot (List.zipWith (fun a d => a + ε * d) r.1 s.1) (c.map (· ε)) +
    (r.2 + ε * s.2)) L D

/-- The derivatives of `preCurves` at 0. -/
def preDeriv (L D : Layer ℝ) (x cd : List ℝ) : List ℝ :=
  List.zipWith (fun r s => dot s.1 x + dot r.1 cd + s.2) L D

lemma moves_preCurves (c : List (ℝ → ℝ)) (cd : List ℝ) (h : Moves c cd) :
    ∀ L D : Layer ℝ, SameLayer L D → (∀ r ∈ L, r.1.length = c.length) →
      Moves (preCurves L D c) (preDeriv L D (c.map (· 0)) cd)
  | [], _, e, _ => by
    cases e
    exact List.Forall₂.nil
  | r :: L, _, e, hl => by
    obtain ⟨s, D, hrs, e', rfl⟩ := List.forall₂_cons_left_iff.mp e
    refine List.Forall₂.cons ?_ (moves_preCurves c cd h L D e' fun t ht => hl t (by simp [ht]))
    have a := hasDerivAt_dot r.1 s.1 c cd hrs (hl r (by simp)) h
    have line : HasDerivAt (fun ε : ℝ => r.2 + ε * s.2) s.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s.2).const_add r.2
    exact a.fun_add line

lemma preCurves_eval (c : List (ℝ → ℝ)) (ε : ℝ) : ∀ L D : Layer ℝ,
    (preCurves L D c).map (· ε) =
      pre (List.zipWith (fun r s => (List.zipWith (fun a d => a + ε * d) r.1 s.1, r.2 + ε * s.2))
        L D) (c.map (· ε))
  | [], _ => by simp [preCurves, pre]
  | _ :: _, [] => by simp [preCurves, pre]
  | r :: L, s :: D => by
    have ih := preCurves_eval c ε L D
    simp only [preCurves, pre] at ih
    simp [preCurves, pre, ih]

lemma preCurves_zero (c : List (ℝ → ℝ)) : ∀ L D : Layer ℝ, SameLayer L D →
    (preCurves L D c).map (· 0) = pre L (c.map (· 0))
  | [], _, e => by
    cases e
    simp [preCurves, pre]
  | r :: L, _, e => by
    obtain ⟨s, D, hrs, e', rfl⟩ := List.forall₂_cons_left_iff.mp e
    have ih := preCurves_zero c L D e'
    simp only [preCurves, pre] at ih ⊢
    have keep : ∀ u v : List ℝ, u.length = v.length → List.zipWith (fun a _ => a) u v = u := by
      intro u
      induction u with
      | nil => simp
      | cons a u ihu =>
        intro v hv
        cases v with
        | nil => simp at hv
        | cons b v => simp [ihu v (by simpa using hv)]
    simp only [List.zipWith_cons_cons, List.map_cons, ih, zero_mul, add_zero, keep _ _ hrs]

/-- **The chain rule through one layer**: the derivatives `d` by what the neurons compute give
those by the weights and by the inputs. -/
lemma layer_chain (x cd : List ℝ) (hx : cd.length = x.length) : ∀ (L D : Layer ℝ) (d : List ℝ),
    SameLayer L D → (∀ r ∈ L, r.1.length = x.length) →
      dot d (preDeriv L D x cd) =
        layerPairing (layerGrad x L d) D + dot (back x.length L d) cd
  | [], _, d, e, _ => by
    cases e
    simp [preDeriv, layerPairing, layerGrad, back, dot_replicate_zero]
  | r :: L, _, [], e, _ => by
    obtain ⟨s, D, -, -, rfl⟩ := List.forall₂_cons_left_iff.mp e
    simp [layerPairing, layerGrad, back, dot_replicate_zero]
  | r :: L, _, d :: ds, e, hl => by
    obtain ⟨s, D, hrs, e', rfl⟩ := List.forall₂_cons_left_iff.mp e
    have rest : ∀ t ∈ L, t.1.length = x.length := fun t ht => hl t (by simp [ht])
    have ih := layer_chain x cd hx L D ds e' rest
    have split : dot (back x.length (r :: L) (d :: ds)) cd =
        d * dot r.1 cd + dot (back x.length L ds) cd := by
      rw [back, dot_add _ _ _ (by simp [hl r (by simp), hx])
        (by rw [length_back _ _ _ rest, hx]), dot_map_mul]
    rw [split]
    simp only [preDeriv, layerPairing, layerGrad, List.zipWith_cons_cons, dot_cons, total_cons]
      at ih ⊢
    rw [ih, dot_map_mul, dot_comm s.1 x]
    ring

/-- The derivative of half the sum of squared differences. -/
lemma hasDerivAt_sq : ∀ (c : List (ℝ → ℝ)) (cd t : List ℝ), Moves c cd →
    HasDerivAt (fun ε => total ((List.zipWith (· - ·) (c.map (· ε)) t).map fun d => d ^ 2) / 2)
      (dot (List.zipWith (· - ·) (c.map (· 0)) t) cd) 0
  | [], _, _, h => by
    cases h
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | _ :: _, _, [], h => by
    obtain ⟨_, _, _, _, rfl⟩ := List.forall₂_cons_left_iff.mp h
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | f :: c, _, t :: ts, h => by
    obtain ⟨f', cd, hf, hc, rfl⟩ := List.forall₂_cons_left_iff.mp h
    have ih := hasDerivAt_sq c cd ts hc
    have head := ((hf.sub_const t).pow 2).div_const 2
    simp only [List.map_cons, List.zipWith_cons_cons, total_cons, dot_cons, add_div]
    refine (head.fun_add ih).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- `max 0` of a curve that is not at 0 moves with it, or not at all. -/
lemma hasDerivAt_relu {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun ε => relu (f ε)) (if 0 < f 0 then f' else 0) 0 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_right (not_lt.mpr h.le)]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt_const h] with ε hε
    rw [relu, ite_eq_right (not_lt.mpr hε.le)]
  · rw [ite_eq_left h]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_const_lt h] with ε hε
    rw [relu, ite_eq_left hε]

lemma moves_relu : ∀ (c : List (ℝ → ℝ)) (cd : List ℝ), Moves c cd → (∀ f ∈ c, f 0 ≠ 0) →
    Moves (c.map fun f ε => relu (f ε))
      (List.zipWith (fun z d => if 0 < z then d else 0) (c.map (· 0)) cd)
  | [], _, h, _ => by
    cases h
    exact List.Forall₂.nil
  | f :: c, _, h, h0 => by
    obtain ⟨f', cd, hf, hc, rfl⟩ := List.forall₂_cons_left_iff.mp h
    exact List.Forall₂.cons (hasDerivAt_relu hf (h0 f (by simp)))
      (moves_relu c cd hc fun g hg => h0 g (by simp [hg]))

/-- Only the neurons that move with their weights receive a derivative. -/
lemma dot_select : ∀ z g v : List ℝ,
    dot g (List.zipWith (fun z d => if 0 < z then d else 0) z v) =
      dot (List.zipWith (fun z d => if 0 < z then d else 0) z g) v
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | z :: zs, g :: gs, v :: vs => by
    simp only [List.zipWith_cons_cons, dot_cons, dot_select zs gs vs]
    split <;> simp

lemma length_pre (L : Layer ℝ) (x : List ℝ) : (pre L x).length = L.length := by simp [pre]

/-- **Backpropagation is the derivative**, along any movement of the parameters and of the
inputs. -/
theorem hasDerivAt_moving : ∀ (net D : Net ℝ) (c : List (ℝ → ℝ)) (cd t : List ℝ), net ≠ [] →
    List.Forall₂ SameLayer net D → shaped c.length net = true → Moves c cd →
    Smooth net (c.map (· 0)) →
    HasDerivAt (fun ε => loss (move ε net D) (c.map (· ε)) t)
      (pairing (grad net (c.map (· 0)) t).1 D + dot (grad net (c.map (· 0)) t).2 cd) 0
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | [L], _, c, cd, t, _, e, hs, hc, _ => by
    obtain ⟨D, D', eL, e', rfl⟩ := List.forall₂_cons_left_iff.mp e
    cases e'
    have hl : ∀ r ∈ L, r.1.length = c.length := by
      intro r hr
      simp only [shaped, Bool.and_true, List.all_eq_true, beq_iff_eq] at hs
      exact hs r hr
    have hx : cd.length = (c.map (· 0)).length := by
      rw [List.length_map]
      exact hc.length_eq.symm
    have main := hasDerivAt_sq _ _ t (moves_preCurves c cd hc L D eL hl)
    rw [preCurves_zero c L D eL, layer_chain _ cd hx L D _ eL (by simpa using hl)] at main
    have f : (fun ε => loss (move ε [L] [D]) (c.map (· ε)) t) = fun ε =>
        total ((List.zipWith (· - ·) ((preCurves L D c).map (· ε)) t).map fun d => d ^ 2) / 2 := by
      funext ε
      rw [loss, preCurves_eval]
      rfl
    rw [f]
    refine main.congr_deriv ?_
    simp [grad, pairing]
  | L :: M :: rest, _, c, cd, t, _, e, hs, hc, hsm => by
    obtain ⟨D, D', eL, e', rfl⟩ := List.forall₂_cons_left_iff.mp e
    obtain ⟨E, F, eM, e'', rfl⟩ := List.forall₂_cons_left_iff.mp e'
    rw [shaped, Bool.and_eq_true] at hs
    have hl : ∀ r ∈ L, r.1.length = c.length := by
      simpa only [List.all_eq_true, beq_iff_eq] using hs.1
    have hx : cd.length = (c.map (· 0)).length := by
      rw [List.length_map]
      exact hc.length_eq.symm
    have zero := preCurves_zero c L D eL
    have away : ∀ f ∈ preCurves L D c, f 0 ≠ 0 := by
      intro f hf
      refine hsm.1 (f 0) ?_
      rw [← zero]
      exact List.mem_map_of_mem hf
    have moved := moves_relu _ _ (moves_preCurves c cd hc L D eL hl) away
    rw [zero] at moved
    set c' := (preCurves L D c).map fun f ε => relu (f ε) with hc'
    have at0 : c'.map (· 0) = (pre L (c.map (· 0))).map relu := by
      rw [← zero, hc']
      simp [Function.comp_def]
    have len : c'.length = L.length := by
      rw [← List.length_map (fun f => f 0), at0, List.length_map, length_pre]
    have ih := hasDerivAt_moving (M :: rest) (E :: F) c' _ t (by simp)
      (List.Forall₂.cons eM e'') (by rw [len]; exact hs.2) moved (by rw [at0]; exact hsm.2)
    have f : (fun ε => loss (move ε (L :: M :: rest) (D :: E :: F)) (c.map (· ε)) t) =
        fun ε => loss (move ε (M :: rest) (E :: F)) (c'.map (· ε)) t := by
      funext ε
      have step : c'.map (· ε) = (pre (List.zipWith (fun r s =>
          (List.zipWith (fun a d => a + ε * d) r.1 s.1, r.2 + ε * s.2)) L D)
          (c.map (· ε))).map relu := by
        rw [← preCurves_eval, hc']
        simp [Function.comp_def]
      rw [step]
      rfl
    rw [f]
    refine ih.congr_deriv ?_
    rw [at0, dot_select, layer_chain _ cd hx L D _ eL (by simpa using hl)]
    simp only [grad, pairing, List.zipWith_cons_cons, total_cons]
    ring

/-- **Backpropagation gives the derivative of the loss of an example in every direction** `D`,
where no hidden neuron computes exactly 0. -/
theorem hasDerivAt_loss (net D : Net ℝ) (x t : List ℝ) (hn : net ≠ [])
    (hD : List.Forall₂ SameLayer net D) (hs : shaped x.length net = true) (hx : Smooth net x) :
    HasDerivAt (fun ε => loss (move ε net D) x t) (pairing (grad net x t).1 D) 0 := by
  have at0 : (x.map fun a (_ : ℝ) => a).map (· 0) = x := by simp [Function.comp_def]
  have atε : ∀ ε : ℝ, (x.map fun a (_ : ℝ) => a).map (· ε) = x := by simp [Function.comp_def]
  have still : Moves (x.map fun a (_ : ℝ) => a) (List.replicate x.length 0) := by
    clear hs hx at0 atε
    induction x with
    | nil => exact List.Forall₂.nil
    | cons a x ih => exact List.Forall₂.cons (hasDerivAt_const _ _) ih
  have h := hasDerivAt_moving net D _ _ t hn hD (by rwa [List.length_map]) still (by rwa [at0])
  rw [at0, dot_comm _ (List.replicate _ _), dot_replicate_zero, add_zero] at h
  simpa only [atε] using h

/-- **The same for a batch**: the summed derivatives are the derivative of the summed loss. -/
theorem hasDerivAt_batch (net D : Net ℝ) (batch : List (List ℝ × List ℝ)) (hn : net ≠ [])
    (hD : List.Forall₂ SameLayer net D)
    (h : ∀ e ∈ batch, shaped e.1.length net = true ∧ Smooth net e.1) :
    HasDerivAt (fun ε => total (batch.map fun e => loss (move ε net D) e.1 e.2))
      (total (batch.map fun e => pairing (grad net e.1 e.2).1 D)) 0 := by
  induction batch with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons e batch ih =>
    simp only [List.map_cons, total_cons]
    have a := h e (by simp)
    exact (hasDerivAt_loss net D e.1 e.2 hn hD a.1 a.2).fun_add
      (ih fun f hf => h f (by simp [hf]))

/-! ### Fractions and real numbers -/

/-- A list of fractions as real numbers. -/
noncomputable def castList (l : List ℚ) : List ℝ := l.map (Rat.cast : ℚ → ℝ)

/-- A layer of fractions as real numbers. -/
noncomputable def castLayer (L : Layer ℚ) : Layer ℝ := mapLayer (Rat.cast : ℚ → ℝ) L

/-- A network of fractions as real numbers. -/
noncomputable def castNet (net : Net ℚ) : Net ℝ := mapNet (Rat.cast : ℚ → ℝ) net

lemma keeps_cast : Keeps (Rat.cast : ℚ → ℝ) :=
  ⟨Rat.cast_zero, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, fun _ => Rat.cast_pos⟩

/-- Backpropagation on fractions is backpropagation on the same numbers as real numbers. -/
lemma cast_grad (net : Net ℚ) (x t : List ℚ) :
    castNet (grad net x t).1 = (grad (castNet net) (castList x) (castList t)).1 :=
  (grad_map keeps_cast net x t).1

/-- What `nearNet` compares. -/
def Near (tol : ℚ) (a b : Net ℚ) : Prop :=
  List.Forall₂ (List.Forall₂ fun r s =>
    List.Forall₂ (fun u v => |u - v| ≤ tol) r.1 s.1 ∧ |r.2 - s.2| ≤ tol) a b

lemma near_spec {tol a b : ℚ} (h : near tol a b = true) : |a - b| ≤ tol := by
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at h
  exact abs_sub_le_iff.mpr h

lemma all2_spec {β : Type} {p : β → β → Bool} {R : β → β → Prop}
    (h : ∀ a b, p a b = true → R a b) :
    ∀ {a b : List β}, all2 p a b = true → List.Forall₂ R a b
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, e => by simp [all2] at e
  | _ :: _, [], e => by simp [all2] at e
  | x :: a, y :: b, e => by
    rw [all2, Bool.and_eq_true] at e
    exact List.Forall₂.cons (h x y e.1) (all2_spec h e.2)

/-- Every number of `a` is within `tol` of its number of `b`. -/
theorem nearNet_spec {tol : ℚ} {a b : Net ℚ} (h : nearNet tol a b = true) : Near tol a b := by
  refine all2_spec (fun L M e => ?_) h
  refine all2_spec (fun r s f => ?_) e
  rw [Bool.and_eq_true] at f
  exact ⟨all2_spec (fun _ _ => near_spec) f.1, near_spec f.2⟩

end Englib.Training
