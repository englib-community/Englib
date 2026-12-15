/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Feed-forward ReLU networks: bounds on the outputs over a box of inputs

A trained network used as a surrogate model (of a CFD code, a material law, a controller) is a
function like any other: it can be checked. Here a network is a list of affine layers
`x ↦ W x + b`, with the rectified linear unit `max 0` between them (not after the last one).
With exact weights (floating-point weights are fractions with a power of two below), *interval
bound propagation* gives, for a box of inputs, a box that contains every output: each row of `W`
takes its least value at the lower end of the inputs with positive weights and at the upper end
of the others, and `max 0` keeps the order.

The bounds are sound but loose; splitting the input box into cells (`cells`) tightens them at the
price of one propagation per cell.

## Main definitions

* `NeuralNet.Layer`, `NeuralNet.eval`: the network and its exact output.
* `NeuralNet.InBox l u x`: `x` has the length of `l` and `u`, and `l ≤ x ≤ u` componentwise.
* `NeuralNet.bounds`: interval bound propagation.
* `NeuralNet.cells`: the input box split into a uniform grid of cells.

## Main statements

* `NeuralNet.eval_mem_bounds`: **every input in the box gives an output in the propagated box**.
* `NeuralNet.exists_cell`: **every input in the box lies in one of the cells**.

## Implementation notes

The statements are about the network in exact arithmetic. A network evaluated in floating point
rounds at every operation; its outputs may differ from the exact ones by a few units of the last
place per layer, which a claimed bound must leave room for. That the network is a good model of
anything is a validation question, not settled here.

## Tags

neural network, ReLU, interval bound propagation, surrogate model, robustness, machine learning

## Summary

- Contents: feed-forward ReLU networks, interval bound propagation, input splitting
- Results: **every input in a box gives an output within the computed bounds**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- An affine layer `x ↦ W x + b`: `W` as a list of rows, `b` its biases (one per row). -/
structure Layer where
  /-- The weights, one row per output. -/
  W : List (List ℚ)
  /-- The biases, one per output. -/
  b : List ℚ
  deriving Repr, Inhabited

/-- The dot product of a row and an input (the shorter length is used). -/
def dot (w x : List ℚ) : ℚ := (List.zipWith (· * ·) w x).sum

/-- The affine map of a layer. -/
def affine (L : Layer) (x : List ℚ) : List ℚ := List.zipWith (fun row bi => dot row x + bi) L.W L.b

/-- The rectified linear unit, componentwise. -/
def relu (x : List ℚ) : List ℚ := x.map (max 0)

/-- The output of the network: affine layers with `relu` between them, none after the last. -/
def eval : List Layer → List ℚ → List ℚ
  | [], x => x
  | [L], x => affine L x
  | L :: Ls, x => eval Ls (relu (affine L x))

/-- `x` lies in the box `[l, u]`: same lengths and `l ≤ x ≤ u` componentwise. -/
def InBox : List ℚ → List ℚ → List ℚ → Prop
  | [], [], [] => True
  | l :: ls, u :: us, x :: xs => l ≤ x ∧ x ≤ u ∧ InBox ls us xs
  | _, _, _ => False

/-- `InBox` is decidable. -/
def decInBox : ∀ (l u x : List ℚ), Decidable (InBox l u x)
  | [], [], [] => isTrue trivial
  | l :: ls, u :: us, x :: xs =>
    haveI := decInBox ls us xs
    inferInstanceAs (Decidable (l ≤ x ∧ x ≤ u ∧ InBox ls us xs))
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => isFalse id

instance (l u x : List ℚ) : Decidable (InBox l u x) := decInBox l u x

/-- The least value of `w · x` over the box: `w l` where `w ≥ 0`, `w u` elsewhere. -/
def dotLo : List ℚ → List ℚ → List ℚ → ℚ
  | w :: ws, l :: ls, u :: us => (if 0 ≤ w then w * l else w * u) + dotLo ws ls us
  | _, _, _ => 0

/-- The greatest value of `w · x` over the box. -/
def dotHi : List ℚ → List ℚ → List ℚ → ℚ
  | w :: ws, l :: ls, u :: us => (if 0 ≤ w then w * u else w * l) + dotHi ws ls us
  | _, _, _ => 0

lemma dot_mem : ∀ (w l u x : List ℚ), InBox l u x → dotLo w l u ≤ dot w x ∧ dot w x ≤ dotHi w l u
  | [], _, _, _, _ => by simp [dotLo, dotHi, dot]
  | _ :: _, [], [], [], _ => by simp [dotLo, dotHi, dot]
  | w :: ws, l :: ls, u :: us, x :: xs, ⟨hl, hu, h⟩ => by
    obtain ⟨ih1, ih2⟩ := dot_mem ws ls us xs h
    have hdot : dot (w :: ws) (x :: xs) = w * x + dot ws xs := by simp [dot]
    simp only [dotLo, dotHi, hdot]
    split_ifs with hw
    · constructor <;> nlinarith
    · constructor <;> nlinarith

/-- Lower bounds of a layer's outputs over the box `[l, u]`. -/
def affLo (L : Layer) (l u : List ℚ) : List ℚ :=
  List.zipWith (fun row bi => dotLo row l u + bi) L.W L.b

/-- Upper bounds of a layer's outputs over the box `[l, u]`. -/
def affHi (L : Layer) (l u : List ℚ) : List ℚ :=
  List.zipWith (fun row bi => dotHi row l u + bi) L.W L.b

lemma zip_mem {l u x : List ℚ} (h : InBox l u x) : ∀ (W : List (List ℚ)) (b : List ℚ),
    InBox (List.zipWith (fun row bi => dotLo row l u + bi) W b)
      (List.zipWith (fun row bi => dotHi row l u + bi) W b)
      (List.zipWith (fun row bi => dot row x + bi) W b)
  | [], _ => by simp [InBox]
  | _ :: _, [] => by simp [InBox]
  | row :: W, bi :: b => by
    obtain ⟨h1, h2⟩ := dot_mem row l u x h
    exact ⟨by simp only; linarith, by simp only; linarith, zip_mem h W b⟩

/-- **A layer maps the box into the propagated box.** -/
theorem affine_mem (L : Layer) {l u x : List ℚ} (h : InBox l u x) :
    InBox (affLo L l u) (affHi L l u) (affine L x) := zip_mem h L.W L.b

/-- `relu` keeps the order. -/
theorem relu_mem : ∀ {l u x : List ℚ}, InBox l u x → InBox (relu l) (relu u) (relu x)
  | [], [], [], _ => by simp [relu, InBox]
  | _ :: _, _ :: _, _ :: _, ⟨hl, hu, h⟩ =>
    ⟨max_le_max le_rfl hl, max_le_max le_rfl hu, relu_mem h⟩

/-- Interval bound propagation through the network: lower and upper bounds of the outputs. -/
def bounds : List Layer → List ℚ → List ℚ → List ℚ × List ℚ
  | [], l, u => (l, u)
  | [L], l, u => (affLo L l u, affHi L l u)
  | L :: Ls, l, u => bounds Ls (relu (affLo L l u)) (relu (affHi L l u))

/-- **Every input in the box gives an output in the propagated box.** -/
theorem eval_mem_bounds : ∀ (net : List Layer) {l u x : List ℚ}, InBox l u x →
    InBox (bounds net l u).1 (bounds net l u).2 (eval net x)
  | [], _, _, _, h => h
  | [L], _, _, _, h => affine_mem L h
  | L :: L' :: Ls, _, _, _, h => eval_mem_bounds (L' :: Ls) (relu_mem (affine_mem L h))

/-- The box `[a, b]` lies inside `[A, B]`: same lengths, `A ≤ a` and `b ≤ B` componentwise. -/
def Within : List ℚ → List ℚ → List ℚ → List ℚ → Prop
  | [], [], [], [] => True
  | a :: as, b :: bs, A :: As, B :: Bs => A ≤ a ∧ b ≤ B ∧ Within as bs As Bs
  | _, _, _, _ => False

/-- `Within` is decidable. -/
def decWithin : ∀ (a b A B : List ℚ), Decidable (Within a b A B)
  | [], [], [], [] => isTrue trivial
  | a :: as, b :: bs, A :: As, B :: Bs =>
    haveI := decWithin as bs As Bs
    inferInstanceAs (Decidable (A ≤ a ∧ b ≤ B ∧ Within as bs As Bs))
  | [], [], [], _ :: _ | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _
  | _ :: _, _ :: _, [], _ | _ :: _, _ :: _, _ :: _, [] => isFalse id

instance (a b A B : List ℚ) : Decidable (Within a b A B) := decWithin a b A B

/-- A smaller box inside a larger one. -/
theorem InBox.mono : ∀ {a b A B x : List ℚ}, Within a b A B → InBox a b x → InBox A B x
  | [], [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2, hw⟩, ⟨h3, h4, h⟩ =>
    ⟨h1.trans h3, h4.trans h2, InBox.mono hw h⟩

/-- The interval `[l, u]` split into `k` equal parts. -/
def splitDim (l u : ℚ) (k : ℕ) : List (ℚ × ℚ) :=
  (List.range k).map fun i : ℕ => (l + (u - l) * i / k, l + (u - l) * (i + 1) / k)

/-- Every point of `[l, u]` lies in one of the `k ≥ 1` parts. -/
lemma exists_part {l u x : ℚ} {k : ℕ} (hk : 0 < k) (hl : l ≤ x) (hu : x ≤ u) :
    ∃ p ∈ splitDim l u k, p.1 ≤ x ∧ x ≤ p.2 := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rcases eq_or_lt_of_le (hl.trans hu) with heq | hlt
  · refine ⟨(l + (u - l) * (0 : ℕ) / k, l + (u - l) * ((0 : ℕ) + 1) / k), ?_, ?_⟩
    · simp only [splitDim, List.mem_map, List.mem_range]
      exact ⟨0, hk, rfl⟩
    · subst heq
      constructor <;> simp <;> linarith
  · set t := (x - l) / (u - l) * k
    have hd : 0 < u - l := sub_pos.2 hlt
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ k := by
      have : (x - l) / (u - l) ≤ 1 := (div_le_one hd).2 (by linarith)
      calc t = (x - l) / (u - l) * k := rfl
        _ ≤ 1 * k := mul_le_mul_of_nonneg_right this hk'.le
        _ = k := one_mul _
    set i := min (k - 1) ⌊t⌋₊
    have hi : i < k := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk one_pos)
    refine ⟨(l + (u - l) * i / k, l + (u - l) * (i + 1) / k), ?_, ?_⟩
    · simp only [splitDim, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
    have hx : x = l + (u - l) * t / k := by
      simp only [t]; field_simp; ring
    have hlo : (i : ℚ) ≤ t := by
      calc (i : ℚ) ≤ (⌊t⌋₊ : ℚ) := by exact_mod_cast min_le_right _ _
        _ ≤ t := Nat.floor_le ht0
    have hhi : t ≤ (i : ℚ) + 1 := by
      rcases le_total (k - 1) ⌊t⌋₊ with h | h
      · have : i = k - 1 := min_eq_left h
        have : (i : ℚ) + 1 = k := by
          rw [this, Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      · have : i = ⌊t⌋₊ := min_eq_right h
        rw [this]
        exact (Nat.lt_floor_add_one t).le
    constructor
    · rw [hx]; simp only
      have := mul_le_mul_of_nonneg_left hlo hd.le
      have := div_le_div_of_nonneg_right this hk'.le
      linarith
    · rw [hx]; simp only
      have := mul_le_mul_of_nonneg_left hhi hd.le
      have := div_le_div_of_nonneg_right this hk'.le
      linarith

/-- The box `[l, u]` split into a grid: `ks[j]` equal parts along input `j`. -/
def cells : List ℚ → List ℚ → List ℕ → List (List ℚ × List ℚ)
  | l :: ls, u :: us, k :: ks =>
    (splitDim l u k).flatMap fun p => (cells ls us ks).map fun c => (p.1 :: c.1, p.2 :: c.2)
  | _, _, _ => [([], [])]

/-- **Every input in the box lies in one of the cells** (every `ks[j] ≥ 1`, one per input). -/
theorem exists_cell : ∀ {l u x : List ℚ} {ks : List ℕ}, ks.length = l.length → (∀ k ∈ ks, 0 < k) →
    InBox l u x → ∃ c ∈ cells l u ks, InBox c.1 c.2 x
  | [], [], [], [], _, _, _ => ⟨([], []), by simp [cells], trivial⟩
  | l :: ls, u :: us, x :: xs, k :: ks, hlen, hk, ⟨hl, hu, h⟩ => by
    obtain ⟨p, hp, hp1, hp2⟩ := exists_part (hk k (by simp)) hl hu
    obtain ⟨c, hc, hcx⟩ := exists_cell (ks := ks) (by simpa using hlen)
      (fun k' hk' => hk k' (by simp [hk'])) h
    refine ⟨(p.1 :: c.1, p.2 :: c.2), ?_, hp1, hp2, hcx⟩
    simp only [cells, List.mem_flatMap, List.mem_map]
    exact ⟨p, hp, c, hc, rfl⟩
  | [], [], [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, _ :: _, [], hlen, _, _ => by simp at hlen

/-- **Bounds by cells**: if the propagated box of every cell lies inside `[A, B]`, every input
in the box `[l, u]` gives an output in `[A, B]`. -/
theorem eval_mem_of_cells (net : List Layer) {l u A B : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, Within (bounds net c.1 c.2).1 (bounds net c.1 c.2).2 A B)
    {x : List ℚ} (hx : InBox l u x) : InBox A B (eval net x) := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact InBox.mono (h c hc) (eval_mem_bounds net hcx)

end NeuralNet

end Englib
