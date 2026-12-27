/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Rotor.CriticalSpeed.Defs
public import Englib.Mechanical.Vibration.Response
public import Englib.Core.Modes.Pencil

/-!
# Critical speeds of a rotor

A shaft with discs turns at the speed `Ω`. Bent a little, it does not only vibrate: its centre line
**whirls**, and the discs, tilted while they spin, push back with a gyroscopic moment that grows
with `Ω`. So the frequencies of the whirl change with the speed. At a **critical speed** a whirl
frequency equals the speed itself (or a multiple `s` of it, for loads that come `s` times per turn):
a small unbalance then bends the shaft more and more.

Without damping, the free motion is `M q̈ + Ω G q̇ + K q = 0`, with a skew matrix `G`. When the
supports are the same in both planes, the motion `x`, `y` of the two planes is

`M ẍ + Ω G ẏ + K x = 0`, `M ÿ − Ω G ẋ + K y = 0`,

with symmetric `M`, `G`, `K`, and every whirl is a sum of circles run **forward** (with the
rotation) or **backward**.

A whirl at the frequency `s Ω` obeys `K φ = Ω² N φ`, where `N` holds `s² M` and `s G` but not the
speed. So a critical speed is a critical value of a fixed pair of matrices (`Core.Modes.Pencil`),
and an exact factorisation at the two ends of a range of speeds decides for every speed between
them.

## Main definitions

* `Rotor.Spins`: the free motion of a rotor with the same supports in both planes.
* `Rotor.CircularWhirl`: a circular whirl at a given frequency.
* `Rotor.FreeWhirl`: a whirl at a given frequency of any rotor.

## Main statements

* `Rotor.no_circularWhirl`: if `K x = Ω² (s² M ∓ s G) x` only for `x = 0`, there is no circular
  whirl at the frequency `± s Ω`.
* `Rotor.exists_circularWhirl`: otherwise there is one.
* `Rotor.no_freeWhirl`, `Rotor.exists_freeWhirl`: the same for any rotor.

## Implementation notes

Linear model of small motions. Damping is not included: it lowers the peak at a critical speed, and
can also make a rotor unstable (oil whip, damping inside the shaft), which this module does not
study. The stiffness of the supports does not depend on the speed.

## Tags

rotor, critical speed, whirl, gyroscopic, Campbell diagram, unbalance, Jeffcott

## Summary

- Contents: whirl of a rotor with gyroscopic discs, and its critical speeds
- Results: **no critical speed in a whole range of speeds**, or one in it, from the critical values
  of a fixed pair of matrices; forward and backward whirl apart

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Matrix Complex

namespace Englib

namespace Rotor

open Response

variable {n : ℕ}

/-- **Free motion of a rotor with the same supports in both planes**, turning at the speed `Ω`: the
displacements `x` and `y` in the two planes obey `M ẍ + Ω G ẏ + K x = 0` and
`M ÿ − Ω G ẋ + K y = 0` at every time. `G` holds the polar moments of inertia of the discs. -/
def Spins (M G K : Matrix (Fin n) (Fin n) ℝ) (Ω : ℝ) (x vx ax y vy ay : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (vx t) t ∧ HasDerivAt vx (ax t) t ∧ HasDerivAt y (vy t) t ∧
    HasDerivAt vy (ay t) t ∧ M *ᵥ ax t + Ω • (G *ᵥ vy t) + K *ᵥ x t = 0 ∧
      M *ᵥ ay t - Ω • (G *ᵥ vx t) + K *ᵥ y t = 0

/-- The second plane of a circular whirl: a quarter of a turn behind the first. -/
noncomputable def quarter (φ : Fin n → ℂ) (i : Fin n) : ℂ := -I * φ i

/-- **A circular whirl** `x + i y = φ e^{iωt}` is a free motion of the rotor: each point of the
shaft runs on a circle, with the rotation when `ω > 0`, against it when `ω < 0`. -/
def CircularWhirl (M G K : Matrix (Fin n) (Fin n) ℝ) (Ω ω : ℝ) (φ : Fin n → ℂ) : Prop :=
  Spins M G K Ω (steady φ ω) (steady (vel φ ω) ω) (steady (vel (vel φ ω) ω) ω)
    (steady (quarter φ) ω) (steady (vel (quarter φ) ω) ω)
    (steady (vel (vel (quarter φ) ω) ω) ω)

/-- **A whirl of any rotor**: `q(t) = Re (φ e^{iωt})` obeys `M q̈ + Ω G q̇ + K q = 0`. -/
def FreeWhirl (M G K : Matrix (Fin n) (Fin n) ℝ) (Ω ω : ℝ) (φ : Fin n → ℂ) : Prop :=
  Moves ⟨M, Ω • G, K⟩ (fun _ => 0) (steady φ ω) (steady (vel φ ω) ω)
    (steady (vel (vel φ ω) ω) ω)

/-! ### The same supports in both planes -/

/-- **No circular whirl at the frequency `ω = d s Ω`** (`d = 1` forward, `d = −1` backward) when
`K x = Ω² (s² M − d s G) x` only for `x = 0`. -/
theorem no_circularWhirl {M G K : Matrix (Fin n) (Fin n) ℝ} {Ω s d : ℝ} (hd : d * d = 1)
    (h : ∀ x, K *ᵥ x = Ω ^ 2 • (((s * s) • M - (d * s) • G) *ᵥ x) → x = 0) {φ : Fin n → ℂ}
    (hw : CircularWhirl M G K Ω (d * s * Ω) φ) : φ = 0 := by
  obtain ⟨-, -, -, -, h1, h2⟩ := hw 0
  -- At `t = 0` the equations are those of the real and of the imaginary part of `φ`.
  have e0 : ∀ ψ : Fin n → ℂ, steady ψ (d * s * Ω) 0 = fun i => (ψ i).re := fun ψ => by
    funext i; simp [steady]
  simp only [e0] at h1 h2
  have key : ∀ x : Fin n → ℝ, M *ᵥ ((-(d * s * Ω) ^ 2) • x) + Ω • (G *ᵥ ((d * s * Ω) • x)) +
      K *ᵥ x = 0 → x = 0 := by
    intro x hx
    refine h x ?_
    simp only [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec] at hx ⊢
    funext i
    have := congrFun hx i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this + (Ω ^ 2 * s ^ 2 * (M *ᵥ x) i) * hd
  set ω := d * s * Ω with hω
  have v1 : (fun i => (vel (vel φ ω) ω i).re) = (-ω ^ 2) • fun i => (φ i).re := by
    funext i; simp [vel, pow_two]; ring
  have v2 : (fun i => (vel (quarter φ) ω i).re) = ω • fun i => (φ i).re := by
    funext i; simp [vel, quarter]
  have v3 : (fun i => (vel (vel (quarter φ) ω) ω i).re) = (-ω ^ 2) • fun i => (φ i).im := by
    funext i; simp [vel, quarter, pow_two]; ring
  have v4 : (fun i => (vel φ ω i).re) = -(ω • fun i => (φ i).im) := by
    funext i; simp [vel]
  have v5 : (fun i => (quarter φ i).re) = fun i => (φ i).im := by
    funext i; simp [quarter]
  rw [v1, v2] at h1
  rw [v3, v4, v5, Matrix.mulVec_neg, smul_neg, sub_neg_eq_add] at h2
  have hre := key _ h1
  have him := key _ h2
  funext i
  exact Complex.ext (congrFun hre i) (congrFun him i)

/-- **A circular whirl at the frequency `ω = d s Ω`** when `K x = Ω² (s² M − d s G) x` for some
`x ≠ 0`: the shaft keeps the shape `x` and turns with it. -/
theorem exists_circularWhirl {M G K : Matrix (Fin n) (Fin n) ℝ} {Ω s d : ℝ} (hd : d * d = 1)
    {x : Fin n → ℝ} (h : K *ᵥ x = Ω ^ 2 • (((s * s) • M - (d * s) • G) *ᵥ x)) :
    CircularWhirl M G K Ω (d * s * Ω) fun i => (x i : ℂ) := by
  have hx := fun i => congrFun h i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    at hx
  intro t
  set ω := d * s * Ω with hω
  set c := (Complex.exp (I * ((ω * t : ℝ) : ℂ))).re with hc
  set e := (Complex.exp (I * ((ω * t : ℝ) : ℂ))).im with he
  have s1 : steady (vel (vel (fun i => (x i : ℂ)) ω) ω) ω t = (-(ω ^ 2) * c) • x := by
    funext i; simp [steady, vel, hc, pow_two]; ring
  have s2 : steady (fun i => (x i : ℂ)) ω t = c • x := by
    funext i; simp [steady, hc]; ring
  have s3 : steady (vel (fun i => (x i : ℂ)) ω) ω t = (-(ω * e)) • x := by
    funext i; simp [steady, vel, he]; ring
  have s4 : steady (vel (vel (quarter fun i => (x i : ℂ)) ω) ω) ω t = (-(ω ^ 2) * e) • x := by
    funext i; simp [steady, vel, quarter, he, pow_two]; ring
  have s5 : steady (quarter fun i => (x i : ℂ)) ω t = e • x := by
    funext i; simp [steady, quarter, he]; ring
  have s6 : steady (vel (quarter fun i => (x i : ℂ)) ω) ω t = (ω * c) • x := by
    funext i; simp [steady, vel, quarter, hc]; ring
  refine ⟨hasDerivAt_steady _ _ _, hasDerivAt_steady _ _ _, hasDerivAt_steady _ _ _,
    hasDerivAt_steady _ _ _, ?_, ?_⟩
  · rw [s1, s2, s6]
    funext i
    simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx i,
      hω]
    linear_combination (-(c * s ^ 2 * Ω ^ 2 * (M *ᵥ x) i)) * hd
  · rw [s3, s4, s5]
    funext i
    simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hx i, hω]
    linear_combination (-(e * s ^ 2 * Ω ^ 2 * (M *ᵥ x) i)) * hd

/-! ### Any rotor -/

/-- The matrices of `K φ = Ω² N φ` for a complex `φ = a + i b`: `N (a, b) = (s² M a + s G b,
s² M b − s G a)`. -/
def Coupled (M G K : Matrix (Fin n) (Fin n) ℝ) (Ω s : ℝ) (a b : Fin n → ℝ) : Prop :=
  K *ᵥ a = Ω ^ 2 • ((s * s) • (M *ᵥ a) + s • (G *ᵥ b)) ∧
    K *ᵥ b = Ω ^ 2 • ((s * s) • (M *ᵥ b) - s • (G *ᵥ a))

/-- `dyn` of a whirl at the frequency `s Ω`, split into real and imaginary parts. -/
lemma dyn_eq_zero_iff {M G K : Matrix (Fin n) (Fin n) ℝ} {Ω s : ℝ} (φ : Fin n → ℂ) :
    dyn ⟨M, Ω • G, K⟩ (s * Ω) *ᵥ φ = 0 ↔
      Coupled M G K Ω s (fun i => (φ i).re) (fun i => (φ i).im) := by
  have hsum : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n),
      (A *ᵥ v) i = ∑ j, A i j * v j := fun _ _ _ => rfl
  have hre : ∀ i, ((dyn ⟨M, Ω • G, K⟩ (s * Ω) *ᵥ φ) i).re =
      (K *ᵥ fun i => (φ i).re) i - Ω ^ 2 * (s * s * (M *ᵥ fun i => (φ i).re) i +
        s * (G *ᵥ fun i => (φ i).im) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Finset.mul_sum, mul_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [dyn, pow_two]
    ring
  have him : ∀ i, ((dyn ⟨M, Ω • G, K⟩ (s * Ω) *ᵥ φ) i).im =
      (K *ᵥ fun i => (φ i).im) i - Ω ^ 2 * (s * s * (M *ᵥ fun i => (φ i).im) i -
        s * (G *ᵥ fun i => (φ i).re) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Finset.mul_sum, mul_sub]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [dyn, pow_two]
    ring
  constructor
  · intro h
    constructor <;> funext i
    · have := hre i
      rw [h] at this
      simp only [Pi.zero_apply, Complex.zero_re] at this
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
    · have := him i
      rw [h] at this
      simp only [Pi.zero_apply, Complex.zero_im] at this
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linarith
  · rintro ⟨h1, h2⟩
    funext i
    have a := congrFun h1 i
    have b := congrFun h2 i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at a b
    refine Complex.ext ?_ ?_
    · rw [hre, a]; simp
    · rw [him, b]; simp

/-- **No whirl at the frequency `s Ω`** when `Coupled` holds only for `a = b = 0`: a motion
`q(t) = Re (φ e^{isΩt})` that obeys the equation of motion is `0` at every time. -/
theorem no_freeWhirl {M G K : Matrix (Fin n) (Fin n) ℝ} {Ω s : ℝ}
    (h : ∀ a b, Coupled M G K Ω s a b → a = 0 ∧ b = 0) {φ : Fin n → ℂ}
    (hw : FreeWhirl M G K Ω (s * Ω) φ) : steady φ (s * Ω) = 0 := by
  have h0 : FreeWhirl M G K Ω (s * Ω) 0 := by
    have e : steady (0 : Fin n → ℂ) (s * Ω) = fun _ => 0 := by
      funext t i; simp [steady]
    have v : vel (0 : Fin n → ℂ) (s * Ω) = 0 := by funext i; simp [vel]
    simp only [FreeWhirl, v, e]
    exact fun t => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, by simp⟩
  have := steady_unique (fun e he => ?_) h0 hw
  · rw [this]
    funext t i
    simp [steady]
  · obtain ⟨a, b⟩ := h _ _ ((dyn_eq_zero_iff e).1 he)
    funext i
    exact Complex.ext (congrFun a i) (congrFun b i)

/-- **A whirl at the frequency `s Ω`** when `Coupled` holds for some `(a, b) ≠ 0`. -/
theorem exists_freeWhirl {M G K : Matrix (Fin n) (Fin n) ℝ} {Ω s : ℝ} {a b : Fin n → ℝ}
    (h : Coupled M G K Ω s a b) : FreeWhirl M G K Ω (s * Ω) fun i => ⟨a i, b i⟩ := by
  have hd := (dyn_eq_zero_iff (M := M) (G := G) (K := K) (Ω := Ω) (s := s)
    fun i => ⟨a i, b i⟩).2 h
  refine fun t => ⟨hasDerivAt_steady _ _ _, hasDerivAt_steady _ _ _, funext fun i => ?_⟩
  have := steady_lhs ⟨M, Ω • G, K⟩ (fun i => ⟨a i, b i⟩) (s * Ω) t i
  rw [hd] at this
  simpa using this

/-! ### The stiffness of the supports, within ranges -/

/-- The stiffness `K + p₁ A₁ + p₂ A₂ + …` for real values `p`. -/
noncomputable def stiff (K : Matrix (Fin n) (Fin n) ℝ) :
    List (Matrix (Fin n) (Fin n) ℝ) → List ℝ → Matrix (Fin n) (Fin n) ℝ
  | A :: As, x :: xs => stiff (K + x • A) As xs
  | _, _ => K

lemma quadForm_add_smul (A B : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (w : Fin n → ℝ) :
    quadForm (A + x • B) w = quadForm A w + x * quadForm B w := by
  simp [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add]

/-- A larger support stiffness makes the whole stiffness larger. -/
lemma stiff_mono (w : Fin n → ℝ) : ∀ {As : List (Matrix (Fin n) (Fin n) ℝ)}
    {K K' : Matrix (Fin n) (Fin n) ℝ} {p p' : List ℝ}, (∀ A ∈ As, 0 ≤ quadForm A w) →
    quadForm K w ≤ quadForm K' w → List.Forall₂ (· ≤ ·) p p' →
      quadForm (stiff K As p) w ≤ quadForm (stiff K' As p') w
  | [], K, K', p, p', _, hK, _ => by cases p <;> cases p' <;> simpa [stiff] using hK
  | _ :: _, _, _, _, _, _, hK, .nil => by simpa [stiff] using hK
  | A :: As, K, K', _, _, hA, hK, .cons h hs => by
    simp only [stiff]
    refine stiff_mono w (fun B hB => hA B (List.mem_cons_of_mem _ hB)) ?_ hs
    rw [quadForm_add_smul, quadForm_add_smul]
    exact add_le_add hK (mul_le_mul_of_nonneg_right h (hA A List.mem_cons_self))

lemma stiff_sym : ∀ {As : List (Matrix (Fin n) (Fin n) ℝ)} {K : Matrix (Fin n) (Fin n) ℝ}
    {p : List ℝ}, (∀ A ∈ As, Aᵀ = A) → Kᵀ = K → (stiff K As p)ᵀ = stiff K As p
  | [], K, p, _, hK => by cases p <;> simpa [stiff] using hK
  | _ :: _, _, [], _, hK => by simpa [stiff] using hK
  | A :: As, K, x :: p, hA, hK => by
    simp only [stiff]
    refine stiff_sym (fun B hB => hA B (List.mem_cons_of_mem _ hB)) ?_
    rw [Matrix.transpose_add, Matrix.transpose_smul, hK, hA A List.mem_cons_self]

end Rotor

end Englib
