/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Rotor.CriticalSpeed
public import Englib.Mechanical.Rotor.CriticalSpeed
public import Englib.Cert.Core.Modes.Frequencies.Meaning
public import Englib.Cert.Mechanical.Vibration.Response.Meaning

/-!
# Critical speeds of a rotor: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main definitions

* `Cert.VerifiedCriticalSpeeds.Critical`: at this speed the rotor has a free whirl at `s` times the
  speed, in the given direction.

## Main statements

* `Cert.VerifiedCriticalSpeeds.clear`: **no speed of the range is critical**, for every stiffness of
  the supports in its range.
* `Cert.VerifiedCriticalSpeeds.none_missed`: **every critical speed up to `top` lies in one of the
  ranges given**.
* `Cert.VerifiedCriticalSpeeds.each_holds_one`: each of these ranges holds a critical speed.
-/

@[expose] public section

open Matrix

namespace Englib.Cert

open Englib.Run Englib.Cert Response Rotor

/-! ### A pair of matrices -/

section Pencil

variable {n : ℕ}

lemma realM_sub_smul (K N : Fin n → Fin n → ℚ) (s : ℚ) :
    (MatQ.asMat (shiftMat K N s)).map (Rat.castHom ℝ) = realM K - (s : ℝ) • realM N := by
  rw [shiftMat_eq, map_shift]
  rfl

lemma factor_nonneg (u : FreqUnit) : (0 : ℝ) ≤ u.factorLo := by
  cases u <;> simp only [FreqUnit.factorLo, TrigBounds.piLo] <;> norm_num

lemma factor_pos (u : FreqUnit) : 0 < u.factor := by
  cases u <;> simp only [FreqUnit.factor] <;> positivity

lemma sqDown_le {x : ℚ} {y : ℝ} (h0 : 0 ≤ x) (h : (x : ℝ) ≤ y) : ((sqDown x : ℚ) : ℝ) ≤ y ^ 2 := by
  have hp : (0 : ℚ) < 2 ^ speedPlaces := by positivity
  have h1 : (0 : ℚ) ≤ ((x * 2 ^ speedPlaces).floor : ℚ) / 2 ^ speedPlaces := by
    refine div_nonneg ?_ hp.le
    exact_mod_cast Rat.le_floor_iff.2 (by simpa using mul_nonneg h0 hp.le)
  have h2 : ((x * 2 ^ speedPlaces).floor : ℚ) / 2 ^ speedPlaces ≤ x := by
    rw [div_le_iff₀ hp]
    exact Rat.floor_le _
  rw [sqDown]
  push_cast
  refine pow_le_pow_left₀ (by exact_mod_cast h1) (le_trans ?_ h) 2
  exact_mod_cast h2

lemma le_sqUp {x : ℚ} {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ (x : ℝ)) : y ^ 2 ≤ ((sqUp x : ℚ) : ℝ) := by
  have hp : (0 : ℚ) < 2 ^ speedPlaces := by positivity
  have h2 : x ≤ (-((-(x * 2 ^ speedPlaces)).floor : ℚ)) / 2 ^ speedPlaces := by
    rw [le_div_iff₀ hp]
    have := Rat.floor_le (-(x * 2 ^ speedPlaces))
    linarith
  rw [sqUp]
  push_cast
  refine pow_le_pow_left₀ h0 (h.trans ?_) 2
  exact_mod_cast h2

/-- The stiffness `K` lies between those of the pencil, is symmetric and positive definite, and the
weakening matrix is symmetric. -/
structure SpeedPencil.Fits (P : SpeedPencil) (K : Matrix (Fin P.m) (Fin P.m) ℝ) : Prop where
  /-- `K` is symmetric. -/
  symK : Kᵀ = K
  /-- `N` is symmetric. -/
  symN : (realM P.N)ᵀ = realM P.N
  /-- `K` is positive definite. -/
  pos : ∀ x, x ≠ 0 → 0 < quadForm K x
  /-- `K` is at least the lowest stiffness. -/
  low : ∀ x, quadForm (realM P.K₁) x ≤ quadForm K x
  /-- `K` is at most the highest stiffness. -/
  high : ∀ x, quadForm K x ≤ quadForm (realM P.K₂) x

variable {P : SpeedPencil} {K : Matrix (Fin P.m) (Fin P.m) ℝ} {u : FreqUnit}

/-- `clearOk`: no critical speed in the range. -/
theorem clearOk_spec (hF : P.Fits K) {lo hi : ℚ} (h : P.clearOk u lo hi = true) {f : ℝ}
    (h1 : (lo : ℝ) ≤ f) (h2 : f ≤ hi) {x : Fin P.m → ℝ}
    (he : K *ᵥ x = (u.factor * f) ^ 2 • (realM P.N *ᵥ x)) : x = 0 := by
  simp only [SpeedPencil.clearOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hlh, hhi⟩, h⟩ := h
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hf : 0 ≤ f := hlo'.trans h1
  have hup : (u.factor * f) ^ 2 ≤ ((sqUp (u.factorHi * hi) : ℚ) : ℝ) := by
    refine le_sqUp (mul_nonneg (factor_pos u).le hf) ?_
    push_cast
    exact mul_le_mul u.le_factorHi h2 hf ((factor_pos u).le.trans u.le_factorHi)
  revert h
  split
  · simp
  next b hb =>
  intro h
  obtain ⟨L₂, D₂, hA₂, hD₂, hc₂⟩ := negCount_spec hb
  rw [realM_sub_smul] at hA₂
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have hb0 : b = 0 := by simpa using h
    exact ModeCount.no_critical_upTo hF.symK hF.symN hF.pos hF.low hA₂ hD₂ (by rw [hc₂, hb0])
      (sq_nonneg _) hup he
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h⟩ := h
    revert h
    split
    · simp
    next a ha =>
    intro h
    obtain ⟨L₁, D₁, hA₁, hD₁, hc₁⟩ := negCount_spec ha
    rw [realM_sub_smul] at hA₁
    have hdown : ((sqDown (u.factorLo * lo) : ℚ) : ℝ) ≤ (u.factor * f) ^ 2 := by
      refine sqDown_le ?_ ?_
      · have : (0 : ℚ) ≤ u.factorLo := by exact_mod_cast factor_nonneg u
        exact mul_nonneg this hlo
      · push_cast
        exact mul_le_mul u.factorLo_le h1 hlo' (factor_pos u).le
    exact ModeCount.no_critical hF.symK hF.symN hF.pos hF.low hF.high (by exact_mod_cast h0)
      hA₁ hA₂ hD₂ (by rw [hc₁, hc₂]; simpa using h) hdown hup he

/-- `holdsOk`: a critical speed in the range. -/
theorem holdsOk_spec (hF : P.Fits K) {lo hi : ℚ} (h : P.holdsOk u lo hi = true) :
    (0 : ℝ) < lo ∧ ∃ f : ℝ, (lo : ℝ) < f ∧ f < hi ∧ ∃ x : Fin P.m → ℝ, x ≠ 0 ∧
      K *ᵥ x = (u.factor * f) ^ 2 • (realM P.N *ᵥ x) := by
  simp only [SpeedPencil.holdsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlo, hlh⟩, h0⟩, h⟩ := h
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) < hi := by exact_mod_cast hlo.trans hlh
  have hfp := factor_pos u
  revert h
  split
  · next a b ha hb =>
    intro h
    obtain ⟨L₁, D₁, hA₁, hD₁, hc₁⟩ := negCount_spec ha
    obtain ⟨L₂, D₂, hA₂, hD₂, hc₂⟩ := negCount_spec hb
    rw [realM_sub_smul] at hA₁ hA₂
    have hup : (u.factor * lo) ^ 2 ≤ ((sqUp (u.factorHi * lo) : ℚ) : ℝ) := by
      refine le_sqUp (mul_nonneg hfp.le hlo'.le) ?_
      push_cast
      exact mul_le_mul_of_nonneg_right u.le_factorHi hlo'.le
    have hdown : ((sqDown (u.factorLo * hi) : ℚ) : ℝ) ≤ (u.factor * hi) ^ 2 := by
      refine sqDown_le ?_ ?_
      · have : (0 : ℚ) ≤ u.factorLo := by exact_mod_cast factor_nonneg u
        exact mul_nonneg this (hlo.trans hlh).le
      · push_cast
        exact mul_le_mul_of_nonneg_right u.factorLo_le hhi'.le
    have hpos : (0 : ℝ) < ((sqUp (u.factorHi * lo) : ℚ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hup
    obtain ⟨s, hs1, hs2, x, hx, he⟩ := ModeCount.exists_critical hF.symK hF.symN hF.pos hF.low
      hF.high hpos (by exact_mod_cast h0) hA₁ hD₁ hA₂ (by rw [hc₁, hc₂]; simpa using h)
    have hs0 : 0 < s := hpos.trans hs1
    have hsq : (u.factor * (Real.sqrt s / u.factor)) ^ 2 = s := by
      rw [mul_div_cancel₀ _ hfp.ne', Real.sq_sqrt hs0.le]
    refine ⟨hlo', Real.sqrt s / u.factor, ?_, ?_, x, hx, by rw [hsq]; exact he⟩
    · rw [lt_div_iff₀ hfp, mul_comm]
      exact Real.lt_sqrt_of_sq_lt (hup.trans_lt hs1)
    · rw [div_lt_iff₀ hfp, mul_comm]
      exact (Real.sqrt_lt' (by positivity)).2 (hs2.trans_le hdown)
  · simp

/-- `allOk`: every critical speed lies in one of the ranges, and each range holds one. -/
theorem allOk_spec (hF : P.Fits K) : ∀ {ranges : List (ℚ × ℚ)} {start top : ℚ},
    P.allOk u start ranges top = true →
      (∀ f : ℝ, (start : ℝ) ≤ f → f ≤ top → (∀ r ∈ ranges, ¬ ((r.1 : ℝ) < f ∧ f < r.2)) →
        ∀ x : Fin P.m → ℝ, K *ᵥ x = (u.factor * f) ^ 2 • (realM P.N *ᵥ x) → x = 0) ∧
      ∀ r ∈ ranges, (0 : ℝ) < r.1 ∧ ∃ f : ℝ, (r.1 : ℝ) < f ∧ f < r.2 ∧ ∃ x : Fin P.m → ℝ, x ≠ 0 ∧
        K *ᵥ x = (u.factor * f) ^ 2 • (realM P.N *ᵥ x)
  | [], start, top, h =>
    ⟨fun _ h1 h2 _ _ he => clearOk_spec hF h h1 h2 he, by simp⟩
  | (a, b) :: rest, start, top, h => by
    simp only [SpeedPencil.allOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := allOk_spec hF h3
    refine ⟨fun f hf1 hf2 hr x he => ?_, fun r hr => ?_⟩
    · rcases le_or_gt f a with ha | ha
      · exact clearOk_spec hF h1 hf1 ha he
      · have hb : (b : ℝ) ≤ f := by
          by_contra hb
          exact hr (a, b) List.mem_cons_self ⟨ha, not_le.1 hb⟩
        exact i1 f hb hf2 (fun r hr' => hr r (List.mem_cons_of_mem _ hr')) x he
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact holdsOk_spec hF h2
      · exact i2 r hr

end Pencil

/-! ### The rotor -/

variable {n : ℕ}

lemma realM_stiffQ : ∀ (As : List (Fin n → Fin n → ℚ)) (K : Fin n → Fin n → ℚ) (xs : List ℚ),
    realM (stiffQ K As xs) = stiff (realM K) (As.map realM) (xs.map fun x : ℚ => (x : ℝ))
  | [], K, xs => by cases xs <;> simp [stiffQ, stiff]
  | A :: As, K, [] => by simp [stiffQ, stiff]
  | A :: As, K, x :: xs => by
    rw [stiffQ, realM_stiffQ As _ xs, List.map_cons, List.map_cons, stiff]
    congr 1
    ext i j
    simp [realM]

/-- The two halves of a vector. -/
def firstHalf (x : Fin (n + n) → ℝ) (i : Fin n) : ℝ := x (Fin.castAdd n i)

/-- The second half of a vector. -/
def secondHalf (x : Fin (n + n) → ℝ) (i : Fin n) : ℝ := x (Fin.natAdd n i)

section Blocks

variable {α : Type} (A B C D : Fin n → Fin n → α) (i j : Fin n)

lemma blocks_ll : blocks A B C D (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp only [blocks, Fin.addCases_left]

lemma blocks_lr : blocks A B C D (Fin.castAdd n i) (Fin.natAdd n j) = B i j := by
  simp only [blocks, Fin.addCases_left, Fin.addCases_right]

lemma blocks_rl : blocks A B C D (Fin.natAdd n i) (Fin.castAdd n j) = C i j := by
  simp only [blocks, Fin.addCases_left, Fin.addCases_right]

lemma blocks_rr : blocks A B C D (Fin.natAdd n i) (Fin.natAdd n j) = D i j := by
  simp only [blocks, Fin.addCases_right]

end Blocks

/-- The block matrix over the reals. -/
def blocksR (A B C D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  blocks A B C D

section BlocksR

variable (A B C D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)

lemma blocksR_ll : blocksR A B C D (Fin.castAdd n i) (Fin.castAdd n j) = A i j :=
  blocks_ll A B C D i j

lemma blocksR_lr : blocksR A B C D (Fin.castAdd n i) (Fin.natAdd n j) = B i j :=
  blocks_lr A B C D i j

lemma blocksR_rl : blocksR A B C D (Fin.natAdd n i) (Fin.castAdd n j) = C i j :=
  blocks_rl A B C D i j

lemma blocksR_rr : blocksR A B C D (Fin.natAdd n i) (Fin.natAdd n j) = D i j :=
  blocks_rr A B C D i j

end BlocksR

lemma realM_blocks (A B C D : Fin n → Fin n → ℚ) :
    realM (blocks A B C D) = blocksR (realM A) (realM B) (realM C) (realM D) := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [realM, blocksR_ll, blocksR_lr, blocksR_rl, blocksR_rr, blocks_ll, blocks_lr,
      blocks_rl, blocks_rr]

lemma blocksR_first (A B C D : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + n) → ℝ) :
    firstHalf (blocksR A B C D *ᵥ x) = A *ᵥ firstHalf x + B *ᵥ secondHalf x := by
  funext i
  simp only [firstHalf, secondHalf, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
    Pi.add_apply, blocksR_ll, blocksR_lr]

lemma blocksR_second (A B C D : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + n) → ℝ) :
    secondHalf (blocksR A B C D *ᵥ x) = C *ᵥ firstHalf x + D *ᵥ secondHalf x := by
  funext i
  simp only [firstHalf, secondHalf, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
    Pi.add_apply, blocksR_rl, blocksR_rr]

lemma blocksR_sym {A B C D : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (hB : Bᵀ = C) : (blocksR A B C D)ᵀ = blocksR A B C D := by
  have h1 := fun i j => congrFun (congrFun hA i) j
  have h2 := fun i j => congrFun (congrFun hD i) j
  have h3 := fun i j => congrFun (congrFun hB i) j
  simp only [Matrix.transpose_apply] at h1 h2 h3
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    rw [Matrix.transpose_apply] <;>
    simp only [blocksR_ll, blocksR_lr, blocksR_rl, blocksR_rr, h1, h2, h3]

lemma halves_ext {x y : Fin (n + n) → ℝ} (h1 : firstHalf x = firstHalf y)
    (h2 : secondHalf x = secondHalf y) : x = y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun h1 i
  · exact congrFun h2 i

lemma dot_halves (x y : Fin (n + n) → ℝ) :
    x ⬝ᵥ y = firstHalf x ⬝ᵥ firstHalf y + secondHalf x ⬝ᵥ secondHalf y := by
  simp [dotProduct, Fin.sum_univ_add, firstHalf, secondHalf]

lemma quadForm_twice (K : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + n) → ℝ) :
    quadForm (blocksR K 0 0 K) x = quadForm K (firstHalf x) + quadForm K (secondHalf x) := by
  rw [quadForm, dot_halves, blocksR_first, blocksR_second]
  simp [quadForm]

lemma twice_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ x, x ≠ 0 → 0 < quadForm K x)
    (x : Fin (n + n) → ℝ) (hx : x ≠ 0) : 0 < quadForm (blocksR K 0 0 K) x := by
  rw [quadForm_twice]
  have nn : ∀ y, 0 ≤ quadForm K y := fun y => by
    by_cases hy : y = 0
    · simp [hy, quadForm]
    · exact (hK y hy).le
  by_cases h1 : firstHalf x = 0
  · have h2 : secondHalf x ≠ 0 := fun h2 => hx (halves_ext (by rw [h1]; rfl) (by rw [h2]; rfl))
    linarith [nn (firstHalf x), hK _ h2]
  · linarith [nn (secondHalf x), hK _ h1]

lemma twice_mono {K K' : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x, quadForm K x ≤ quadForm K' x)
    (x : Fin (n + n) → ℝ) : quadForm (blocksR K 0 0 K) x ≤ quadForm (blocksR K' 0 0 K') x := by
  rw [quadForm_twice, quadForm_twice]
  exact add_le_add (h _) (h _)

lemma realM_twice (K : Fin n → Fin n → ℚ) : realM (twice K) = blocksR (realM K) 0 0 (realM K) := by
  have z : realM (fun _ _ : Fin n => (0 : ℚ)) = 0 := by ext i j; simp [realM]
  rw [twice, realM_blocks, z]

namespace VerifiedCriticalSpeeds

variable (V : VerifiedCriticalSpeeds)

/-- The mass matrix, with real entries. -/
noncomputable def Mr : Matrix (Fin V.R.n) (Fin V.R.n) ℝ := realM V.R.M

/-- The gyroscopic matrix for the speed 1 rad/s, with real entries. -/
noncomputable def Gr : Matrix (Fin V.R.n) (Fin V.R.n) ℝ := realM V.R.G

/-- The stiffness matrix for the values `p` of the uncertain stiffnesses. -/
noncomputable def Kr (p : List ℝ) : Matrix (Fin V.R.n) (Fin V.R.n) ℝ :=
  stiff (realM V.R.K) (V.R.As.map realM) p

/-- **The speed `f` (in the certificate's unit) is critical**: turning at `Ω = factor · f`, the
rotor has a free whirl, not at rest, whose frequency is `s Ω`: a circle run with the rotation
(`forward`), against it (`backward`), or, for a rotor whose planes differ, any whirl. -/
def Critical (p : List ℝ) (w : Whirl) (f : ℝ) : Prop :=
  match w with
  | .forward => ∃ φ, φ ≠ 0 ∧ CircularWhirl V.Mr V.Gr (V.Kr p) (V.unit.factor * f)
      (1 * V.R.s * (V.unit.factor * f)) φ
  | .backward => ∃ φ, φ ≠ 0 ∧ CircularWhirl V.Mr V.Gr (V.Kr p) (V.unit.factor * f)
      (-1 * V.R.s * (V.unit.factor * f)) φ
  | .any => ∃ φ, steady φ (V.R.s * (V.unit.factor * f)) ≠ 0 ∧
      FreeWhirl V.Mr V.Gr (V.Kr p) (V.unit.factor * f) (V.R.s * (V.unit.factor * f)) φ

/-- The stiffness matrix of the pair of matrices of a direction. -/
noncomputable def bigK (p : List ℝ) : (w : Whirl) →
    Matrix (Fin (V.R.pencil w).m) (Fin (V.R.pencil w).m) ℝ
  | .forward => V.Kr p
  | .backward => V.Kr p
  | .any => blocksR (V.Kr p) 0 0 (V.Kr p)

lemma sameN_real (d : Bool) : realM (sameN V.R.M V.R.G V.R.s d) =
    ((V.R.s : ℝ) * V.R.s) • V.Mr - ((if d then (1 : ℝ) else -1) * V.R.s) • V.Gr := by
  ext i j
  cases d <;> simp [realM, sameN, Mr, Gr]

lemma anyN_real : realM (anyN V.R.M V.R.G V.R.s) = blocksR (((V.R.s : ℝ) * V.R.s) • V.Mr)
    ((V.R.s : ℝ) • V.Gr) (-((V.R.s : ℝ) • V.Gr)) (((V.R.s : ℝ) * V.R.s) • V.Mr) := by
  rw [anyN, realM_blocks]
  congr 1 <;> ext i j <;> simp [realM, Mr, Gr]

/-- What `RotorQ.ok` gives. -/
lemma facts {p : List ℝ} (hp : InRanges p V.R.ps) :
    (V.Mrᵀ = V.Mr) ∧ (V.same = true → V.Grᵀ = V.Gr) ∧ (V.same = false → V.Grᵀ = -V.Gr) ∧
      ((V.Kr p)ᵀ = V.Kr p) ∧ (∀ x, x ≠ 0 → 0 < quadForm (V.Kr p) x) ∧ (0 : ℝ) < V.R.s ∧
      (∀ x, quadForm (realM (stiffQ V.R.K V.R.As (V.R.ps.map (·.lo)))) x ≤
        quadForm (V.Kr p) x) ∧
      ∀ x, quadForm (V.Kr p) x ≤ quadForm (realM (stiffQ V.R.K V.R.As (V.R.ps.map (·.hi)))) x := by
  have h := V.hR
  simp only [RotorQ.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hM, -⟩, hG⟩, hK⟩, hA⟩, hlow⟩, hs⟩, -⟩, -⟩ := h
  have hA' : ∀ A ∈ V.R.As.map realM, Aᵀ = A ∧ ∀ w, 0 ≤ quadForm A w := by
    intro A h
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 h
    exact ⟨sym_of_symOk (hA B hB).1, nonneg_of_psdOk (hA B hB).2⟩
  have hl : List.Forall₂ (· ≤ ·) ((V.R.ps.map (·.lo)).map fun x : ℚ => (x : ℝ)) p := by
    rw [List.map_map, List.forall₂_map_left_iff]
    exact (List.Forall₂.flip hp).imp fun _ _ h => h.1
  have hh : List.Forall₂ (· ≤ ·) p ((V.R.ps.map (·.hi)).map fun x : ℚ => (x : ℝ)) := by
    rw [List.map_map, List.forall₂_map_right_iff]
    exact hp.imp fun _ _ h => h.2
  have low : ∀ x, quadForm (realM (stiffQ V.R.K V.R.As (V.R.ps.map (·.lo)))) x ≤
      quadForm (V.Kr p) x := fun x => by
    rw [realM_stiffQ]
    exact stiff_mono x (fun A h => (hA' A h).2 x) le_rfl hl
  refine ⟨sym_of_symOk hM, fun hsame => ?_, fun hsame => ?_,
    stiff_sym (fun A h => (hA' A h).1) (sym_of_symOk hK), fun x hx => ?_, by exact_mod_cast hs,
    low, fun x => ?_⟩
  · rw [hsame] at hG
    exact sym_of_symOk hG
  · rw [hsame] at hG
    have h' := MatQ.same_iff.1 (of_decide_eq_true hG)
    ext i j
    have := congrFun (congrFun h' i) j
    simp only [MatQ.transpose, MatQ.neg] at this
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Gr, realM, this]
    push_cast
    rfl
  · refine lt_of_lt_of_le ?_ (low x)
    simp only [stored, MatQ.memo_eq] at hlow
    exact posDef_of_ldlOk hlow x hx
  · rw [realM_stiffQ]
    exact stiff_mono x (fun A h => (hA' A h).2 x) le_rfl hh

/-- The stiffness lies between those of the pair of matrices. -/
lemma fits {p : List ℝ} (hp : InRanges p V.R.ps) {w : Whirl} (hw : V.same = true ↔ w ≠ .any) :
    (V.R.pencil w).Fits (V.bigK p w) := by
  obtain ⟨hM, hGs, hGk, hK, hpos, -, hlow, hhigh⟩ := V.facts hp
  have e : ∀ A : Fin V.R.n → Fin V.R.n → ℚ, (stored A).val = A := fun A => by
    simp [stored, MatQ.memo_eq]
  have same : ∀ d, V.same = true →
      (realM (sameN V.R.M V.R.G V.R.s d))ᵀ = realM (sameN V.R.M V.R.G V.R.s d) := by
    intro d hsame
    rw [sameN_real, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hM,
      hGs hsame]
  cases w with
  | forward =>
    refine ⟨hK, same true (hw.2 (by simp)), hpos, ?_, ?_⟩
    · simp only [RotorQ.pencil, e]; exact hlow
    · simp only [RotorQ.pencil, e]; exact hhigh
  | backward =>
    refine ⟨hK, same false (hw.2 (by simp)), hpos, ?_, ?_⟩
    · simp only [RotorQ.pencil, e]; exact hlow
    · simp only [RotorQ.pencil, e]; exact hhigh
  | any =>
    have hsame : V.same = false := by
      by_contra h
      exact hw.1 (by simpa using h) rfl
    have hG := hGk hsame
    refine ⟨blocksR_sym hK hK Matrix.transpose_zero, ?_, twice_pos hpos, ?_, ?_⟩
    · change (realM (anyN V.R.M V.R.G V.R.s))ᵀ = realM (anyN V.R.M V.R.G V.R.s)
      rw [V.anyN_real]
      refine blocksR_sym (by rw [Matrix.transpose_smul, hM]) (by rw [Matrix.transpose_smul, hM]) ?_
      rw [Matrix.transpose_smul, hG, smul_neg]
    · have h := twice_mono hlow
      rw [← realM_twice] at h
      simp only [RotorQ.pencil, e]
      exact h
    · have h := twice_mono hhigh
      rw [← realM_twice (stiffQ _ _ _)] at h
      simp only [RotorQ.pencil, e]
      exact h

/-- `K x = Ω² N x`, for a rotor whose planes differ, in the two halves of `x`. -/
lemma coupled_iff {p : List ℝ} {Ω : ℝ} (x : Fin (V.R.n + V.R.n) → ℝ) :
    blocksR (V.Kr p) 0 0 (V.Kr p) *ᵥ x = Ω ^ 2 • (realM (anyN V.R.M V.R.G V.R.s) *ᵥ x) ↔
      Coupled V.Mr V.Gr (V.Kr p) Ω V.R.s (firstHalf x) (secondHalf x) := by
  have f1 : ∀ (c : ℝ) (y : Fin (V.R.n + V.R.n) → ℝ), firstHalf (c • y) = c • firstHalf y :=
    fun _ _ => rfl
  have f2 : ∀ (c : ℝ) (y : Fin (V.R.n + V.R.n) → ℝ), secondHalf (c • y) = c • secondHalf y :=
    fun _ _ => rfl
  have a1 := blocksR_first (V.Kr p) 0 0 (V.Kr p) x
  have a2 := blocksR_second (V.Kr p) 0 0 (V.Kr p) x
  have b1 := blocksR_first (((V.R.s : ℝ) * V.R.s) • V.Mr) ((V.R.s : ℝ) • V.Gr)
    (-((V.R.s : ℝ) • V.Gr)) (((V.R.s : ℝ) * V.R.s) • V.Mr) x
  have b2 := blocksR_second (((V.R.s : ℝ) * V.R.s) • V.Mr) ((V.R.s : ℝ) • V.Gr)
    (-((V.R.s : ℝ) • V.Gr)) (((V.R.s : ℝ) * V.R.s) • V.Mr) x
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.neg_mulVec]
    at a1 a2 b1 b2
  rw [V.anyN_real, Coupled, ← a1, ← a2]
  constructor
  · intro h
    constructor
    · rw [h, f1, b1]
    · rw [h, f2, b2, neg_add_eq_sub]
  · rintro ⟨h1, h2⟩
    exact halves_ext (by rw [h1, f1, b1]) (by rw [h2, f2, b2, neg_add_eq_sub])

/-- No critical value of the pair of matrices, no critical speed. -/
lemma not_critical {p : List ℝ} {w : Whirl} {f : ℝ}
    (h : ∀ x, V.bigK p w *ᵥ x = (V.unit.factor * f) ^ 2 • (realM (V.R.pencil w).N *ᵥ x) → x = 0) :
    ¬ V.Critical p w f := by
  cases w with
  | forward =>
    rintro ⟨φ, h0, hφ⟩
    refine h0 (no_circularWhirl (by norm_num) (fun x hx => h x ?_) hφ)
    change _ = _ • (realM (sameN V.R.M V.R.G V.R.s true) *ᵥ x)
    rw [sameN_real]
    exact hx
  | backward =>
    rintro ⟨φ, h0, hφ⟩
    refine h0 (no_circularWhirl (by norm_num) (fun x hx => h x ?_) hφ)
    change _ = _ • (realM (sameN V.R.M V.R.G V.R.s false) *ᵥ x)
    rw [sameN_real]
    exact hx
  | any =>
    rintro ⟨φ, h0, hφ⟩
    refine h0 (no_freeWhirl (fun a b hab => ?_) hφ)
    have h1 : firstHalf (Fin.append a b) = a := by funext i; simp [firstHalf]
    have h2 : secondHalf (Fin.append a b) = b := by
      funext i; simp [secondHalf, -Fin.natAdd_eq_addNat]
    have hx : (Fin.append a b : Fin (V.R.n + V.R.n) → ℝ) = 0 :=
      h (Fin.append a b) ((V.coupled_iff _).2 (by rw [h1, h2]; exact hab))
    rw [hx] at h1 h2
    exact ⟨h1.symm, h2.symm⟩

/-- A critical value of the pair of matrices gives a critical speed. -/
lemma critical_of {p : List ℝ} (hs : (0 : ℝ) < V.R.s) {w : Whirl} {f : ℝ} (hf : 0 < f)
    {x : Fin (V.R.pencil w).m → ℝ} (h0 : x ≠ 0)
    (h : V.bigK p w *ᵥ x = (V.unit.factor * f) ^ 2 • (realM (V.R.pencil w).N *ᵥ x)) :
    V.Critical p w f := by
  have hne : ∀ y : Fin V.R.n → ℝ, y ≠ 0 → (fun i => (y i : ℂ)) ≠ 0 := by
    intro y hy hc
    refine hy (funext fun i => ?_)
    have := congrFun hc i
    simpa using this
  cases w with
  | forward =>
    refine ⟨fun i => (x i : ℂ), hne x h0, exists_circularWhirl (by norm_num) ?_⟩
    have h' : V.Kr p *ᵥ x = _ • (realM (sameN V.R.M V.R.G V.R.s true) *ᵥ x) := h
    rw [sameN_real] at h'
    exact h'
  | backward =>
    refine ⟨fun i => (x i : ℂ), hne x h0, exists_circularWhirl (by norm_num) ?_⟩
    have h' : V.Kr p *ᵥ x = _ • (realM (sameN V.R.M V.R.G V.R.s false) *ᵥ x) := h
    rw [sameN_real] at h'
    exact h'
  | any =>
    refine ⟨fun i => ⟨firstHalf x i, secondHalf x i⟩, fun hc => h0 ?_,
      exists_freeWhirl ((V.coupled_iff x).1 h)⟩
    have hω : V.R.s * (V.unit.factor * f) ≠ 0 :=
      (mul_pos hs (mul_pos (factor_pos _) hf)).ne'
    -- The motion at two times gives the two halves of `x`.
    have t0 := congrFun hc 0
    have t1 := congrFun hc (Real.pi / 2 / (V.R.s * (V.unit.factor * f)))
    refine halves_ext (funext fun i => ?_) (funext fun i => ?_)
    · change firstHalf x i = (0 : ℝ)
      simpa [steady] using congrFun t0 i
    · change secondHalf x i = (0 : ℝ)
      have := congrFun t1 i
      simp only [steady] at this
      rw [mul_div_cancel₀ _ hω, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two] at this
      simpa using this

/-- **No critical speed in a whole range.** For a claim `clear lo hi`, no speed from `lo` to `hi`
(in the certificate's unit) is critical, for every stiffness of the supports in its range. -/
theorem clear {w : Whirl} {lo hi : ℚ} (hc : (w, SpeedClaim.clear lo hi) ∈ V.claims) {p : List ℝ}
    (hp : InRanges p V.R.ps) {f : ℝ} (h1 : (lo : ℝ) ≤ f) (h2 : f ≤ hi) : ¬ V.Critical p w f := by
  obtain ⟨hw, h⟩ := V.hC _ hc
  exact V.not_critical fun x hx => clearOk_spec (V.fits hp hw) h h1 h2 hx

/-- **None is missed.** For a claim `all ranges top`, every critical speed from 0 to `top` lies in
one of the ranges, for every stiffness of the supports in its range. -/
theorem none_missed {w : Whirl} {ranges : List (ℚ × ℚ)} {top : ℚ}
    (hc : (w, SpeedClaim.all ranges top) ∈ V.claims) {p : List ℝ} (hp : InRanges p V.R.ps)
    {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ top) (hf : V.Critical p w f) :
    ∃ r ∈ ranges, (r.1 : ℝ) < f ∧ f < r.2 := by
  obtain ⟨hw, h⟩ := V.hC _ hc
  by_contra hn
  push Not at hn
  exact V.not_critical (fun x hx => (allOk_spec (V.fits hp hw) h).1 f (by simpa using h1) h2
    (fun r hr hh => absurd hh.2 (not_lt.2 (hn r hr hh.1))) x hx) hf

/-- **Each range holds one.** For a claim `all ranges top`, each range holds a critical speed, for
every stiffness of the supports in its range. -/
theorem each_holds_one {w : Whirl} {ranges : List (ℚ × ℚ)} {top : ℚ}
    (hc : (w, SpeedClaim.all ranges top) ∈ V.claims) {p : List ℝ} (hp : InRanges p V.R.ps)
    {r : ℚ × ℚ} (hr : r ∈ ranges) :
    ∃ f : ℝ, (r.1 : ℝ) < f ∧ f < r.2 ∧ V.Critical p w f := by
  obtain ⟨hw, h⟩ := V.hC _ hc
  obtain ⟨h0, f, h1, h2, x, hx, he⟩ := (allOk_spec (V.fits hp hw) h).2 r hr
  have hf : 0 < f := h0.trans h1
  exact ⟨f, h1, h2, V.critical_of (V.facts hp).2.2.2.2.2.1 hf hx he⟩

end VerifiedCriticalSpeeds

end Englib.Cert
