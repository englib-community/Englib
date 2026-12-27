/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Vibration.Response
public import Englib.Mechanical.Vibration.Response
public import Englib.Cert.Core.Modes.Meaning
public import Englib.Core.Elementary.Trig

/-!
# Vibrations within limits over a band of frequencies: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrequencyResponse.within`: **at every frequency of the band and for every value of
  the uncertain parts, each load has exactly one steady motion, and every output stays within its
  limit at all times**.
* `Cert.VerifiedFrequencyResponse.possible`: every such machine is a possible one (positive mass, no
  negative stiffness, a damping that gives no energy).
* `Cert.VerifiedFrequencyResponse.settles`: any other motion under the same load differs from the
  steady one by a free vibration whose energy never grows.
-/

@[expose] public section

open Matrix

namespace Englib.Cert

open Englib.Run Englib.Cert Response

/-- The number of rad/s in one unit of frequency. -/
noncomputable def FreqUnit.factor : FreqUnit → ℝ
  | rad => 1
  | hertz => 2 * Real.pi
  | rpm => 2 * Real.pi / 60

lemma FreqUnit.factorLo_le (u : FreqUnit) : ((u.factorLo : ℚ) : ℝ) ≤ u.factor := by
  have := TrigBounds.piLo_lt
  cases u <;> simp only [factorLo, factor] <;> push_cast <;> linarith

lemma FreqUnit.le_factorHi (u : FreqUnit) : u.factor ≤ ((u.factorHi : ℚ) : ℝ) := by
  have := TrigBounds.lt_piHi
  cases u <;> simp only [factorHi, factor] <;> push_cast <;> linarith

/-- **Limits at every frequency of the band.** For every frequency `f` from `lo` to `hi` (in the
certificate's unit) and all uncertain values `p` in their ranges, each load has exactly one steady
motion `x(t) = Re (z e^{iωt})`, and along it every output stays within its limit at every time
(`Response.System.Good`). No frequency is sampled. -/
theorem VerifiedFrequencyResponse.within (V : VerifiedFrequencyResponse) {f : ℝ}
    (h1 : (V.lo : ℝ) ≤ f) (h2 : f ≤ V.hi) {p : List ℝ} (hp : InRanges p V.ps) :
    V.S.Good (V.S.at p) (V.unit.factor * f) := by
  have h0 : (0 : ℝ) ≤ V.lo := by exact_mod_cast V.hBand.1
  have a : ((V.om.lo : ℚ) : ℝ) ≤ V.unit.factorLo * V.lo := by exact_mod_cast V.hOm.1
  have b : (V.unit.factorHi : ℝ) * V.hi ≤ ((V.om.hi : ℚ) : ℝ) := by exact_mod_cast V.hOm.2
  have l0 : (0 : ℝ) ≤ V.unit.factorLo := by
    cases V.unit <;> simp only [FreqUnit.factorLo, TrigBounds.piLo] <;> norm_num
  have l1 := V.unit.factorLo_le
  have l2 := V.unit.le_factorHi
  refine V.covered.good V.hZ ?_ ?_ hp
  · exact a.trans (mul_le_mul l1 h1 h0 (l0.trans l1))
  · exact (mul_le_mul l2 h2 (h0.trans h1) (l0.trans (l1.trans l2))).trans b

/-! ### Possible machines -/

variable {n : ℕ}

/-- **A possible machine**: symmetric mass and stiffness, a positive mass for every motion, no
negative stiffness, and a damping that never gives energy to a motion. -/
structure PossibleMachine (V : LinearVibration (Fin n) ℝ) : Prop where
  /-- The mass matrix is symmetric. -/
  symM : V.Mᵀ = V.M
  /-- The stiffness matrix is symmetric. -/
  symK : V.Kᵀ = V.K
  /-- Every motion has a positive kinetic energy. -/
  posM : ∀ w, w ≠ 0 → 0 < quadForm V.M w
  /-- No displacement has a negative strain energy. -/
  posK : ∀ w, 0 ≤ quadForm V.K w
  /-- Damping takes energy out, or none. -/
  posC : ∀ w, 0 ≤ quadForm V.C w

/-- Sum over the uncertain values of their values times `g`. -/
noncomputable def partSum (g : Part n → ℝ) : List (Part n) → List ℝ → ℝ
  | B :: Bs, x :: xs => x * g B + partSum g Bs xs
  | _, _ => 0

lemma partSum_le {g : Part n → ℝ} : ∀ {Bs : List (Part n)} {xs ys : List ℝ}, (∀ B ∈ Bs, 0 ≤ g B) →
    List.Forall₂ (· ≤ ·) xs ys → partSum g Bs xs ≤ partSum g Bs ys
  | [], xs, ys, _, _ => by cases xs <;> cases ys <;> simp [partSum]
  | _ :: _, _, _, _, .nil => by simp [partSum]
  | B :: Bs, _, _, hg, .cons h hs => by
    simp only [partSum]
    exact add_le_add (mul_le_mul_of_nonneg_right h (hg B List.mem_cons_self))
      (partSum_le (fun B' h' => hg B' (List.mem_cons_of_mem _ h')) hs)

lemma quadForm_add_smul (A B : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (w : Fin n → ℝ) :
    quadForm (A + x • B) w = quadForm A w + x * quadForm B w := by
  simp [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add]

lemma quad_machine (w : Fin n → ℝ) : ∀ (V : LinearVibration (Fin n) ℝ) (Bs : List (Part n))
    (p : List ℝ),
    quadForm (machine V Bs p).M w = quadForm V.M w + partSum (fun B => quadForm B.real.M w) Bs p ∧
    quadForm (machine V Bs p).C w = quadForm V.C w + partSum (fun B => quadForm B.real.C w) Bs p ∧
    quadForm (machine V Bs p).K w = quadForm V.K w + partSum (fun B => quadForm B.real.K w) Bs p
  | V, [], p => by cases p <;> simp [machine, partSum]
  | V, B :: Bs, [] => by simp [machine, partSum]
  | V, B :: Bs, x :: xs => by
    obtain ⟨h1, h2, h3⟩ := quad_machine w
      ⟨V.M + x • B.real.M, V.C + x • B.real.C, V.K + x • B.real.K⟩ Bs xs
    rw [machine, h1, h2, h3]
    simp only [quadForm_add_smul, partSum]
    refine ⟨?_, ?_, ?_⟩ <;> ring

lemma sym_machine : ∀ (V : LinearVibration (Fin n) ℝ) (Bs : List (Part n)) (p : List ℝ),
    (∀ B ∈ Bs, B.real.Mᵀ = B.real.M ∧ B.real.Kᵀ = B.real.K) →
    ((machine V Bs p).Mᵀ - (machine V Bs p).M = V.Mᵀ - V.M ∧
      (machine V Bs p).Kᵀ - (machine V Bs p).K = V.Kᵀ - V.K)
  | V, [], p, _ => by cases p <;> simp [machine]
  | V, B :: Bs, [], _ => by simp [machine]
  | V, B :: Bs, x :: xs, h => by
    obtain ⟨h1, h2⟩ := sym_machine ⟨V.M + x • B.real.M, V.C + x • B.real.C, V.K + x • B.real.K⟩
      Bs xs fun B' h' => h B' (List.mem_cons_of_mem _ h')
    obtain ⟨b1, b2⟩ := h B List.mem_cons_self
    rw [machine, h1, h2]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, b1, b2, add_sub_add_right_eq_sub,
      and_self]

/-- A matrix of fractions, with real entries. -/
noncomputable def realM (A : Fin n → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

lemma sym_of_symOk {A : Fin n → Fin n → ℚ} (h : symOk A = true) : (realM A)ᵀ = realM A := by
  have h' := MatQ.same_iff.1 (of_decide_eq_true h)
  ext i j
  have := congrFun (congrFun h' i) j
  simp only [MatQ.transpose] at this
  simp only [Matrix.transpose_apply, realM, this]

lemma nonneg_of_psdOk {A : Fin n → Fin n → ℚ} (h : psdOk A = true) (w : Fin n → ℝ) :
    0 ≤ quadForm (realM A) w := by
  have h' := MatQ.psdCert_iff.1 (of_decide_eq_true h)
  exact (h'.map_rat (K := ℝ)).nonneg w

lemma nonneg_of_twiceSym {A : Fin n → Fin n → ℚ} (h : psdOk (twiceSym A) = true) (w : Fin n → ℝ) :
    0 ≤ quadForm (realM A) w := by
  have h' := nonneg_of_psdOk h w
  have e : realM (twiceSym A) = realM A + (1 : ℝ) • (realM A)ᵀ := by
    ext i j
    simp [twiceSym, realM]
  rw [e, quadForm_add_smul] at h'
  have t : quadForm (realM A)ᵀ w = quadForm (realM A) w := by
    rw [quadForm, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, quadForm]
  rw [t] at h'
  linarith

/-- **Every machine of the ranges is a possible one.** -/
theorem VerifiedFrequencyResponse.possible (V : VerifiedFrequencyResponse) {p : List ℝ}
    (hp : InRanges p V.ps) : PossibleMachine (V.S.at p) := by
  have hb := V.hBase
  simp only [baseOk, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨s1, s2⟩, m⟩, c⟩, k⟩ := hb
  have hA := combine_real V.S.base V.S.parts (V.ps.map (·.lo))
  set lows := (V.ps.map (·.lo)).map fun x : ℚ => (x : ℝ) with hl
  have hle : List.Forall₂ (· ≤ ·) lows p := by
    rw [hl, List.map_map, List.forall₂_map_left_iff]
    exact (List.Forall₂.flip hp).imp fun _ _ h => h.1
  have hB : ∀ B ∈ V.S.parts, (B.real.Mᵀ = B.real.M ∧ B.real.Kᵀ = B.real.K) ∧
      (∀ w, 0 ≤ quadForm B.real.M w) ∧ (∀ w, 0 ≤ quadForm B.real.C w) ∧
        ∀ w, 0 ≤ quadForm B.real.K w := by
    intro B h
    have := V.hParts B h
    simp only [partOk, Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := this
    exact ⟨⟨sym_of_symOk p1, sym_of_symOk p2⟩, nonneg_of_psdOk p3, nonneg_of_twiceSym p4,
      nonneg_of_psdOk p5⟩
  have hS := fun q => sym_machine V.S.base.real V.S.parts q fun B h => (hB B h).1
  have sM := sym_of_symOk s1
  have sK := sym_of_symOk s2
  change (Part.real _).Mᵀ = (Part.real _).M at sM
  change (Part.real _).Kᵀ = (Part.real _).K at sK
  rw [hA] at sM sK
  have q := fun w q' => quad_machine w V.S.base.real V.S.parts q'
  have mono := fun (g : Part V.n → ℝ) (hg : ∀ B ∈ V.S.parts, 0 ≤ g B) => partSum_le hg hle
  refine ⟨?_, ?_, fun w hw => ?_, fun w => ?_, fun w => ?_⟩
  · have := (hS p).1.trans (hS lows).1.symm
    rw [sM, sub_self] at this
    exact sub_eq_zero.1 this
  · have := (hS p).2.trans (hS lows).2.symm
    rw [sK, sub_self] at this
    exact sub_eq_zero.1 this
  · have h0 : 0 < quadForm (Part.real (V.S.base.combine V.S.parts (V.ps.map (·.lo)))).M w :=
      posDef_of_ldlOk m w hw
    rw [hA, (q w lows).1] at h0
    have := mono (fun B => quadForm B.real.M w) fun B h => (hB B h).2.1 w
    change 0 < quadForm (machine _ _ _).M w
    rw [(q w p).1]
    linarith
  · have h0 : 0 ≤ quadForm (Part.real (V.S.base.combine V.S.parts (V.ps.map (·.lo)))).K w :=
      nonneg_of_psdOk k w
    rw [hA, (q w lows).2.2] at h0
    have := mono (fun B => quadForm B.real.K w) fun B h => (hB B h).2.2.2 w
    change 0 ≤ quadForm (machine _ _ _).K w
    rw [(q w p).2.2]
    linarith
  · have h0 : 0 ≤ quadForm (Part.real (V.S.base.combine V.S.parts (V.ps.map (·.lo)))).C w :=
      nonneg_of_twiceSym c w
    rw [hA, (q w lows).2.1] at h0
    have := mono (fun B => quadForm B.real.C w) fun B h => (hB B h).2.2.1 w
    change 0 ≤ quadForm (machine _ _ _).C w
    rw [(q w p).2.1]
    linarith

/-- **Any other motion comes no further from the steady one**: under the same load, the difference
of two motions of the machine is a free vibration, and its energy never grows. -/
theorem VerifiedFrequencyResponse.settles (V : VerifiedFrequencyResponse) {p : List ℝ}
    (hp : InRanges p V.ps) {f : ℝ → Fin V.n → ℝ} {x v a x' v' a' : ℝ → Fin V.n → ℝ}
    (h : Moves (V.S.at p) f x v a) (h' : Moves (V.S.at p) f x' v' a') :
    Antitone fun t => (V.S.at p).energy (x' t - x t) (v' t - v t) :=
  h.energy_sub (V.possible hp).symM (V.possible hp).symK (V.possible hp).posC h'

end Englib.Cert
