/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Concrete.Interaction.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Filter.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Reinforced concrete sections: axial force and moment from a plane of strain

## Main definitions

* `Concrete.Interaction.Law`: the parabola-rectangle law of the concrete in compression,
  `σ = f_c (1 − (1 − ε/ε_c)ⁿ)` up to the strain `ε_c`, then `f_c`; no tension.
* `Law.stress`, `Law.G`, `Law.H`: the stress and the exact integrals `∫₀ˢ σ` and `∫₀ˢ t σ(t) dt`.
* `Concrete.Interaction.Section`: layers of concrete (each of one width between two depths)
  and bars of steel (elastic, then plastic at `± f_y`).
* `Section.axial`, `Section.moment`: the axial force and the moment carried for the plane of
  strain `ε(d) = ε₀ + k d` (`d` the depth), as exact numbers.

## Main statements

* `Law.integral_stress`, `Law.integral_mul_stress`: the closed forms are the integrals.
* `Section.axial_eq`, `Section.moment_eq`: **the axial force and the moment are the integrals of
  the stresses over the section** (concrete) plus the forces of the bars.

## Implementation notes

Compression and shortening are positive. The moment is about the depth `ref`; it is positive
when the top (small depths) is compressed more. Plane sections remain plane, the steel bars do
not slip, the concrete takes no tension, and the concrete displaced by the bars is not
subtracted. The numbers of the law (`f_c`, `ε_c`, `n`, the strain limits) are parameters: a code
or tests give them. **No code rule is applied here** (for example no limit on the strain of a
section in uniform compression).

## Tags

reinforced concrete, interaction diagram, strain compatibility, parabola-rectangle

## Summary

- Contents: reinforced concrete sections of layers and bars, parabola-rectangle concrete,
  elastic-plastic steel, planes of strain
- Results: **the exact axial force and moment are the integrals of the stresses over the section**
  (fundamental theorem of calculus at the law's kinks, change of variables); strains within limits
  everywhere

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Set Filter Topology

namespace Englib

namespace Concrete

namespace Interaction

namespace Law

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (L : Law K)

/-- The strain kept between `0` and `ε_c`. -/
def clampS (s : K) : K := min (max s 0) L.e

/-- The checker's `clampSQ` (over `ℚ`, in `Defs`) is `clampS`. -/
theorem clampSQ_eq (L : Law ℚ) (s : ℚ) :
    clampSQ L s = clampS L s := rfl

/-- The stress for the strain `s`: `0` in tension, `f_c (1 − (1 − s/ε_c)ⁿ)` up to `ε_c`, then
`f_c`. -/
def stress (s : K) : K := L.fc * (1 - (1 - L.clampS s / L.e) ^ L.n)

/-- The checker's `stressQ` (over `ℚ`, in `Defs`) is `stress`. -/
theorem stressQ_eq (L : Law ℚ) (s : ℚ) :
    stressQ L s = stress L s :=
  by simp only [stressQ, stress, Englib.Concrete.Interaction.Law.clampSQ_eq]

/-- `∫₀ˢ σ`. -/
def G (s : K) : K :=
  L.fc * (max s 0 - L.e * (1 - (1 - L.clampS s / L.e) ^ (L.n + 1)) / (L.n + 1))

/-- The checker's `GQ` (over `ℚ`, in `Defs`) is `G`. -/
theorem GQ_eq (L : Law ℚ) (s : ℚ) :
    GQ L s = G L s := by simp only [GQ, G, Englib.Concrete.Interaction.Law.clampSQ_eq]

/-- `∫₀ˢ t σ(t) dt`. -/
def H (s : K) : K :=
  L.fc * (max s 0 ^ 2 / 2 - L.e ^ 2 * ((1 - (1 - L.clampS s / L.e) ^ (L.n + 1)) / (L.n + 1) -
    (1 - (1 - L.clampS s / L.e) ^ (L.n + 2)) / (L.n + 2)))

/-- The checker's `HQ` (over `ℚ`, in `Defs`) is `H`. -/
theorem HQ_eq (L : Law ℚ) (s : ℚ) :
    HQ L s = H L s := by simp only [HQ, H, Englib.Concrete.Interaction.Law.clampSQ_eq]

/-- The law in another ordered field (the real numbers). -/
def map {K' : Type} (f : K → K') : Law K' := ⟨f L.fc, f L.e, L.n⟩

/-- The checker's `mapQ` (over `ℚ`, in `Defs`) is `map`. -/
theorem mapQ_eq (L : Law ℚ) {ℚ' : Type} (f : ℚ → ℚ') :
    mapQ L f = map L f := rfl

end Law

/-! ## The integrals of the law -/

noncomputable section

namespace Law

variable (L : Law ℝ)

/-- The stress on `[0, ε_c]`. -/
def sMid (s : ℝ) : ℝ := L.fc * (1 - (1 - s / L.e) ^ L.n)

/-- `G` on `[0, ε_c]`. -/
def gMid (s : ℝ) : ℝ := L.fc * (s - L.e * (1 - (1 - s / L.e) ^ (L.n + 1)) / (L.n + 1))

/-- `H` on `[0, ε_c]`. -/
def hMid (s : ℝ) : ℝ :=
  L.fc * (s ^ 2 / 2 - L.e ^ 2 * ((1 - (1 - s / L.e) ^ (L.n + 1)) / (L.n + 1) -
    (1 - (1 - s / L.e) ^ (L.n + 2)) / (L.n + 2)))

/-- On `[0, ε_c]`, the derivative of `G` is the stress. -/
theorem hasDerivAt_gMid (he : L.e ≠ 0) (s : ℝ) : HasDerivAt L.gMid (L.sMid s) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s / L.e) (-(1 / L.e)) s := by
    simpa using ((hasDerivAt_id s).div_const L.e).const_sub 1
  have h2 := (h1.pow (L.n + 1)).const_sub 1
  have h3 := ((hasDerivAt_id s).sub ((h2.const_mul L.e).div_const ((L.n : ℝ) + 1))).const_mul L.fc
  unfold gMid sMid
  convert h3 using 1
  · ext x; simp [mul_div_assoc]
  · field_simp
    push_cast
    ring

/-- On `[0, ε_c]`, the derivative of `H` is `s σ(s)`. -/
theorem hasDerivAt_hMid (he : L.e ≠ 0) (s : ℝ) : HasDerivAt L.hMid (s * L.sMid s) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s / L.e) (-(1 / L.e)) s := by
    simpa using ((hasDerivAt_id s).div_const L.e).const_sub 1
  have ha := ((h1.pow (L.n + 1)).const_sub 1).div_const ((L.n : ℝ) + 1)
  have hb := ((h1.pow (L.n + 2)).const_sub 1).div_const ((L.n : ℝ) + 2)
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
    simpa using ((hasDerivAt_id s).pow 2).div_const 2
  have h3 := (hs.sub ((ha.sub hb).const_mul (L.e ^ 2))).const_mul L.fc
  unfold hMid sMid
  convert h3 using 1
  · field_simp
    push_cast
    rw [pow_succ ((L.e - s) / L.e) L.n]
    field_simp
    ring

/-- A shortening of at most `0` is kept at `0`. -/
theorem clampS_of_le_zero {x : ℝ} (hx : x ≤ 0) (he : 0 ≤ L.e) : L.clampS x = 0 := by
  simp [clampS, max_eq_right hx, he]

/-- A strain between `0` and `ε_c` is kept as it is. -/
theorem clampS_mid {x : ℝ} (h0 : 0 ≤ x) (hxe : x ≤ L.e) : L.clampS x = x := by
  simp [clampS, max_eq_left h0, hxe]

/-- A strain of at least `ε_c` is kept at `ε_c`. -/
theorem clampS_of_ge {x : ℝ} (hxe : L.e ≤ x) (he : 0 ≤ L.e) : L.clampS x = L.e := by
  simp [clampS, max_eq_left (he.trans hxe), hxe]

/-- The stress is continuous in the strain. -/
theorem continuous_stress : Continuous L.stress := by
  unfold stress clampS; fun_prop

/-- `G` is continuous. -/
theorem continuous_G : Continuous L.G := by
  unfold G clampS; fun_prop

/-- `H` is continuous. -/
theorem continuous_H : Continuous L.H := by
  unfold H clampS; fun_prop

/-- The right derivative of `G` is the stress, everywhere (also at the kinks `0` and `ε_c`). -/
theorem hasDerivWithinAt_G (he : 0 < L.e) (hn : 1 ≤ L.n) (x : ℝ) :
    HasDerivWithinAt L.G (L.stress x) (Ioi x) x := by
  rcases lt_or_ge x 0 with hx | hx
  · have hs : L.stress x = 0 := by simp [stress, L.clampS_of_le_zero hx.le he.le]
    rw [hs]
    refine (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
      simp [G, L.clampS_of_le_zero hy.2.le he.le, max_eq_right hy.2.le]
    · simp [G, L.clampS_of_le_zero hx.le he.le, max_eq_right hx.le]
  rcases lt_or_ge x L.e with hxe | hxe
  · rw [show L.stress x = L.sMid x by simp [stress, sMid, L.clampS_mid hx hxe.le]]
    refine (L.hasDerivAt_gMid he.ne' x).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hxe] with y hy
      simp [G, gMid, L.clampS_mid (hx.trans hy.1.le) hy.2.le, max_eq_left (hx.trans hy.1.le)]
    · simp [G, gMid, L.clampS_mid hx hxe.le, max_eq_left hx]
  · have hz : (1 - L.e / L.e : ℝ) = 0 := by rw [div_self he.ne', sub_self]
    have hs : L.stress x = L.fc := by
      simp [stress, L.clampS_of_ge hxe he.le, hz, zero_pow (by omega : L.n ≠ 0)]
    rw [hs]
    have hd : HasDerivAt (fun y : ℝ => L.fc * (y - L.e / (L.n + 1))) L.fc x := by
      simpa using ((hasDerivAt_id x).sub_const (L.e / (L.n + 1))).const_mul L.fc
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : L.e ≤ y := hxe.trans (le_of_lt hy)
      simp [G, L.clampS_of_ge hy' he.le, hz, max_eq_left (he.le.trans hy')]
    · simp [G, L.clampS_of_ge hxe he.le, hz, max_eq_left (he.le.trans hxe)]

/-- The right derivative of `H` is `s σ(s)`, everywhere. -/
theorem hasDerivWithinAt_H (he : 0 < L.e) (hn : 1 ≤ L.n) (x : ℝ) :
    HasDerivWithinAt L.H (x * L.stress x) (Ioi x) x := by
  rcases lt_or_ge x 0 with hx | hx
  · have hs : x * L.stress x = 0 := by simp [stress, L.clampS_of_le_zero hx.le he.le]
    rw [hs]
    refine (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
      simp [H, L.clampS_of_le_zero hy.2.le he.le, max_eq_right hy.2.le]
    · simp [H, L.clampS_of_le_zero hx.le he.le, max_eq_right hx.le]
  rcases lt_or_ge x L.e with hxe | hxe
  · rw [show L.stress x = L.sMid x by simp [stress, sMid, L.clampS_mid hx hxe.le]]
    refine (L.hasDerivAt_hMid he.ne' x).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hxe] with y hy
      simp [H, hMid, L.clampS_mid (hx.trans hy.1.le) hy.2.le, max_eq_left (hx.trans hy.1.le)]
    · simp [H, hMid, L.clampS_mid hx hxe.le, max_eq_left hx]
  · have hz : (1 - L.e / L.e : ℝ) = 0 := by rw [div_self he.ne', sub_self]
    have hs : x * L.stress x = L.fc * x := by
      simp [stress, L.clampS_of_ge hxe he.le, hz, zero_pow (by omega : L.n ≠ 0), mul_comm]
    rw [hs]
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const 2
    have hd := (hsq.sub_const (L.e ^ 2 * (1 / ((L.n : ℝ) + 1) - 1 / ((L.n : ℝ) + 2)))).const_mul
      L.fc
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : L.e ≤ y := hxe.trans (le_of_lt hy)
      simp [H, L.clampS_of_ge hy' he.le, hz, max_eq_left (he.le.trans hy')]
    · simp [H, L.clampS_of_ge hxe he.le, hz, max_eq_left (he.le.trans hxe)]

/-- **`G` is the integral of the stress.** -/
theorem integral_stress (he : 0 < L.e) (hn : 1 ≤ L.n) (a b : ℝ) :
    ∫ s in a..b, L.stress s = L.G b - L.G a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right L.continuous_G.continuousOn
    (fun x _ => L.hasDerivWithinAt_G he hn x) (L.continuous_stress.intervalIntegrable a b)

/-- **`H` is the integral of `s σ(s)`.** -/
theorem integral_mul_stress (he : 0 < L.e) (hn : 1 ≤ L.n) (a b : ℝ) :
    ∫ s in a..b, s * L.stress s = L.H b - L.H a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right L.continuous_H.continuousOn
    (fun x _ => L.hasDerivWithinAt_H he hn x)
    ((continuous_id.mul L.continuous_stress).intervalIntegrable a b)

end Law

end

/-! ## Sections -/

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The stress of the steel for the strain `s`. -/
def Steel.stress (st : Steel K) (s : K) : K := max (-st.fy) (min st.fy (st.modulus * s))

/-- The checker's `stressQ` (over `ℚ`, in `Defs`) is `stress`. -/
theorem Steel.stressQ_eq (st : Steel ℚ) (s : ℚ) :
    Steel.stressQ st s = Steel.stress st s := rfl

/-- `∫ σ(ε₀ + k d)` over the depths of one layer (per unit width). -/
def layerN (L : Law K) (e0 k : K) (l : Layer K) : K :=
  if k = 0 then L.stress e0 * (l.bottom - l.top)
  else (L.G (e0 + k * l.bottom) - L.G (e0 + k * l.top)) / k

/-- The checker's `layerNQ` (over `ℚ`, in `Defs`) is `layerN`. -/
theorem layerNQ_eq (L : Law ℚ) (e0 k : ℚ) (l : Layer ℚ) :
    layerNQ L e0 k l = layerN L e0 k l := by
  simp only [layerNQ, layerN, Englib.Concrete.Interaction.Law.stressQ_eq,
      Englib.Concrete.Interaction.Law.GQ_eq]

/-- `∫ σ(ε₀ + k d) d` over the depths of one layer (per unit width). -/
def layerS (L : Law K) (e0 k : K) (l : Layer K) : K :=
  if k = 0 then L.stress e0 * (l.bottom ^ 2 - l.top ^ 2) / 2
  else ((L.H (e0 + k * l.bottom) - L.H (e0 + k * l.top)) -
    e0 * (L.G (e0 + k * l.bottom) - L.G (e0 + k * l.top))) / k ^ 2

/-- The checker's `layerSQ` (over `ℚ`, in `Defs`) is `layerS`. -/
theorem layerSQ_eq (L : Law ℚ) (e0 k : ℚ) (l : Layer ℚ) :
    layerSQ L e0 k l = layerS L e0 k l := by
  simp only [layerSQ, layerS, Englib.Concrete.Interaction.Law.stressQ_eq,
      Englib.Concrete.Interaction.Law.GQ_eq, Englib.Concrete.Interaction.Law.HQ_eq]

namespace Section

variable (S : Section K)

/-- **Axial force** (compression positive) for the plane of strain `ε(d) = ε₀ + k d`. -/
def axial (e0 k : K) : K :=
  (S.layers.map fun l => l.width * layerN S.law e0 k l).sum +
    (S.bars.map fun b => b.area * S.steel.stress (e0 + k * b.depth)).sum

/-- `∫ σ d` over the section (the moment about the top, depth 0). -/
def firstMoment (e0 k : K) : K :=
  (S.layers.map fun l => l.width * layerS S.law e0 k l).sum +
    (S.bars.map fun b => b.area * S.steel.stress (e0 + k * b.depth) * b.depth).sum

/-- **Moment** about the depth `ref` (positive when the top is compressed more). -/
def moment (ref e0 k : K) : K := ref * S.axial e0 k - S.firstMoment e0 k

/-- The strains are within the limits: at most `εcu` in the concrete (at the top and bottom of
each layer, hence everywhere in it), between `−εsu` and `εsu` in the bars. -/
def Admissible (e0 k εcu εsu : K) : Prop :=
  (∀ l ∈ S.layers, e0 + k * l.top ≤ εcu ∧ e0 + k * l.bottom ≤ εcu) ∧
    ∀ b ∈ S.bars, -εsu ≤ e0 + k * b.depth ∧ e0 + k * b.depth ≤ εsu

/-- The checker's `axialQ` (over `ℚ`, in `Defs`, written by hand) is `axial`. -/
theorem axialQ_eq (S : Section ℚ) (e0 k : ℚ) : S.axialQ e0 k = S.axial e0 k := by
  simp only [axialQ, axial, layerNQ_eq, Steel.stressQ_eq]

/-- The checker's `firstMomentQ` (over `ℚ`, in `Defs`, written by hand) is `firstMoment`. -/
theorem firstMomentQ_eq (S : Section ℚ) (e0 k : ℚ) :
    S.firstMomentQ e0 k = S.firstMoment e0 k := by
  simp only [firstMomentQ, firstMoment, layerSQ_eq, Steel.stressQ_eq]

/-- The checker's `momentQ` (over `ℚ`, in `Defs`, written by hand) is `moment`. -/
theorem momentQ_eq (S : Section ℚ) (ref e0 k : ℚ) : S.momentQ ref e0 k = S.moment ref e0 k := by
  simp only [momentQ, moment, axialQ_eq, firstMomentQ_eq]

/-- The checker's `AdmissibleQ` (over `ℚ`, in `Defs`) is `Admissible`. -/
theorem AdmissibleQ_eq (S : Section ℚ) (e0 k εcu εsu : ℚ) :
    AdmissibleQ S e0 k εcu εsu = Admissible S e0 k εcu εsu := rfl

instance (e0 k εcu εsu : K) : Decidable (S.Admissible e0 k εcu εsu) := by
  unfold Admissible; infer_instance

/-- **In an admissible plane, the concrete strain is at most `εcu` at every depth of every
layer.** -/
theorem strain_le {e0 k εcu εsu : K} (h : S.Admissible e0 k εcu εsu) {l : Layer K}
    (hl : l ∈ S.layers) {d : K} (h0 : l.top ≤ d) (h1 : d ≤ l.bottom) : e0 + k * d ≤ εcu := by
  obtain ⟨ht, hb⟩ := h.1 l hl
  rcases le_total 0 k with hk | hk
  · nlinarith [mul_le_mul_of_nonneg_left h1 hk]
  · nlinarith [mul_le_mul_of_nonpos_left h0 hk]

end Section

/-! ## The closed forms are the integrals -/

noncomputable section

namespace Law

variable (L : Law ℝ)

/-- **One layer, axial force**: `layerN` is `∫ σ(ε₀ + k d) dd` over its depths. -/
theorem layerN_eq (he : 0 < L.e) (hn : 1 ≤ L.n) (e0 k : ℝ) (l : Layer ℝ) :
    layerN L e0 k l = ∫ d in l.top..l.bottom, L.stress (e0 + k * d) := by
  unfold layerN
  split_ifs with hk
  · simp [hk, mul_comm]
  · have hf : (fun d => L.stress (e0 + k * d)) = fun d => L.stress (k * d + e0) := by
      funext d; rw [add_comm]
    rw [hf, intervalIntegral.integral_comp_mul_add (fun s => L.stress s) hk e0,
      L.integral_stress he hn, smul_eq_mul, add_comm (k * l.bottom), add_comm (k * l.top)]
    field_simp

/-- **One layer, moment about the top**: `layerS` is `∫ σ(ε₀ + k d) d dd` over its depths. -/
theorem layerS_eq (he : 0 < L.e) (hn : 1 ≤ L.n) (e0 k : ℝ) (l : Layer ℝ) :
    layerS L e0 k l = ∫ d in l.top..l.bottom, L.stress (e0 + k * d) * d := by
  unfold layerS
  split_ifs with hk
  · simp only [hk, zero_mul, add_zero]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · have hf : (fun d => L.stress (e0 + k * d) * d) =
        fun d => (fun s => (s * L.stress s - e0 * L.stress s) / k) (k * d + e0) := by
      funext d; field_simp; ring_nf
    have hi1 : IntervalIntegrable (fun s => s * L.stress s) MeasureTheory.volume
        (k * l.top + e0) (k * l.bottom + e0) :=
      (continuous_id.mul L.continuous_stress).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => e0 * L.stress s) MeasureTheory.volume
        (k * l.top + e0) (k * l.bottom + e0) :=
      (continuous_const.mul L.continuous_stress).intervalIntegrable _ _
    rw [hf, intervalIntegral.integral_comp_mul_add
        (fun s => (s * L.stress s - e0 * L.stress s) / k) hk e0,
      intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, L.integral_mul_stress he hn, L.integral_stress he hn,
      smul_eq_mul, add_comm (k * l.bottom), add_comm (k * l.top)]
    field_simp

end Law

end

/-! ## From exact numbers to real numbers -/

namespace Law

variable (L : Law ℚ)

/-- The kept strain, from exact to real numbers. -/
theorem cast_clampS (q : ℚ) : ((L.clampS q : ℚ) : ℝ) = (L.map (↑)).clampS (q : ℝ) := by
  simp [clampS, map]

/-- The stress, from exact to real numbers. -/
theorem cast_stress (q : ℚ) : ((L.stress q : ℚ) : ℝ) = (L.map (↑)).stress (q : ℝ) := by
  simp only [stress, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_div,
    cast_clampS]
  rfl

/-- `G`, from exact to real numbers. -/
theorem cast_G (q : ℚ) : ((L.G q : ℚ) : ℝ) = (L.map (↑)).G (q : ℝ) := by
  simp only [G, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_div,
    Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_natCast, cast_clampS]
  rfl

/-- `H`, from exact to real numbers. -/
theorem cast_H (q : ℚ) : ((L.H q : ℚ) : ℝ) = (L.map (↑)).H (q : ℝ) := by
  simp only [H, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_div,
    Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, cast_clampS]
  rfl

end Law

/-- A layer in real numbers. -/
def Layer.cast (l : Layer ℚ) : Layer ℝ := ⟨l.top, l.bottom, l.width⟩

/-- `layerN`, from exact to real numbers. -/
theorem cast_layerN (L : Law ℚ) (e0 k : ℚ) (l : Layer ℚ) :
    ((layerN L e0 k l : ℚ) : ℝ) = layerN (L.map (↑)) (e0 : ℝ) k l.cast := by
  unfold layerN
  by_cases hk : k = 0
  · simp [hk, L.cast_stress, Layer.cast]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp [hk, hk', L.cast_G, Layer.cast]

/-- `layerS`, from exact to real numbers. -/
theorem cast_layerS (L : Law ℚ) (e0 k : ℚ) (l : Layer ℚ) :
    ((layerS L e0 k l : ℚ) : ℝ) = layerS (L.map (↑)) (e0 : ℝ) k l.cast := by
  unfold layerS
  by_cases hk : k = 0
  · simp [hk, L.cast_stress, Layer.cast]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp [hk, hk', L.cast_G, L.cast_H, Layer.cast]

namespace Section

variable (S : Section ℚ)

/-- **The axial force is the integral of the concrete stresses over the section plus the forces
of the bars.** -/
theorem axial_eq (he : 0 < S.law.e) (hn : 1 ≤ S.law.n) (e0 k : ℚ) :
    ((S.axial e0 k : ℚ) : ℝ) =
      (S.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom, (S.law.map (↑)).stress (e0 + k * d)).sum +
      (S.bars.map fun b => ((b.area * S.steel.stress (e0 + k * b.depth) : ℚ) : ℝ)).sum := by
  have he' : (0 : ℝ) < (S.law.map (↑)).e := by simpa [Law.map] using he
  unfold axial
  rw [Rat.cast_add, Rat.cast_list_sum, Rat.cast_list_sum, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, Rat.cast_mul, cast_layerN]
  rw [Law.layerN_eq _ he' hn]
  rfl

/-- **The moment about `ref` is the integral of the concrete stresses times their lever arm
`ref − d`, plus the moments of the bars.** -/
theorem moment_eq (he : 0 < S.law.e) (hn : 1 ≤ S.law.n) (ref e0 k : ℚ) :
    ((S.moment ref e0 k : ℚ) : ℝ) =
      (S.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom, (S.law.map (↑)).stress (e0 + k * d) * (ref - d)).sum +
      (S.bars.map fun b =>
        ((b.area * S.steel.stress (e0 + k * b.depth) * (ref - b.depth) : ℚ) : ℝ)).sum := by
  have he' : (0 : ℝ) < (S.law.map (↑)).e := by simpa [Law.map] using he
  have lin : ∀ {α : Type} (xs : List α) (f g : α → ℝ),
      (xs.map fun x => (ref : ℝ) * f x - g x).sum = ref * (xs.map f).sum - (xs.map g).sum := by
    intro α xs f g
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hl : ∀ l : Layer ℚ, (l.width : ℝ) *
      ∫ d in (l.top : ℝ)..l.bottom, (S.law.map (↑)).stress (e0 + k * d) * (ref - d) =
      ref * ((l.width * layerN S.law e0 k l : ℚ) : ℝ) -
        ((l.width * layerS S.law e0 k l : ℚ) : ℝ) := by
    intro l
    have c := (S.law.map ((↑) : ℚ → ℝ)).continuous_stress
    have h1 : IntervalIntegrable (fun d : ℝ => (S.law.map (↑)).stress (e0 + k * d) * ref)
        MeasureTheory.volume (l.top : ℝ) l.bottom :=
      ((c.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        continuous_const).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun d : ℝ => (S.law.map (↑)).stress (e0 + k * d) * d)
        MeasureTheory.volume (l.top : ℝ) l.bottom :=
      ((c.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        continuous_id).intervalIntegrable _ _
    simp only [Rat.cast_mul, cast_layerN, cast_layerS, Law.layerN_eq _ he' hn,
      Law.layerS_eq _ he' hn, mul_sub, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_mul_const]
    simp only [Layer.cast]
    ring
  rw [List.map_congr_left fun l _ => hl l, lin]
  have hb : ∀ b : Bar ℚ, ((b.area * S.steel.stress (e0 + k * b.depth) * (ref - b.depth) : ℚ) : ℝ)
      = ref * ((b.area * S.steel.stress (e0 + k * b.depth) : ℚ) : ℝ) -
        ((b.area * S.steel.stress (e0 + k * b.depth) * b.depth : ℚ) : ℝ) := by
    intro b; push_cast; ring
  rw [List.map_congr_left fun b _ => hb b, lin]
  unfold moment axial firstMoment
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_list_sum, List.map_map,
    Function.comp_def]
  ring

end Section

end Interaction

end Concrete

end Englib
