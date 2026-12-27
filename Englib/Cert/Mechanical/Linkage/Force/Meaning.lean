/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Linkage.Force
public import Englib.Cert.Mechanical.Linkage.Meaning
public import Englib.Cert.Mechanical.Vibration.Response.Meaning
public import Englib.Mechanical.Linkage.Force

/-!
# Forces in a planar linkage: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main definitions

* `Cert.VerifiedLinkageForces.at`: the situation of the mechanism at a moment.
* `Cert.VerifiedLinkageForces.Moves`: the situation is that of the real motion: velocities and
  accelerations are derivatives in time.
* `Cert.VerifiedLinkageForces.InSector`: the crank is in a sector of the loads.

## Main statements

* `Cert.VerifiedLinkageForces.forces`: **at every moment and for every speed of the range, the
  equations of Newton and Euler have exactly one solution, and it keeps every limit.**
* `Cert.VerifiedLinkageForces.exists_sector`: at every moment the crank is in a sector.
-/

@[expose] public section

open Real Set

namespace Englib.Cert

open Englib.Run Englib.Cert Linkage

namespace VerifiedLinkageForces

variable (W : VerifiedLinkageForces)

/-- The situation at the time `t`, when the crank turns at the constant speed `ω` and the joints
follow `X`: the angle `ω t`, and the velocities and accelerations of the joints per radian. -/
noncomputable def «at» (X : ℝ → Fin W.V.n → ℝ) (ω t : ℝ) : Situation W.V.n :=
  situation W.V.S (ω * t) (X (ω * t))

/-- **The velocities and accelerations are derivatives in time**: along the motion `X`, with the
crank at the angle `ω t`,

* every point coordinate `f` has the velocity `ω · vel f`, and this velocity has the derivative
  `ω² · acc f`;
* for every body with a turning vector `d` of constant length `L`, the angular velocity
  `ω (d × d′) / L²` has the derivative `ω² (d × d″) / L²`, and `d` turns with it:
  `d′ = angular velocity · (d turned by 90°)`. -/
structure Moves (X : ℝ → Fin W.V.n → ℝ) (ω : ℝ) : Prop where
  /-- Velocities of coordinates. -/
  vel : ∀ (f : Form W.V.n) (t : ℝ),
    HasDerivAt (fun t => (W.at X ω t).pos f) (ω * (W.at X ω t).vel f) t
  /-- Accelerations of coordinates. -/
  acc : ∀ (f : Form W.V.n) (t : ℝ),
    HasDerivAt (fun t => ω * (W.at X ω t).vel f) (ω ^ 2 * (W.at X ω t).acc f) t
  /-- Angular accelerations. -/
  turn : ∀ i dx dy L, (W.M.bodies i).turn = .rod dx dy L → ∀ t : ℝ,
    HasDerivAt (fun t => ω * (((W.at X ω t).pos dx * (W.at X ω t).vel dy -
      (W.at X ω t).pos dy * (W.at X ω t).vel dx) / (L * L)))
      (ω ^ 2 * (W.M.bodies i).turn.accR (W.at X ω t)) t
  /-- The vector of a body has a constant length and turns with its angular velocity. -/
  rigid : ∀ i dx dy L, (W.M.bodies i).turn = .rod dx dy L → ∀ t : ℝ, (0 : ℝ) < L ∧
    (W.at X ω t).pos dx ^ 2 + (W.at X ω t).pos dy ^ 2 = (L : ℝ) ^ 2 ∧
    (W.at X ω t).vel dx = -(((W.at X ω t).pos dx * (W.at X ω t).vel dy -
      (W.at X ω t).pos dy * (W.at X ω t).vel dx) / (L * L)) * (W.at X ω t).pos dy ∧
    (W.at X ω t).vel dy = (((W.at X ω t).pos dx * (W.at X ω t).vel dy -
      (W.at X ω t).pos dy * (W.at X ω t).vel dx) / (L * L)) * (W.at X ω t).pos dx

/-- The crank, at the angle `θ`, is in the sector `σ`, at `φ` degrees after whole turns. -/
def InSector (σ : Sector W.V.n) (θ φ : ℝ) : Prop :=
  σ ∈ W.M.sectors ∧ (∃ z : ℤ, φ = θ * 180 / π - 360 * z) ∧ (σ.lo : ℝ) ≤ φ ∧ φ ≤ σ.hi

lemma sectors_facts {n : ℕ} : ∀ {l : List (Sector n)} {lo : ℚ}, sectorsOk lo l = true →
    (∀ σ ∈ l, lo ≤ σ.lo ∧ σ.lo < σ.hi ∧ σ.hi ≤ 360) ∧ lo ≤ 360 ∧
      ∀ φ : ℝ, (lo : ℝ) ≤ φ → φ < 360 → ∃ σ ∈ l, (σ.lo : ℝ) ≤ φ ∧ φ ≤ σ.hi
  | [], lo, h => by
    simp only [sectorsOk, decide_eq_true_eq] at h
    subst h
    refine ⟨by simp, le_rfl, fun φ h1 h2 => ?_⟩
    push_cast at h1
    linarith
  | σ :: rest, lo, h => by
    simp only [sectorsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2, i3⟩ := sectors_facts h3
    refine ⟨fun τ hτ => ?_, by linarith, fun φ hφ hφ' => ?_⟩
    · rcases List.mem_cons.1 hτ with rfl | hτ
      · exact ⟨h1.ge, h2, i2⟩
      · obtain ⟨j1, j2, j3⟩ := i1 τ hτ
        exact ⟨by linarith, j2, j3⟩
    · rcases le_total φ σ.hi with h | h
      · exact ⟨σ, List.mem_cons_self, by rw [h1]; exact hφ, h⟩
      · obtain ⟨τ, hτ, hr⟩ := i3 φ h hφ'
        exact ⟨τ, List.mem_cons_of_mem _ hτ, hr⟩

/-- **At every angle the crank is in a sector of the loads.** -/
theorem exists_sector (θ : ℝ) : ∃ σ φ, W.InSector σ θ φ := by
  have hp : (0 : ℝ) < 360 := by norm_num
  have h1 := toIcoMod_mem_Ico hp 0 (θ * 180 / π)
  have h2 := toIcoMod_add_toIcoDiv_zsmul hp 0 (θ * 180 / π)
  rw [zsmul_eq_mul] at h2
  obtain ⟨-, -, h3⟩ := sectors_facts W.hSectors
  obtain ⟨σ, hσ, h4, h5⟩ := h3 _ (by simpa using h1.1) (by simpa using h1.2)
  exact ⟨σ, _, hσ, ⟨toIcoDiv hp 0 (θ * 180 / π), by linarith⟩, h4, h5⟩

/-- `vectorOk`: the vector has the length `L` whenever the loops close. -/
lemma vectorOk_spec {n : ℕ} {S : System n} {dx dy : Form n} {L : ℚ}
    (h : vectorOk S dx dy L = true) {θ : ℝ} {x : Fin n → ℝ} (hx : S.Closes θ x) :
    dx.eval (cos θ) (sin θ) x ^ 2 + dy.eval (cos θ) (sin θ) x ^ 2 = (L : ℝ) ^ 2 := by
  have key : ∀ (x' y' : Form n) (k : Fin n), (match S.m k with
      | .dot X₁ Y₁ X₂ Y₂ => sameForm X₁ x' && sameForm Y₁ y' && sameForm X₂ x' && sameForm Y₂ y'
      | .lin _ => false) = true → S.v k = L ^ 2 →
      x'.eval (cos θ) (sin θ) x ^ 2 + y'.eval (cos θ) (sin θ) x ^ 2 = (L : ℝ) ^ 2 := by
    intro x' y' k h hv
    have hk : (S.m k).value (cos θ) (sin θ) x = ((S.v k : ℚ) : ℝ) := hx k
    revert h
    split
    · next X₁ Y₁ X₂ Y₂ he =>
      intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
      rw [he, sameForm_spec a, sameForm_spec b, sameForm_spec c, sameForm_spec d, hv] at hk
      simp only [Measure.value] at hk
      push_cast at hk
      linarith
    · simp
  simp only [vectorOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨k, -, hv, h | h⟩ := h
  · exact key _ _ k h hv
  · have := key _ _ k h hv
    rw [eval_addMul, eval_addMul] at this
    simp only [Form.eval] at this ⊢
    simp at this ⊢
    linarith

/-- The speed in rad/s lies between the checker's bounds. -/
lemma speed_bounds {f : ℝ} (h1 : (W.lo : ℝ) ≤ f) (h2 : f ≤ W.hi) :
    (W.ω₀ : ℝ) ≤ W.unit.factor * f ∧ W.unit.factor * f ≤ W.ω₁ := by
  have h0 : (0 : ℝ) < W.lo := by exact_mod_cast W.hSpeed.1
  have a : (W.ω₀ : ℝ) ≤ W.unit.factorLo * W.lo := by exact_mod_cast W.hOmega.2.1
  have b : (W.unit.factorHi : ℝ) * W.hi ≤ W.ω₁ := by exact_mod_cast W.hOmega.2.2.1
  have l0 : (0 : ℝ) ≤ W.unit.factorLo := by
    cases W.unit <;> simp only [FreqUnit.factorLo, TrigBounds.piLo] <;> norm_num
  have l1 := W.unit.factorLo_le
  have l2 := W.unit.le_factorHi
  exact ⟨a.trans (mul_le_mul l1 h1 h0.le (l0.trans l1)),
    (mul_le_mul l2 h2 (h0.le.trans h1) (l0.trans (l1.trans l2))).trans b⟩

/-- The motion of `VerifiedLinkage.repeats` has its velocities and accelerations. -/
lemma moves_of {X : ℝ → Fin W.V.n → ℝ} (hc : Continuous X) (hg : ∀ θ, W.V.Good θ (X θ)) (ω : ℝ) :
    W.Moves X ω := by
  have hX : ∀ θ, HasDerivAt X (W.V.S.speed θ (X θ)) θ := fun θ =>
    hasDerivAt_joints hc.continuousAt (Filter.Eventually.of_forall fun η => (hg η).1) (hg θ).2.1
  have hV : ∀ θ, HasDerivAt (fun η => W.V.S.speed η (X η)) (W.V.S.accel θ (X θ)) θ := fun θ =>
    hasDerivAt_speed hc.continuousAt (Filter.Eventually.of_forall fun η => (hg η).1)
      (Filter.Eventually.of_forall fun η => (hg η).2.1)
  have hθ : ∀ t, HasDerivAt (fun t : ℝ => ω * t) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  have vel : ∀ (f : Form W.V.n) (t : ℝ),
      HasDerivAt (fun t => (W.at X ω t).pos f) (ω * (W.at X ω t).vel f) t := fun f t => by
    have := (f.hasDerivAt (hX (ω * t))).scomp t (hθ t)
    exact this
  have acc : ∀ (f : Form W.V.n) (t : ℝ),
      HasDerivAt (fun t => (W.at X ω t).vel f) (ω * (W.at X ω t).acc f) t := fun f t => by
    have := (f.hasDerivAt_lin (V := fun η => W.V.S.speed η (X η)) (hV (ω * t))).scomp t (hθ t)
    exact this
  -- The turning vector has a constant length.
  have len : ∀ i dx dy L, (W.M.bodies i).turn = .rod dx dy L → ∀ t : ℝ, (0 : ℝ) < L ∧
      (W.at X ω t).pos dx ^ 2 + (W.at X ω t).pos dy ^ 2 = (L : ℝ) ^ 2 ∧
      (W.at X ω t).pos dx * (W.at X ω t).vel dx + (W.at X ω t).pos dy * (W.at X ω t).vel dy =
        0 := by
    intro i dx dy L hi
    have hb := W.hBodies i
    simp only [bodyOk, hi, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨-, hL, hlen⟩ := hb
    have sq : ∀ θ : ℝ, dx.eval (cos θ) (sin θ) (X θ) ^ 2 + dy.eval (cos θ) (sin θ) (X θ) ^ 2 =
        (L : ℝ) ^ 2 := by
      exact fun θ => vectorOk_spec hlen (hg θ).1
    refine fun t => ⟨by exact_mod_cast hL, sq (ω * t), ?_⟩
    have d1 := ((dx.hasDerivAt (hX (ω * t))).pow 2).add ((dy.hasDerivAt (hX (ω * t))).pow 2)
    have d2 : HasDerivAt (fun θ => dx.eval (cos θ) (sin θ) (X θ) ^ 2 +
        dy.eval (cos θ) (sin θ) (X θ) ^ 2) 0 (ω * t) := by
      simp only [sq]
      exact hasDerivAt_const _ _
    have e := d1.unique d2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at e
    have e' : dx.eval (cos (ω * t)) (sin (ω * t)) (X (ω * t)) *
        dx.lin (-sin (ω * t)) (cos (ω * t)) (W.V.S.speed (ω * t) (X (ω * t))) +
        dy.eval (cos (ω * t)) (sin (ω * t)) (X (ω * t)) *
          dy.lin (-sin (ω * t)) (cos (ω * t)) (W.V.S.speed (ω * t) (X (ω * t))) = 0 := by linarith
    exact e'
  refine ⟨vel, fun f t => ?_, fun i dx dy L hi t => ?_, fun i dx dy L hi t => ?_⟩
  · refine ((acc f t).const_mul ω).congr_deriv ?_
    ring
  · obtain ⟨hL, -, -⟩ := len i dx dy L hi t
    have h1 := ((((vel dx t).mul (acc dy t)).sub ((vel dy t).mul (acc dx t))).div_const
      ((L : ℝ) * L)).const_mul ω
    refine h1.congr_deriv ?_
    rw [hi]
    simp only [Turn.accR]
    ring
  · obtain ⟨hL, h1, h2⟩ := len i dx dy L hi t
    refine ⟨hL, h1, ?_, ?_⟩
    · field_simp
      linear_combination (-(W.at X ω t).vel dx) * h1 + (W.at X ω t).pos dx * h2
    · field_simp
      linear_combination (-(W.at X ω t).vel dy) * h1 + (W.at X ω t).pos dy * h2

/-- **Forces at every moment.** There is a motion `X` of the joints, for all angles of the crank,
continuous and with period `2π`, with closed loops, no singular position and every limit of the
mechanism kept, that starts near the given position. For every speed `f` from `lo` to `hi` (in the
certificate's unit), with `ω = factor · f` in rad/s and the crank at the angle `ω t`:

* the velocities and accelerations of all points and bodies are derivatives in time (`Moves`);
* at every time `t`, for each sector of the loads in which the crank is, there is exactly one set of
  pin forces, guide reactions and motor torque that obeys the equations of Newton and Euler for
  every body (`Linkage.Machine.Balance`), and it keeps every limit (`Linkage.ForceLimit.Holds`). -/
theorem forces : ∃ X : ℝ → Fin W.V.n → ℝ, Continuous X ∧ (∀ θ, X (θ + 2 * π) = X θ) ∧
    (∀ θ, W.V.Good θ (X θ)) ∧
    (∃ α : ℝ, (W.V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ W.V.from_ * π / 180 ∧
      ∀ i, |X α i - W.V.start i| ≤ W.V.within) ∧
    ∀ f : ℝ, (W.lo : ℝ) ≤ f → f ≤ W.hi → W.Moves X (W.unit.factor * f) ∧
      ∀ t σ φ, W.InSector σ (W.unit.factor * f * t) φ →
        W.M.Bears W.Ls (W.at X (W.unit.factor * f) t) σ.loads φ (W.unit.factor * f) := by
  obtain ⟨hk, h1, h2⟩ := W.V.range_facts
  have h := W.V.hRange
  simp only [rangeOk, Bool.and_eq_true, W.hFull, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨X, hc, hper, hg, hs, -⟩ :=
    exists_periodic W.V.S.real_nominal hk W.V.hChain h.2.1 h.2.2
  have hgood : ∀ θ, W.V.Good θ (X θ) := fun θ =>
    W.V.good_of W.V.S.real_nominal (hg θ).1 (hg θ).2.1 (hg θ).2.2
  refine ⟨X, hc, hper, hgood, ⟨_, h2, h1, W.V.start_near hs⟩, fun f hf1 hf2 =>
    ⟨W.moves_of hc hgood _, fun t σ φ hφ => ?_⟩⟩
  obtain ⟨hω₀, hω₁⟩ := W.speed_bounds hf1 hf2
  set ω := W.unit.factor * f
  obtain ⟨hσ, ⟨z, hz⟩, hlo, hhi⟩ := hφ
  -- One turn that holds the angle.
  set α := W.V.p.first W.V.k with hα
  have hp : (0 : ℝ) < 2 * π := by positivity
  set θ := toIcoMod hp α (ω * t) with hθ
  have hθI : θ ∈ Ico α (α + 2 * π) := toIcoMod_mem_Ico hp α _
  have hshift : ω * t = θ + toIcoDiv hp α (ω * t) * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul hp α (ω * t)
    rw [zsmul_eq_mul] at this
    exact this.symm
  set m := toIcoDiv hp α (ω * t)
  have hXθ : X (ω * t) = X θ := by
    have hper' : Function.Periodic X (2 * π) := hper
    rw [hshift]
    exact (hper'.int_mul m) θ
  have hcos : cos (ω * t) = cos θ := by rw [hshift]; exact cos_add_int_mul_two_pi _ _
  have hsin : sin (ω * t) = sin θ := by rw [hshift]; exact sin_add_int_mul_two_pi _ _
  -- The end of the chain is one turn after its start.
  obtain ⟨m', hm', -, hang, -⟩ :=
    joins_spec (chain_moving W.V.S.real_nominal hk W.V.hChain).2.1 h.2.1
  have hend : chainEnd W.V.k W.V.p W.V.qs = α + 2 * π := by
    have h22 := h.2.2
    rw [← hm'] at h22
    rw [chainEnd, ← hang, Nat.add_assoc, h22, hα]
    simp only [Piece.first, angle]
    push_cast
    ring
  have hgp : W.V.p.Good W.V.S := by
    have hch := W.V.hChain
    cases hq : W.V.qs with
    | nil =>
      rw [hq] at hch
      simp only [chainOk, Piece.ok, Bool.and_eq_true] at hch
      exact Piece.good_of_tubeOk hch.1
    | cons r rs =>
      rw [hq] at hch
      simp only [chainOk, Piece.ok, Bool.and_eq_true] at hch
      exact Piece.good_of_tubeOk hch.1.1.1
  have hstart : Tube.Near W.V.p.wR (W.V.p.centre (-(W.V.p.h : ℝ))) W.V.p.R (X α) := fun i =>
    (hs i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hgp).le
      (by simpa [Piece.wR] using (hgp.w_pos i).le))
  obtain ⟨e, he, hfit, hge, hin, hnear⟩ := chain_near hk W.V.hChain hc.continuousOn
    (fun θ _ => (hg θ).1) hstart θ (by rw [hend]; exact ⟨hθI.1, hθI.2.le⟩)
  -- The sector, seen from the turn that holds the angle.
  have hπ := pi_pos
  have hdeg : ω * t * 180 / π = θ * 180 / π + 360 * m := by
    rw [hshift]; field_simp; ring
  have hφe : φ = θ * 180 / π - 360 * ((z - m : ℤ) : ℝ) := by
    rw [hz, hdeg]; push_cast; ring
  obtain ⟨hsec, -, -⟩ := sectors_facts W.hSectors
  obtain ⟨s1, -, s3⟩ := hsec σ hσ
  have hzm : z - m = -1 ∨ z - m = 0 ∨ z - m = 1 := by
    have d1 : (0 : ℝ) ≤ φ := le_trans (by exact_mod_cast s1) hlo
    have d2 : φ ≤ 360 := hhi.trans (by exact_mod_cast s3)
    have f0 : (0 : ℝ) ≤ W.V.from_ := by exact_mod_cast W.V.hSome.2.1
    have f1 : (W.V.from_ : ℝ) < 360 := by
      have := W.hFrom
      exact_mod_cast this
    have g1 : (W.V.from_ : ℝ) - 1 ≤ θ * 180 / π := by
      have : (W.V.from_ - startSlack) * π / 180 ≤ θ := h2.trans hθI.1
      simp only [startSlack, Rat.cast_one] at this
      rw [le_div_iff₀ hπ]
      linarith
    have g2 : θ * 180 / π < W.V.from_ + 360 := by
      have : θ < W.V.from_ * π / 180 + 2 * π := hθI.2.trans_le (by linarith)
      rw [div_lt_iff₀ hπ]
      linarith
    have b1 : (((z - m : ℤ)) : ℝ) < 2 := by rw [hφe] at d1; linarith
    have b2 : (-2 : ℝ) < ((z - m : ℤ) : ℝ) := by rw [hφe] at d2; linarith
    have b1' : z - m < 2 := by exact_mod_cast b1
    have b2' : -2 < z - m := by exact_mod_cast b2
    omega
  obtain ⟨hoff, -⟩ := off_spec hfit hin
  obtain ⟨o1, o2⟩ := abs_le.1 hoff
  have key := (W.covered e he).spec W.hOmega.1 W.hOmega.2.2.2 W.hLimits hge hfit hin
    (by push_cast; exact o1) o2 hnear (hg θ).2.1 hω₀ hω₁ hσ hzm
    (by rw [← hφe]; exact hlo) (by rw [← hφe]; exact hhi)
  rw [← hφe] at key
  -- The situation is the same after whole turns.
  have hjac : W.V.S.jac (ω * t) (X (ω * t)) = W.V.S.jac θ (X θ) := by
    simp only [System.jac, hcos, hsin, hXθ]
  have hsp : W.V.S.speed (ω * t) (X (ω * t)) = W.V.S.speed θ (X θ) := by
    rw [System.speed, System.speed, hjac]
    simp only [hcos, hsin, hXθ]
  have hac : W.V.S.accel (ω * t) (X (ω * t)) = W.V.S.accel θ (X θ) := by
    rw [System.accel, System.accel, hjac, hsp]
    simp only [hcos, hsin, hXθ]
  refine (Machine.bears_congr (r := W.at X ω t) (r' := situation W.V.S θ (X θ)) ?_ ?_ ?_).2 key
  · funext g
    simp only [Situation.pos, VerifiedLinkageForces.at, situation, hcos, hsin, hXθ]
  · funext g
    simp only [Situation.vel, VerifiedLinkageForces.at, situation, hcos, hsin, hsp]
  · funext g
    simp only [Situation.acc, VerifiedLinkageForces.at, situation, hcos, hsin, hac]

end VerifiedLinkageForces

end Englib.Cert
