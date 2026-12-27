/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Contact.Friction.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Rigid bodies in contact with dry friction

Rigid bodies touch each other, or the ground, on flat patches: a point, a segment, or a convex
polygon given by its corners. Each patch can push but not pull, and its friction follows Coulomb's
law: the part of the force along the surface is at most `μ` times the part along the normal. The
question of statics is whether contact forces exist that keep every body in balance under given
loads: a ladder against a wall, a part in a fixture, a stack of blocks, an arch without mortar.

## Main definitions

* `DryContact.Cone`: the friction cone, with real numbers and the exact (round) cone.
* `DryContact.Opens`: a relative velocity that opens a contact at least `μ` times as fast as it
  slides along it.
* `DryContact.CanHold`: **finitely many contact forces, anywhere on the patches and inside the
  cones, balance the loads** on every body, forces and moments.
* `DryContact.ForceClosure`: contact forces exist for every load on one body.

## Main statements

* `DryContact.coneQ_iff`, `DryContact.opensQ_iff`: the checker's conditions, exact with rational
  data and with normals of any length, are the friction cone and its dual. No polygon
  replaces the cone.
* `DryContact.canHold_of_balance`: forces that pass the check show `CanHold`.
* `DryContact.CanHold.mono`: **more friction never hurts**: the loads that can be held for `μ` can
  be held for every greater coefficient.
* `DryContact.canHold_sum`: **the loads that can be held form a convex cone**: when each load
  case can be held, so can every sum of them with factors that are not negative, so every load in
  the polytope with these corners.
* `DryContact.not_canHold_of_escape`: **a virtual motion that opens every contact at least `μ`
  times as fast as it slides, and on which the loads do positive work, shows that no contact forces
  balance the loads**, for `μ` and for every smaller coefficient.
* `DryContact.canHold_iff_corners`: forces at the corners of the patches are enough.
* `DryContact.not_canHold_beyond`: when a load factor can be held and a greater one cannot, no
  factor beyond that one can.
* `DryContact.forceClosure_of_units`: force closure from the unit loads alone.

## Implementation notes

`CanHold` is a statement about the existence of forces. **When it is false, the bodies cannot be
at rest under the loads**: at rest, every body is in balance by definition. **When it is true, the
bodies can be at rest, but it is not proved that they stay so.** The forces between rigid bodies
are not determined by statics alone: a block between two walls is in balance if the walls
squeeze it, and falls if they do not, and nothing in the data tells which one happens. Coulomb's
friction is not an associated flow rule (a sliding contact does not open), so the static theorem of
plasticity does not apply to it; see [Várkonyi and Or][varkonyi2016lyapunov] for an equilibrium
that is not stable, and [Haas-Heger and Ciocarlie][haasheger2020accurate] for grasps.

The virtual motion of `not_canHold_of_escape` is a proof, not a prediction: the bodies need not
move that way.

The normal of a patch is a rational vector of any length above 0, so no square root is needed. The
patch is flat, with one coefficient; a curved contact is given as several patches. A line of
contact forces or a pressure is represented by finitely many point forces.

## Tags

Coulomb friction, dry friction, contact, friction cone, force closure, grasp, fixture, masonry,
ladder, wedge, self-locking, rigid body

## Summary

- Contents: rigid bodies in contact with dry friction, in the plane and in space
- Results: **contact forces exist for every load in a polytope and every greater friction
  coefficient**, or **no contact forces exist** (a virtual motion proves it); force closure

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

open Matrix

namespace Englib

namespace DryContact

/-- A vector of real numbers. -/
abbrev V := Fin 3 → ℝ

/-- The real vector of a rational one. -/
def Vec.real (a : Vec) : V := ![(a.x : ℝ), (a.y : ℝ), (a.z : ℝ)]

/-- Length of a vector. -/
noncomputable def len (a : V) : ℝ := √(a ⬝ᵥ a)

/-- The part of `F` along the unit normal `N / |N|`. -/
noncomputable def normalPart (N F : V) : ℝ := (F ⬝ᵥ N) / len N

/-- The part of `F` along the surface: `F` minus its projection on the normal. -/
noncomputable def alongPart (N F : V) : V := F - ((F ⬝ᵥ N) / (N ⬝ᵥ N)) • N

/-- **Coulomb's friction cone**: the force presses on the surface (`0 ≤` its normal part) and its
part along the surface is at most `μ` times its normal part. -/
def Cone (N : V) (μ : ℝ) (F : V) : Prop :=
  0 ≤ normalPart N F ∧ len (alongPart N F) ≤ μ * normalPart N F

/-- The relative velocity `v` opens the contact at least `μ` times as fast as it slides. This is a
condition for a proof, not a description of how a contact slides. -/
def Opens (N : V) (μ : ℝ) (v : V) : Prop :=
  0 ≤ normalPart N v ∧ μ * len (alongPart N v) ≤ normalPart N v

section Vectors

theorem dot3 (a b : V) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The rational dot product is the real one. -/
theorem Vec.real_dot (a b : Vec) : ((a.dot b : ℚ) : ℝ) = a.real ⬝ᵥ b.real := by
  rw [dot3]; simp [Vec.real, Vec.dot]

theorem Vec.real_add (a b : Vec) : (a.add b).real = a.real + b.real := by
  funext k; fin_cases k <;> simp [Vec.real, Vec.add]

theorem Vec.real_sub (a b : Vec) : (a.sub b).real = a.real - b.real := by
  funext k; fin_cases k <;> simp [Vec.real, Vec.sub]

theorem Vec.real_cross (a b : Vec) : (a.cross b).real = a.real ⨯₃ b.real := by
  funext k; fin_cases k <;> simp [Vec.real, Vec.cross, cross_apply]

@[simp] theorem Vec.real_zero : Vec.zero.real = 0 := by
  funext k; fin_cases k <;> simp [Vec.real, Vec.zero]

theorem self_nonneg (a : V) : 0 ≤ a ⬝ᵥ a := by
  rw [dot3]; nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

theorem len_nonneg (a : V) : 0 ≤ len a := Real.sqrt_nonneg _

theorem len_mul_self (a : V) : len a * len a = a ⬝ᵥ a := Real.mul_self_sqrt (self_nonneg a)

theorem len_smul {t : ℝ} (ht : 0 ≤ t) (a : V) : len (t • a) = t * len a := by
  have : (t • a) ⬝ᵥ (t • a) = t ^ 2 * (a ⬝ᵥ a) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [len, this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, len]

/-- Cauchy's inequality, on the side used here. -/
theorem neg_len_mul_le (a b : V) : -(len a * len b) ≤ a ⬝ᵥ b := by
  have h : (a ⬝ᵥ b) ^ 2 ≤ (len a * len b) ^ 2 := by
    have : (len a * len b) ^ 2 = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
      rw [← len_mul_self a, ← len_mul_self b]; ring
    rw [this, dot3, dot3, dot3]
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  exact (abs_le_of_sq_le_sq' h (mul_nonneg (len_nonneg a) (len_nonneg b))).1

theorem alongPart_dot {N : V} (hN : 0 < N ⬝ᵥ N) (F : V) :
    alongPart N F ⬝ᵥ alongPart N F = F ⬝ᵥ F - (F ⬝ᵥ N) ^ 2 / (N ⬝ᵥ N) := by
  have h : N ⬝ᵥ F = F ⬝ᵥ N := dotProduct_comm _ _
  simp only [alongPart, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h]
  field_simp
  ring

/-- A dot product from the normal parts and the parts along the surface. -/
theorem dot_eq_parts {N : V} (hN : 0 < N ⬝ᵥ N) (F v : V) :
    F ⬝ᵥ v = normalPart N F * normalPart N v + alongPart N F ⬝ᵥ alongPart N v := by
  have h : N ⬝ᵥ v = v ⬝ᵥ N := dotProduct_comm _ _
  have e : normalPart N F * normalPart N v = (F ⬝ᵥ N) * (v ⬝ᵥ N) / (N ⬝ᵥ N) := by
    rw [normalPart, normalPart, div_mul_div_comm, len_mul_self]
  rw [e]
  simp only [alongPart, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h]
  field_simp
  ring

end Vectors

section Cones

variable {N F v : V} {μ μ' : ℝ}

/-- **A force in the cone does work that is not negative on a relative velocity that opens the
contact at least `μ` times as fast as it slides.** -/
theorem Cone.work_nonneg (hN : 0 < N ⬝ᵥ N) (hF : Cone N μ F) (hv : Opens N μ v) :
    0 ≤ F ⬝ᵥ v := by
  rw [dot_eq_parts hN]
  have h1 := neg_len_mul_le (alongPart N F) (alongPart N v)
  have h2 := mul_le_mul_of_nonneg_right hF.2 (len_nonneg (alongPart N v))
  have h3 := mul_le_mul_of_nonneg_left hv.2 hF.1
  nlinarith

/-- A greater friction coefficient has a wider cone. -/
theorem Cone.mono (h : μ ≤ μ') (hF : Cone N μ F) : Cone N μ' F :=
  ⟨hF.1, hF.2.trans (mul_le_mul_of_nonneg_right h hF.1)⟩

/-- A force in the cone stays there when it is multiplied by a factor that is not negative. -/
theorem Cone.smul {t : ℝ} (ht : 0 ≤ t) (hF : Cone N μ F) : Cone N μ (t • F) := by
  have e1 : normalPart N (t • F) = t * normalPart N F := by
    simp only [normalPart, smul_dotProduct, smul_eq_mul]; ring
  have e2 : alongPart N (t • F) = t • alongPart N F := by
    simp only [alongPart, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul]
    congr 2; ring
  refine ⟨by rw [e1]; exact mul_nonneg ht hF.1, ?_⟩
  rw [e1, e2, len_smul ht]
  nlinarith [mul_le_mul_of_nonneg_left hF.2 ht]

theorem normalPart_nonneg_iff (hN : 0 < N ⬝ᵥ N) : 0 ≤ normalPart N F ↔ 0 ≤ F ⬝ᵥ N := by
  rw [normalPart, le_div_iff₀ (show 0 < len N from Real.sqrt_pos.mpr hN), zero_mul]

theorem normalPart_sq : normalPart N F ^ 2 = (F ⬝ᵥ N) ^ 2 / (N ⬝ᵥ N) := by
  rw [normalPart, div_pow, sq (len N), len_mul_self]

/-- **The checker's cone is the friction cone**, exactly, whatever the length of the normal. -/
theorem coneQ_iff {N F : Vec} {mu : ℚ} (hN : 0 < N.dot N) (hmu : 0 ≤ mu) :
    ConeQ N mu F ↔ Cone N.real mu F.real := by
  have hN' : 0 < N.real ⬝ᵥ N.real := by rw [← Vec.real_dot]; exact_mod_cast hN
  have hm : (0 : ℝ) ≤ mu := by exact_mod_cast hmu
  have c1 : (0 ≤ F.dot N) ↔ 0 ≤ F.real ⬝ᵥ N.real := by
    rw [← Vec.real_dot]; exact Rat.cast_nonneg.symm
  have c2 : (N.dot N * F.dot F ≤ (1 + mu * mu) * (F.dot N * F.dot N)) ↔
      (N.real ⬝ᵥ N.real) * (F.real ⬝ᵥ F.real) ≤
        (1 + (mu : ℝ) * mu) * ((F.real ⬝ᵥ N.real) * (F.real ⬝ᵥ N.real)) := by
    simp only [← Vec.real_dot]; exact_mod_cast Iff.rfl
  rw [ConeQ, Cone, normalPart_nonneg_iff hN', c1, c2]
  refine and_congr_right fun h0 => ?_
  have h0' : 0 ≤ normalPart N.real F.real := (normalPart_nonneg_iff hN').2 h0
  rw [← sq_le_sq₀ (len_nonneg _) (mul_nonneg hm h0'), sq (len _), len_mul_self,
    alongPart_dot hN', mul_pow, normalPart_sq, sub_le_iff_le_add, ← mul_div_assoc, ← add_div,
    le_div_iff₀ hN']
  constructor <;> intro h <;> linarith

/-- **The checker's dual cone**: opening at least `μ` times as fast as sliding, exactly. -/
theorem opensQ_iff {N v : Vec} {mu : ℚ} (hN : 0 < N.dot N) (hmu : 0 ≤ mu) :
    OpensQ N mu v ↔ Opens N.real mu v.real := by
  have hN' : 0 < N.real ⬝ᵥ N.real := by rw [← Vec.real_dot]; exact_mod_cast hN
  have hm : (0 : ℝ) ≤ mu := by exact_mod_cast hmu
  have c1 : (0 ≤ v.dot N) ↔ 0 ≤ v.real ⬝ᵥ N.real := by
    rw [← Vec.real_dot]; exact Rat.cast_nonneg.symm
  have c2 : (mu * mu * (N.dot N * v.dot v) ≤ (1 + mu * mu) * (v.dot N * v.dot N)) ↔
      (mu : ℝ) * mu * ((N.real ⬝ᵥ N.real) * (v.real ⬝ᵥ v.real)) ≤
        (1 + (mu : ℝ) * mu) * ((v.real ⬝ᵥ N.real) * (v.real ⬝ᵥ N.real)) := by
    simp only [← Vec.real_dot]; exact_mod_cast Iff.rfl
  rw [OpensQ, Opens, normalPart_nonneg_iff hN', c1, c2]
  refine and_congr_right fun h0 => ?_
  have h0' : 0 ≤ normalPart N.real v.real := (normalPart_nonneg_iff hN').2 h0
  rw [← sq_le_sq₀ (mul_nonneg hm (len_nonneg _)) h0', mul_pow, sq (len _), len_mul_self,
    alongPart_dot hN', normalPart_sq, le_div_iff₀ hN']
  have e : (mu : ℝ) ^ 2 * (v.real ⬝ᵥ v.real - (v.real ⬝ᵥ N.real) ^ 2 / (N.real ⬝ᵥ N.real)) *
      (N.real ⬝ᵥ N.real) = (mu : ℝ) ^ 2 * ((v.real ⬝ᵥ v.real) * (N.real ⬝ᵥ N.real) -
        (v.real ⬝ᵥ N.real) ^ 2) := by
    field_simp
  rw [e]
  constructor <;> intro h <;> nlinarith

end Cones

/-- A force and a moment about the origin (or a velocity and a rotation rate), real. -/
abbrev RPair := V × V

/-- The real form of a rational pair. -/
def Pair.real (w : Pair) : RPair := (w.force.real, w.moment.real)

/-- Power of a force and moment on a motion. -/
def power (w m : RPair) : ℝ := w.1 ⬝ᵥ m.1 + w.2 ⬝ᵥ m.2

/-- Force and moment about the origin of the force `F` at the point `x`. -/
def atPoint (x F : V) : RPair := (F, x ⨯₃ F)

/-- Velocity `u + ω × x` of the point `x` of a body with motion `(u, ω)`. -/
def velocity (m : RPair) (x : V) : V := m.1 + m.2 ⨯₃ x

variable {n k : ℕ}

/-- The points where the two sides of a patch touch: the convex hull of its corners. -/
def Patch.region (p : Patch n) : Set V := convexHull ℝ {x | ∃ c ∈ p.corners, x = c.real}

/-- `1` on the patch's `body`, `-1` on its `other` side, `0` on every other body. -/
def Patch.side (p : Patch n) (i : Fin n) : ℝ :=
  (if i = p.body then 1 else 0) - if some i = p.other then 1 else 0

/-- A contact force: its patch, its point, and the force on the patch's `body`. -/
abbrev Push' (k : ℕ) := Fin k × V × V

/-- Force and moment about the origin that the contact forces `S` give to body `i`: the force on
the `body` of each patch, the opposite one on its `other` side. -/
def contactTotal (P : Fin k → Patch n) (S : List (Push' k)) (i : Fin n) : RPair :=
  (S.map fun s => (P s.1).side i • atPoint s.2.1 s.2.2).sum

/-- A contact force is admissible for the coefficients `μ`: it acts inside its patch, and lies in
the friction cone. -/
def Admissible (P : Fin k → Patch n) (μ : Fin k → ℝ) (s : Push' k) : Prop :=
  s.2.1 ∈ (P s.1).region ∧ Cone (P s.1).normal.real (μ s.1) s.2.2

/-- **Contact forces can hold the loads `L`** (force and moment about the origin on each body):
finitely many contact forces, inside the patches and the friction cones, balance the loads on
every body. It says that such forces exist, not that they are the ones that act. -/
def CanHold (P : Fin k → Patch n) (μ : Fin k → ℝ) (L : Fin n → RPair) : Prop :=
  ∃ S : List (Push' k), (∀ s ∈ S, Admissible P μ s) ∧ ∀ i, L i + contactTotal P S i = 0

section CanHold

variable {P : Fin k → Patch n} {μ μ' : Fin k → ℝ} {L L' : Fin n → RPair}

/-- **More friction never hurts**: what can be held with the coefficients `μ` can be held with
greater ones. -/
theorem CanHold.mono (h : ∀ j, μ j ≤ μ' j) (hL : CanHold P μ L) : CanHold P μ' L := by
  obtain ⟨S, hS, hb⟩ := hL
  exact ⟨S, fun s hs => ⟨(hS s hs).1, (hS s hs).2.mono (h _)⟩, hb⟩

theorem canHold_zero : CanHold P μ fun _ => 0 := ⟨[], by simp, by simp [contactTotal]⟩

/-- Two loads that can be held can be held together. -/
theorem CanHold.add (h : CanHold P μ L) (h' : CanHold P μ L') :
    CanHold P μ fun i => L i + L' i := by
  obtain ⟨S, hS, hb⟩ := h
  obtain ⟨S', hS', hb'⟩ := h'
  refine ⟨S ++ S', fun s hs => ?_, fun i => ?_⟩
  · rcases List.mem_append.1 hs with h | h
    exacts [hS s h, hS' s h]
  · have e : contactTotal P (S ++ S') i = contactTotal P S i + contactTotal P S' i := by
      simp [contactTotal]
    rw [e]
    calc L i + L' i + (contactTotal P S i + contactTotal P S' i)
        = (L i + contactTotal P S i) + (L' i + contactTotal P S' i) := by abel
      _ = 0 := by rw [hb i, hb' i, add_zero]

theorem atPoint_smul (t : ℝ) (x F : V) : atPoint x (t • F) = t • atPoint x F := by
  simp [atPoint, Prod.smul_mk]

/-- A load that can be held can be held when it is multiplied by a factor that is not negative. -/
theorem CanHold.smul {t : ℝ} (ht : 0 ≤ t) (h : CanHold P μ L) :
    CanHold P μ fun i => t • L i := by
  obtain ⟨S, hS, hb⟩ := h
  refine ⟨S.map fun s => (s.1, s.2.1, t • s.2.2), fun s hs => ?_, fun i => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact ⟨(hS r hr).1, (hS r hr).2.smul ht⟩
  · have e : contactTotal P (S.map fun s => (s.1, s.2.1, t • s.2.2)) i =
        t • contactTotal P S i := by
      simp only [contactTotal, List.map_map, List.smul_sum]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp, atPoint_smul, smul_comm t]
    rw [e, ← smul_add, hb i, smul_zero]

/-- **The loads that can be held form a convex cone**: when every load case `L c` can be held, so
can every sum `∑ t_c L_c` with factors `t_c ≥ 0`, in particular every load in the polytope with
these corners (`∑ t_c = 1`), and every load case multiplied by any factor that is not negative. -/
theorem canHold_sum {ι : Type*} (s : Finset ι) {L : ι → Fin n → RPair} {t : ι → ℝ}
    (h : ∀ c ∈ s, CanHold P μ (L c)) (ht : ∀ c ∈ s, 0 ≤ t c) :
    CanHold P μ fun i => ∑ c ∈ s, t c • L c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using canHold_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).smul (ht a (Finset.mem_insert_self a s))).add
      (ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
        fun c hc => ht c (Finset.mem_insert_of_mem hc))

/-- **Beyond a load factor that cannot be held, none can**: if `D + a L` can be held and `D + b L`
cannot, with `a < b`, then `D + c L` cannot for any `c ≥ b`. -/
theorem not_canHold_beyond {D : Fin n → RPair} {a b c : ℝ}
    (ha : CanHold P μ fun i => D i + a • L i) (hb : ¬CanHold P μ fun i => D i + b • L i)
    (hab : a < b) (hbc : b ≤ c) : ¬CanHold P μ fun i => D i + c • L i := by
  intro hc
  apply hb
  have hac : 0 < c - a := by linarith
  have h := (ha.smul (div_nonneg (sub_nonneg.2 hbc) hac.le)).add
    (hc.smul (div_nonneg (sub_nonneg.2 hab.le) hac.le))
  convert h using 2 with i
  have e1 : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp; ring
  have e2 : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by field_simp; ring
  calc D i + b • L i = ((c - b) / (c - a) + (b - a) / (c - a)) • D i +
        ((c - b) / (c - a) * a + (b - a) / (c - a) * c) • L i := by rw [e1, e2, one_smul]
    _ = _ := by simp only [smul_add, add_smul, mul_smul]; abel

end CanHold

section VirtualWork

/-- The power of a contact force on a motion, from the velocity of its point. -/
theorem power_atPoint (x F : V) (m : RPair) : power (atPoint x F) m = F ⬝ᵥ velocity m x := by
  simp only [power, atPoint, velocity, dot3, cross_apply, Pi.add_apply]
  simp
  ring

/-- Velocity of the `body` side of a patch relative to its `other` side at `x`. -/
def rel (m : Fin n → RPair) (p : Patch n) (x : V) : V :=
  velocity (m p.body) x - p.other.elim 0 fun o => velocity (m o) x

theorem sum_side_power (p : Patch n) (m : Fin n → RPair) (x F : V) :
    ∑ i, power (p.side i • atPoint x F) (m i) = F ⬝ᵥ rel m p x := by
  have e : ∀ i, power (p.side i • atPoint x F) (m i) =
      p.side i * (F ⬝ᵥ velocity (m i) x) := fun i => by
    rw [← power_atPoint]
    simp only [power, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Patch.side, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, rel, dotProduct_sub]
  congr 1
  cases h : p.other with
  | none => simp
  | some o => simp

/-- Work of the contact forces on a motion: each force on the relative velocity of its point. -/
theorem sum_contact_power (P : Fin k → Patch n) (m : Fin n → RPair) (S : List (Push' k)) :
    ∑ i, power (contactTotal P S i) (m i) =
      (S.map fun s => s.2.2 ⬝ᵥ rel m (P s.1) s.2.1).sum := by
  induction S with
  | nil => simp [contactTotal, power]
  | cons s S ih =>
    have e : ∀ i, power (contactTotal P (s :: S) i) (m i) =
        power ((P s.1).side i • atPoint s.2.1 s.2.2) (m i) +
          power (contactTotal P S i) (m i) := fun i => by
      simp only [contactTotal, List.map_cons, List.sum_cons, power, Prod.fst_add, Prod.snd_add,
        add_dotProduct]
      ring
    simp only [e, Finset.sum_add_distrib, ih, sum_side_power, List.map_cons, List.sum_cons]

/-- The velocity of a point is affine in the point. -/
theorem rel_combo (m : Fin n → RPair) (p : Patch n) (x y : V) {a b : ℝ} (h : a + b = 1) :
    rel m p (a • x + b • y) = a • rel m p x + b • rel m p y := by
  have hv : ∀ w : RPair, velocity w (a • x + b • y) = a • velocity w x + b • velocity w y :=
    fun w => by
      simp only [velocity, map_add, map_smul, smul_add]
      have : w.1 = a • w.1 + b • w.1 := by rw [← add_smul, h, one_smul]
      nth_rewrite 1 [this]
      abel
  simp only [rel, hv]
  cases p.other with
  | none => simp
  | some o => simp only [Option.elim, smul_sub]; abel

/-- **No contact forces balance the loads when a virtual motion escapes**: if at every corner of
every patch the relative velocity opens the contact at least `μ` times as fast as it slides, and the
loads do positive work, then no finite set of forces anywhere on the patches and in the friction
cones balances the loads. The motion is a proof device: the bodies need not move so. -/
theorem not_canHold_of_escape {P : Fin k → Patch n} {μ : Fin k → ℝ} {L : Fin n → RPair}
    (hN : ∀ j, 0 < (P j).normal.real ⬝ᵥ (P j).normal.real) (m : Fin n → RPair)
    (hm : ∀ j, ∀ c ∈ (P j).corners, Opens (P j).normal.real (μ j) (rel m (P j) c.real))
    (hL : 0 < ∑ i, power (L i) (m i)) : ¬CanHold P μ L := by
  rintro ⟨S, hS, hb⟩
  have h0 : ∑ i, power (L i) (m i) + ∑ i, power (contactTotal P S i) (m i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hb i
    have e : power (L i) (m i) + power (contactTotal P S i) (m i) =
        power (L i + contactTotal P S i) (m i) := by
      simp only [power, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
    rw [e, h]; simp [power]
  rw [sum_contact_power] at h0
  have hw : 0 ≤ (S.map fun s => s.2.2 ⬝ᵥ rel m (P s.1) s.2.1).sum := by
    refine List.sum_nonneg fun w hw => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hx, hF⟩ := hS s hs
    have hsub : (P s.1).region ⊆ {x | 0 ≤ s.2.2 ⬝ᵥ rel m (P s.1) x} := by
      refine convexHull_min ?_ ?_
      · rintro x ⟨c, hc, rfl⟩
        exact hF.work_nonneg (hN s.1) (hm s.1 c hc)
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [rel_combo m _ x y hab, dotProduct_add, dotProduct_smul, dotProduct_smul]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact hsub hx
  linarith

end VirtualWork

section Corners

/-- A force at a corner of its patch. -/
def AtCorner (P : Fin k → Patch n) (s : Push' k) : Prop :=
  ∃ c ∈ (P s.1).corners, s.2.1 = c.real

/-- **Forces at the corners of the patches are enough**: contact forces anywhere on the patches
balance the loads if and only if contact forces at their corners do. -/
theorem canHold_iff_corners {P : Fin k → Patch n} {μ : Fin k → ℝ} {L : Fin n → RPair} :
    CanHold P μ L ↔ ∃ S : List (Push' k), (∀ s ∈ S, Admissible P μ s ∧ AtCorner P s) ∧
      ∀ i, L i + contactTotal P S i = 0 := by
  constructor
  · rintro ⟨S, hS, hb⟩
    suffices h : ∀ S : List (Push' k), (∀ s ∈ S, Admissible P μ s) → ∃ S' : List (Push' k),
        (∀ s ∈ S', Admissible P μ s ∧ AtCorner P s) ∧
          ∀ i, contactTotal P S' i = contactTotal P S i by
      obtain ⟨S', h1, h2⟩ := h S hS
      exact ⟨S', h1, fun i => by rw [h2 i, hb i]⟩
    intro S hS
    induction S with
    | nil => exact ⟨[], by simp, fun _ => rfl⟩
    | cons s S ih =>
      obtain ⟨S', h1, h2⟩ := ih fun r hr => hS r (List.mem_cons_of_mem _ hr)
      obtain ⟨hx, hF⟩ := hS s List.mem_cons_self
      obtain ⟨ι, t, w, z, hw0, hw1, hz, hc⟩ := (convexHull_eq (R := ℝ) _).subset hx
      refine ⟨(t.toList.map fun a => (s.1, z a, w a • s.2.2)) ++ S', fun r hr => ?_, fun i => ?_⟩
      · rcases List.mem_append.1 hr with h | h
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
          have ha' := Finset.mem_toList.1 ha
          exact ⟨⟨subset_convexHull ℝ _ (hz a ha'), hF.smul (hw0 a ha')⟩, hz a ha'⟩
        · exact h1 r h
      · have hz' : ∑ a ∈ t, w a • z a = s.2.1 := by
          rw [← hc, Finset.centerMass_eq_of_sum_1 _ _ hw1]
        have key : ∑ a ∈ t, atPoint (z a) (w a • s.2.2) = atPoint s.2.1 s.2.2 := by
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_sum, atPoint, ← Finset.sum_smul, hw1, one_smul]
          · simp only [Prod.snd_sum, atPoint, map_smul]
            rw [← hz', map_sum, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun a _ => by rw [map_smul, LinearMap.smul_apply]
        have e : contactTotal P (t.toList.map fun a => (s.1, z a, w a • s.2.2)) i =
            (P s.1).side i • atPoint s.2.1 s.2.2 := by
          rw [← key, Finset.smul_sum, contactTotal, List.map_map, ← Finset.sum_map_toList]
          rfl
        simp only [contactTotal, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at h2 e ⊢
        rw [h2 i, e]
  · rintro ⟨S, hS, hb⟩
    exact ⟨S, fun s hs => (hS s hs).1, hb⟩

end Corners

section Loads

/-- The total load on each body, real. -/
noncomputable def loadTotal (loads : List (Load n)) (i : Fin n) : RPair :=
  (loads.map fun l => if i = l.body then l.pair.real else 0).sum

theorem Pair.real_add (a b : Pair) : (a.add b).real = a.real + b.real := by
  simp [Pair.real, Pair.add, Vec.real_add]

theorem Pair.real_sub (a b : Pair) : (a.sub b).real = a.real - b.real := by
  simp [Pair.real, Pair.sub, Vec.real_sub]

@[simp] theorem Pair.real_zero : Pair.zero.real = 0 := by simp [Pair.real, Pair.zero]

theorem Pair.real_ofForce (x F : Vec) : (Pair.ofForce x F).real = atPoint x.real F.real := by
  simp [Pair.real, Pair.ofForce, atPoint, Vec.real_cross]

/-- Entry `i` of an array of totals. -/
def entryAt (t : Array Pair) (i : ℕ) : RPair := ((t[i]?).getD Pair.zero).real

theorem entryAt_modify (t : Array Pair) (b i : ℕ) (f : Pair → Pair) (d : RPair) (hb : b < t.size)
    (hf : ∀ w, (f w).real = w.real + d) :
    entryAt (t.modify b f) i = entryAt t i + if i = b then d else 0 := by
  unfold entryAt
  rw [Array.getElem?_modify]
  by_cases h : b = i
  · subst h; simp [hb, hf]
  · simp [h, Ne.symm h]

theorem foldl_addLoad (loads : List (Load n)) (t : Array Pair) (ht : t.size = n) (i : Fin n) :
    (loads.foldl addLoad t).size = n ∧
      entryAt (loads.foldl addLoad t) i = entryAt t i + loadTotal loads i := by
  induction loads generalizing t with
  | nil => simp [ht, loadTotal]
  | cons l loads ih =>
    have hs : (addLoad t l).size = n := by simp [addLoad, ht]
    obtain ⟨h1, h2⟩ := ih (addLoad t l) hs
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, addLoad, entryAt_modify t l.body i _ l.pair.real (by
      rw [ht]; exact l.body.isLt) fun w => Pair.real_add w _]
    simp only [loadTotal, List.map_cons, List.sum_cons, Fin.ext_iff, add_assoc]

/-- The real form of a contact force. -/
def Push.real (s : Push k) : Push' k := (s.patch, s.point.real, s.force.real)

theorem size_addPush (P : Fin k → Patch n) (t : Array Pair) (s : Push k) :
    (addPush P t s).size = t.size := by
  unfold addPush; split <;> simp

theorem entryAt_addPush (P : Fin k → Patch n) (t : Array Pair) (s : Push k) (ht : t.size = n)
    (i : Fin n) : entryAt (addPush P t s) i =
      entryAt t i + (P s.patch).side i • atPoint s.point.real s.force.real := by
  have h1 := entryAt_modify t (P s.patch).body i (·.add (Pair.ofForce s.point s.force))
    (atPoint s.point.real s.force.real) (by rw [ht]; exact (P s.patch).body.isLt)
    fun w => by rw [Pair.real_add, Pair.real_ofForce]
  unfold addPush Patch.side
  cases ho : (P s.patch).other with
  | none => simpa [Fin.ext_iff] using h1
  | some o =>
    rw [entryAt_modify _ o i _ (-atPoint s.point.real s.force.real) (by
      rw [Array.size_modify, ht]; exact o.isLt)
      (fun w => by rw [Pair.real_sub, Pair.real_ofForce, sub_eq_add_neg]), h1]
    simp only [← Fin.ext_iff, Option.some.injEq, sub_smul, ite_smul, one_smul, zero_smul,
      add_assoc]
    congr 1
    rw [sub_eq_add_neg]
    congr 1
    split <;> simp

theorem foldl_addPush (P : Fin k → Patch n) (S : List (Push k)) (t : Array Pair)
    (ht : t.size = n) (i : Fin n) : (S.foldl (addPush P) t).size = n ∧
      entryAt (S.foldl (addPush P) t) i = entryAt t i + contactTotal P (S.map Push.real) i := by
  induction S generalizing t with
  | nil => simp [ht, contactTotal]
  | cons s S ih =>
    obtain ⟨h1, h2⟩ := ih (addPush P t s) (by rw [size_addPush, ht])
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, entryAt_addPush P t s ht i]
    simp only [contactTotal, List.map_cons, List.sum_cons, Push.real, add_assoc]

/-- **Forces that pass the check hold the loads.** -/
theorem canHold_of_balance {P : Fin k → Patch n} (hP : ∀ j, (P j).Valid) {loads : List (Load n)}
    {S : List (Push k)} (h : BalanceQ P loads S) :
    CanHold P (fun j => (P j).mu) (loadTotal loads) := by
  refine ⟨S.map Push.real, fun s hs => ?_, fun i => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hc, hF⟩ := h.1 r hr
    exact ⟨subset_convexHull ℝ _ ⟨_, hc, rfl⟩,
      (coneQ_iff (hP r.patch).1 (hP r.patch).2.1).1 hF⟩
  · have h0 : (Array.replicate n Pair.zero).size = n := Array.size_replicate
    obtain ⟨a1, a2⟩ := foldl_addLoad loads _ h0 i
    obtain ⟨b1, b2⟩ := foldl_addPush P S _ a1 i
    have e0 : entryAt (Array.replicate n Pair.zero) i = 0 := by simp [entryAt]
    rw [a2, e0, zero_add] at b2
    rw [← b2]
    have hi : (i : ℕ) < (totals P loads S).size := by rw [totals, b1]; exact i.isLt
    have := h.2 (totals P loads S)[i] (by simp)
    unfold entryAt
    rw [show S.foldl (addPush P) (loads.foldl addLoad (Array.replicate n Pair.zero)) =
      totals P loads S from rfl, Array.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    exact (congrArg Pair.real this).trans Pair.real_zero

theorem Pair.real_power (w m : Pair) : ((w.power m : ℚ) : ℝ) = DryContact.power w.real m.real := by
  simp [Pair.power, DryContact.power, Pair.real, Vec.real_dot]

theorem relVelocity_real (m : Fin n → Pair) (p : Patch n) (x : Vec) :
    (relVelocity m p x).real = rel (fun i => (m i).real) p x.real := by
  unfold relVelocity rel
  cases p.other <;>
    simp [Pair.velocity, velocity, Pair.real, Vec.real_add, Vec.real_sub, Vec.real_cross]

theorem loadPower_real (m : Fin n → Pair) (loads : List (Load n)) :
    ((loadPower m loads : ℚ) : ℝ) = ∑ i, power (loadTotal loads i) (m i).real := by
  induction loads with
  | nil => simp [loadPower, loadTotal, power]
  | cons l loads ih =>
    have e : ∀ i, power (loadTotal (l :: loads) i) (m i).real =
        (if i = l.body then power l.pair.real (m i).real else 0) +
          power (loadTotal loads i) (m i).real := fun i => by
      simp only [loadTotal, List.map_cons, List.sum_cons, power, Prod.fst_add, Prod.snd_add,
        add_dotProduct]
      split
      · ring
      · simp
    simp only [e, Finset.sum_add_distrib, ← ih]
    simp [loadPower, Pair.real_power]

/-- **A motion that passes the check shows that no contact forces hold the loads**, for the given
coefficients and for all smaller ones. -/
theorem not_canHold_of_escapeQ {P : Fin k → Patch n} (hP : ∀ j, (P j).Valid)
    {loads : List (Load n)} {m : Fin n → Pair} (h : EscapeQ P loads m) {μ : Fin k → ℝ}
    (hμ : ∀ j, μ j ≤ (P j).mu) : ¬CanHold P μ (loadTotal loads) := by
  intro hc
  refine not_canHold_of_escape (μ := fun j => ((P j).mu : ℝ)) (fun j => ?_)
    (fun i => (m i).real) (fun j c hcj => ?_) ?_ (hc.mono hμ)
  · rw [← Vec.real_dot]; exact_mod_cast (hP j).1
  · rw [← relVelocity_real]
    exact (opensQ_iff (hP j).1 (hP j).2.1).1 (h.1 j c hcj)
  · rw [← loadPower_real]; exact_mod_cast h.2

end Loads

section ForceClosure

/-- A load in the plane z = 0: no force along z, and a couple about z only. -/
def InPlane (w : RPair) : Prop := w.1 2 = 0 ∧ w.2 0 = 0 ∧ w.2 1 = 0

/-- **Force closure** of body `b`: contact forces exist for every force and couple on it (in the
plane when `planar`), with no load on the other bodies. The contact forces may be as large as they
need to be. -/
def ForceClosure (P : Fin k → Patch n) (μ : Fin k → ℝ) (planar : Bool) (b : Fin n) : Prop :=
  ∀ w : RPair, (planar = true → InPlane w) → CanHold P μ fun i => if i = b then w else 0

/-- Force closure for `μ` gives force closure for greater coefficients. -/
theorem ForceClosure.mono {P : Fin k → Patch n} {μ μ' : Fin k → ℝ} {planar : Bool} {b : Fin n}
    (hμ : ∀ j, μ j ≤ μ' j) (h : ForceClosure P μ planar b) : ForceClosure P μ' planar b :=
  fun w hw => (h w hw).mono hμ

/-- A load along `e`, from unit loads both ways. -/
theorem canHold_axis {P : Fin k → Patch n} {μ : Fin k → ℝ} {b : Fin n} {e : RPair}
    (h1 : CanHold P μ fun i => if i = b then e else 0)
    (h2 : CanHold P μ fun i => if i = b then -e else 0) (t : ℝ) :
    CanHold P μ fun i => if i = b then t • e else 0 := by
  rcases le_total 0 t with ht | ht
  · convert h1.smul ht using 2 with i; split <;> simp
  · convert h2.smul (neg_nonneg.2 ht) using 2 with i; split <;> simp

theorem loadTotal_single (l : Load n) :
    loadTotal [l] = fun i => if i = l.body then l.pair.real else 0 := by
  funext i; simp [loadTotal]

/-- **Force closure from the unit loads**: if the unit forces and couples along each axis, both
ways, can be held one by one, every load on the body can. -/
theorem forceClosure_of_units {P : Fin k → Patch n} {μ : Fin k → ℝ} {planar : Bool} {b : Fin n}
    (h : ∀ l ∈ unitLoads planar b, CanHold P μ (loadTotal [l])) : ForceClosure P μ planar b := by
  intro w hw
  have hs : ∀ (F M F' M' : Vec), (⟨b, .zero, F, M⟩ : Load n) ∈ unitLoads planar b →
      (⟨b, .zero, F', M'⟩ : Load n) ∈ unitLoads planar b → F'.real = -F.real →
      M'.real = -M.real → ∀ t : ℝ,
        CanHold P μ fun i => if i = b then t • ((F.real, M.real) : RPair) else 0 := by
    intro F M F' M' h1 h2 hF hM t
    have g1 := h _ h1
    have g2 := h _ h2
    have e : ∀ F M : Vec, (⟨b, .zero, F, M⟩ : Load n).pair.real = (F.real, M.real) :=
      fun F M => by simp [Load.pair, Pair.real, Vec.real_add, Vec.real_cross]
    rw [loadTotal_single] at g1 g2
    simp only [e] at g1 g2
    rw [hF, hM] at g2
    exact canHold_axis g1 (by simpa using g2) t
  have z : (⟨0, 0, 0⟩ : Vec) = .zero := rfl
  have nx : (⟨-1, 0, 0⟩ : Vec).real = -(⟨1, 0, 0⟩ : Vec).real := by simp [Vec.real]
  have ny : (⟨0, -1, 0⟩ : Vec).real = -(⟨0, 1, 0⟩ : Vec).real := by simp [Vec.real]
  have nz : (⟨0, 0, -1⟩ : Vec).real = -(⟨0, 0, 1⟩ : Vec).real := by simp [Vec.real]
  have n0 : Vec.zero.real = -Vec.zero.real := by simp
  have fx := hs ⟨1, 0, 0⟩ .zero ⟨-1, 0, 0⟩ .zero (by cases planar <;> simp [unitLoads])
    (by cases planar <;> simp [unitLoads]) nx n0 (w.1 0)
  have fy := hs ⟨0, 1, 0⟩ .zero ⟨0, -1, 0⟩ .zero (by cases planar <;> simp [unitLoads])
    (by cases planar <;> simp [unitLoads]) ny n0 (w.1 1)
  have mz := hs .zero ⟨0, 0, 1⟩ .zero ⟨0, 0, -1⟩ (by cases planar <;> simp [unitLoads])
    (by cases planar <;> simp [unitLoads]) n0 nz (w.2 2)
  have base := (fx.add fy).add mz
  cases planar with
  | true =>
    obtain ⟨h1, h2, h3⟩ := hw rfl
    convert base using 2 with i
    split
    · refine Prod.ext ?_ ?_ <;> funext c <;> fin_cases c <;>
        simp [Vec.real, Vec.zero, h1, h2, h3]
    · simp
  | false =>
    have fz := hs ⟨0, 0, 1⟩ .zero ⟨0, 0, -1⟩ .zero (by simp [unitLoads]) (by simp [unitLoads])
      nz n0 (w.1 2)
    have mx := hs .zero ⟨1, 0, 0⟩ .zero ⟨-1, 0, 0⟩ (by simp [unitLoads]) (by simp [unitLoads])
      n0 nx (w.2 0)
    have my := hs .zero ⟨0, 1, 0⟩ .zero ⟨0, -1, 0⟩ (by simp [unitLoads]) (by simp [unitLoads])
      n0 ny (w.2 1)
    convert ((base.add fz).add mx).add my using 2 with i
    split
    · refine Prod.ext ?_ ?_ <;> funext c <;> fin_cases c <;>
        simp [Vec.real, Vec.zero]
    · simp

end ForceClosure

end DryContact

end Englib
