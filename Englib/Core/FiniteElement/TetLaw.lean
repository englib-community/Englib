/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetLaw.Defs
public import Englib.Core.FiniteElement.Tet
public import Englib.Core.Table

/-!
# A proved error bound when the conductivity depends on the temperature

The model, on a solid made of tetrahedra, is `−div (k(u) ∇u) + c u = f`: steady heat in a material
whose conductivity `k` changes with the temperature `u`. Each material gives `k` by points, with
straight lines in between (`ValueLaw`). The surface is as in `Englib.Core.FiniteElement.Tet`: fixed
values, given inflows, and exchange with the surroundings.

This problem is harder than one where the flux grows with the slope: the flux of two solutions can
differ even where their slopes are equal. So a bound needs more than a balanced flux.

**The idea.** Write `e = u − u_h`. Where the true temperature differs from the computed one, the
conductivity differs by at most `lip |e|`. This changes the flux by at most `lip |e| |∇u_h|`. To pay
for it, the error in temperature must be small compared with the error in slope. A second balanced
field `w` proves that: if `w` crosses no insulated face, and `div w ≥ |w|²/ν + β` everywhere, then
`Σ ∫ β e² ≤ Σ ∫ ν |∇e|²` for every `e` that is 0 on the fixed faces. It is enough to check the
condition at the corners. Such a field exists when the conductivity does not change too much over
the part; if it changes too much, no certificate can be made this way.

**The result** (`LawSol.size_le`): for every solution `u`,
`Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²)`, plus half of the exchange coefficient times the average of
`(u − u_h)²` on each face that exchanges, is at most `bound`. Here `m` is the part of the smallest
conductivity that is not used up by `w`.

What is not checked: that the model and the curves fit a real part; that the tetrahedra fill the
intended solid once. Nothing is said about a real device or its safety.

## Main definitions

* `ValueLaw`, `ValueLaw.k`: a coefficient as a function of the solution.
* `HyperTet.LawMesh`, `HyperTet.LawSol`: the data, and a true solution.

## Main statements

* `HyperTet.LawSol.size_le`: **the error is at most `bound`**.

## Summary

- Contents: error bounds on tetrahedra when the conductivity depends on the temperature
- Results: **the error is at most a number the checker computes exactly**, for every solution, and
  without asking that there is only one
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace ValueLaw

open Table

variable (A : ValueLaw)

/-- The coefficient at `u`, for real `u`. -/
noncomputable def k (u : ℝ) : ℝ := interp A.pts u

lemma k_cast (u : ℚ) : A.k u = (A.val u : ℝ) := by rw [k, val, interpQ_eq, cast_interp]

variable {A}

lemma sorted {low : ℚ} (h : A.ok low = true) : Sorted A.pts := by
  simp only [ok, Bool.and_eq_true] at h
  exact (isChainB_iff (fun p q : ℚ × ℚ => p.1 < q.1) A.pts).1 h.1

lemma k_continuous {low : ℚ} (h : A.ok low = true) : Continuous A.k :=
  continuous_interp _ (sorted h)

lemma interp_ge {low : ℚ} : ∀ (pts : List (ℚ × ℚ)), Sorted pts → (∀ p ∈ pts, low ≤ p.2) →
    pts ≠ [] → ∀ {t : ℝ}, (∀ p ∈ pts.head?, (p.1 : ℝ) ≤ t) → (low : ℝ) ≤ interp pts t
  | [], _, _, h, _, _ => absurd rfl h
  | [p], _, hl, _, t, _ => by
    simp only [interp]; exact_mod_cast hl p (by simp)
  | p :: q :: rest, hs, hl, _, t, ht => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hp : (low : ℝ) ≤ p.2 := by exact_mod_cast hl p (by simp)
    have hq : (low : ℝ) ≤ q.2 := by exact_mod_cast hl q (by simp)
    have h0 : (p.1 : ℝ) ≤ t := ht p rfl
    simp only [interp]
    split_ifs with h1
    · have d : (0 : ℝ) < q.1 - p.1 := by
        have : (p.1 : ℝ) < q.1 := by exact_mod_cast hpq
        linarith
      have e : seg p.1 p.2 q.1 q.2 t =
          (p.2 * (q.1 - t) + q.2 * (t - p.1)) / ((q.1 : ℝ) - p.1) := by
        rw [seg]; field_simp; ring
      rw [e, le_div_iff₀ d]
      nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_right hq (sub_nonneg.2 h0)]
    · exact interp_ge (q :: rest) hs' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by simp)
        fun x hx => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx; exact (not_le.1 h1).le

/-- The coefficient is at least `low`, everywhere. -/
lemma low_le {low : ℚ} (h : A.ok low = true) (u : ℝ) : (low : ℝ) ≤ A.k u := by
  have hs := sorted h
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  by_cases hu : u ≤ A.first.1
  · have : A.k u = A.first.2 := by
      simp only [k, pts, interp, ite_eq_left hu, seg]; simp
    rw [this]; exact_mod_cast h.2 A.first (by simp [pts])
  · have e : A.k u = interp (A.first :: A.rest) u := by
      simp only [k, pts, interp, ite_eq_right hu]
    rw [e]
    refine interp_ge _ (List.isChain_cons_cons.1 hs).2
      (fun p hp => h.2 p (List.mem_cons_of_mem _ hp)) (by simp) fun p hp => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp; exact (not_le.1 hu).le

lemma interp_chord {a b : ℚ} (ha : a ≤ 0) (hb : 0 ≤ b) : ∀ (pts : List (ℚ × ℚ)), Sorted pts →
    (pts.IsChain fun p q => a ≤ sl p q ∧ sl p q ≤ b) → ∀ {u v : ℝ}, u ≤ v →
      (a : ℝ) * (v - u) ≤ interp pts v - interp pts u ∧
        interp pts v - interp pts u ≤ (b : ℝ) * (v - u)
  | [], _, _, u, v, huv | [p], _, _, u, v, huv => by
    have a0 : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
    simp only [interp, sub_self]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg a0 (sub_nonneg.2 huv), mul_nonneg b0 (sub_nonneg.2 huv)⟩
  | p :: q :: rest, hs, hg, u, v, huv => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hg' := (List.isChain_cons_cons.1 hg).2
    have hq := interp_head (F := ℝ) q rest hs'
    have hsl := (List.isChain_cons_cons.1 hg).1
    have piece : ∀ {x y : ℝ}, x ≤ y →
        (a : ℝ) * (y - x) ≤ seg p.1 p.2 q.1 q.2 y - seg p.1 p.2 q.1 q.2 x ∧
          seg p.1 p.2 q.1 q.2 y - seg p.1 p.2 q.1 q.2 x ≤ (b : ℝ) * (y - x) := by
      intro x y hxy
      rw [seg_sub]
      exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hsl.1) (sub_nonneg.2 hxy),
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsl.2) (sub_nonneg.2 hxy)⟩
    simp only [interp]
    split_ifs with h1 h2 h2
    · exact piece huv
    · exact absurd (huv.trans h1) h2
    · have a1 := piece h2
      have a2 := interp_chord ha hb (q :: rest) hs' hg' (not_le.1 h1).le
      rw [hq] at a2
      rw [seg_right _ _ _ _ hpq.ne] at a1
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · exact interp_chord ha hb (q :: rest) hs' hg' huv

/-- The coefficient changes by at most `lip` times the change of `u`. -/
lemma k_lip {low lip : ℚ} (h : A.ok low = true) (hg : A.gentle lip = true) (h0 : 0 ≤ lip)
    (u v : ℝ) : |A.k u - A.k v| ≤ (lip : ℝ) * |u - v| := by
  have hc : A.pts.IsChain fun p q => -lip ≤ sl p q ∧ sl p q ≤ lip := by
    simp only [gentle, ← Bool.decide_and] at hg
    exact (isChainB_iff (fun p q : ℚ × ℚ => -lip ≤ sl p q ∧ sl p q ≤ lip) A.pts).1 hg
  have one : ∀ {x y : ℝ}, x ≤ y → |A.k y - A.k x| ≤ (lip : ℝ) * (y - x) := by
    intro x y hxy
    have := interp_chord (neg_nonpos.2 h0) h0 _ (sorted h) hc hxy
    rw [Rat.cast_neg, neg_mul] at this
    exact abs_le.2 this
  rcases le_total v u with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1)]
    exact one h1
  · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 h1)]
    exact one h1

/-- A straight line that is small at two points is small between them. -/
lemma line_small {c s a b t d : ℝ} (ha : a ≤ t) (hb : t ≤ b) (h1 : |c + s * a| ≤ d)
    (h2 : |c + s * b| ≤ d) : |c + s * t| ≤ d := by
  rw [abs_le] at *
  rcases le_total 0 s with hs | hs
  · have := mul_le_mul_of_nonneg_left ha hs
    have := mul_le_mul_of_nonneg_left hb hs
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have := mul_le_mul_of_nonpos_left ha hs
    have := mul_le_mul_of_nonpos_left hb hs
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma interp_near {al be dev : ℝ} : ∀ (pts : List (ℚ × ℚ)), Sorted pts → ∀ {lo hi t : ℝ},
    lo ≤ t → t ≤ hi → |interp pts lo - (al + be * lo)| ≤ dev →
      |interp pts hi - (al + be * hi)| ≤ dev →
        (∀ p ∈ pts, (p.1 : ℝ) ≤ lo ∨ hi ≤ p.1 ∨ |(p.2 : ℝ) - (al + be * p.1)| ≤ dev) →
          |interp pts t - (al + be * t)| ≤ dev
  | [], _, lo, hi, t, h1, h2, ha, hb, _ => by
    simp only [interp] at *
    have e : ∀ x, 0 - (al + be * x) = -al + -be * x := fun x => by ring
    rw [e] at *
    exact line_small h1 h2 ha hb
  | [p], _, lo, hi, t, h1, h2, ha, hb, _ => by
    simp only [interp] at *
    have e : ∀ x, (p.2 : ℝ) - (al + be * x) = (p.2 - al) + -be * x := fun x => by ring
    rw [e] at *
    exact line_small h1 h2 ha hb
  | p :: q :: rest, hs, lo, hi, t, h1, h2, ha, hb, hk => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hq := interp_head (F := ℝ) q rest hs'
    have sq := seg_right (F := ℝ) p.1 p.2 q.1 q.2 hpq.ne
    have hk' : ∀ x ∈ q :: rest, (x.1 : ℝ) ≤ lo ∨ hi ≤ x.1 ∨
        |(x.2 : ℝ) - (al + be * x.1)| ≤ dev := fun x hx => hk x (List.mem_cons_of_mem _ hx)
    have e : ∀ x : ℝ, seg p.1 p.2 q.1 q.2 x - (al + be * x) =
        (p.2 - (q.2 - p.2) * p.1 / (q.1 - p.1) - al) + ((q.2 - p.2) / (q.1 - p.1) - be) * x := by
      intro x; rw [seg]; ring
    -- After the point `q`, the curve is that of the rest.
    have after : ∀ x : ℝ, (q.1 : ℝ) ≤ x → interp (p :: q :: rest) x = interp (q :: rest) x := by
      intro x hx
      simp only [interp]
      split_ifs with h
      · have hx' : x = q.1 := le_antisymm h hx
        rw [hx', sq, hq]
      · rfl
    have before : ∀ x : ℝ, x ≤ q.1 → interp (p :: q :: rest) x = seg p.1 p.2 q.1 q.2 x := by
      intro x hx; simp only [interp, ite_eq_left hx]
    by_cases c1 : hi ≤ q.1
    · rw [before _ (h1.trans (h2.trans c1)), e] at ha
      rw [before _ c1, e] at hb
      rw [before _ (h2.trans c1), e]
      exact line_small h1 h2 ha hb
    have c1 := (not_le.1 c1).le
    by_cases c2 : (q.1 : ℝ) ≤ lo
    · rw [after _ c2] at ha
      rw [after _ c1] at hb
      rw [after _ (c2.trans h1)]
      exact interp_near (q :: rest) hs' h1 h2 ha hb hk'
    · have hqd : |(q.2 : ℝ) - (al + be * q.1)| ≤ dev := by
        rcases hk q (by simp) with h | h | h
        · exact absurd h c2
        · have : (q.1 : ℝ) = hi := le_antisymm c1 h
          rw [after _ c1, ← this, hq] at hb
          exact hb
        · exact h
      have c2 := (not_le.1 c2).le
      by_cases c3 : t ≤ q.1
      · rw [before _ c2, e] at ha
        rw [before _ c3, e]
        rw [← sq, e] at hqd
        exact line_small h1 c3 ha hqd
      · have c3 := (not_le.1 c3).le
        rw [after _ c1] at hb
        rw [after _ c3]
        refine interp_near (q :: rest) hs' c3 h2 (by rw [hq]; exact hqd) hb fun x hx => ?_
        rcases List.mem_cons.1 hx with h | h
        · subst h; exact Or.inl le_rfl
        · rcases hk' x hx with h' | h' | h'
          · exact Or.inl (h'.trans c2)
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')

/-- On `[lo, hi]` the coefficient stays within `dev` of the line. -/
lemma k_near {low lo hi al be dev : ℚ} (h : A.ok low = true)
    (hn : A.near lo hi al be dev = true) {t : ℝ} (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    |A.k t - (al + be * t)| ≤ dev := by
  simp only [near, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hn
  obtain ⟨⟨a, b⟩, c⟩ := hn
  have cast : ∀ v t : ℚ, v - (al + be * t) ≤ dev ∧ -dev ≤ v - (al + be * t) →
      |(v : ℝ) - (al + be * t)| ≤ dev := fun v t h => by
    rw [abs_le]; exact ⟨by exact_mod_cast h.2, by exact_mod_cast h.1⟩
  refine interp_near A.pts (sorted h) h1 h2 ?_ ?_ fun p hp => ?_
  · have := cast _ _ a; rwa [← k_cast] at this
  · have := cast _ _ b; rwa [← k_cast] at this
  · rcases c p hp with (h | h) | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (cast _ _ h))

end ValueLaw

namespace HyperTet

open DivTet PolyTet

namespace LawMesh

variable (L : LawMesh)

lemma ev_lin (a b c d : ℚ) (w : P3) :
    Poly3.ev (lin a b c d) w = a + b * w.1 + c * w.2.1 + d * w.2.2 := by
  simp only [lin, Poly3.ev, Poly2.ev, Poly.ev]; ring

lemma ev_der_lin (a b c d : ℚ) (j : Fin 3) (w : P3) : Poly3.ev (der j (lin a b c d)) w =
    (![(b : ℝ), c, d] j) := by
  fin_cases j <;> simp [der, lin, Poly3.dx, Poly3.dy, Poly3.dz, Poly3.ev, Poly2.ev, Poly.ev,
    Poly2.dx, Poly2.dy, Poly.deriv, Poly2.add, Poly3.add, Poly.add]

/-- A point of a tetrahedron is a weighted mean of its corners. -/
lemma weights {k : ℕ} {z : P3} (hz : z ∈ L.mesh.T k) : ∃ t : Fin 4 → ℝ, (∀ i, 0 ≤ t i) ∧
    ∑ i, t i = 1 ∧ z.1 = ∑ i, t i * (L.base.p k i).1 ∧ z.2.1 = ∑ i, t i * (L.base.p k i).2.1 ∧
      z.2.2 = ∑ i, t i * (L.base.p k i).2.2 := by
  obtain ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩ := hz
  refine ⟨![1 - q.1 - q.2.1 - q.2.2, q.1, q.2.1, q.2.2], fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  all_goals
    simp only [phi, L_apply, pt, mesh, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp
    ring

/-- The cost of a changed coefficient, at one point. `p` is the slope of the error, `e` the error,
`K` the true coefficient and `κ` the line in its place. -/
lemma pay {m mu nu rho low lip dev cov extra K κ e D G2 : ℝ} {p g w : Fin 3 → ℝ}
    (hK : low ≤ K) (hκ : |κ - K| ≤ lip * |e| + dev) (h1 : m + mu + nu + rho ≤ low)
    (hG : G2 = ∑ j, g j ^ 2) (h2 : lip * lip * G2 ≤ 4 * mu * cov)
    (h3 : dev * dev * G2 ≤ 4 * rho * extra) (hmu : 0 < mu) (hnu : 0 < nu) (hrho : 0 ≤ rho)
    (hc : 0 ≤ cov) (hx : 0 ≤ extra) (hw : ∑ j, w j ^ 2 + nu * cov ≤ nu * D) :
    (m - K) * ∑ j, p j ^ 2 + (κ - K) * ∑ j, g j * p j ≤
      D * e ^ 2 + 2 * e * ∑ j, w j * p j + extra := by
  set P := ∑ j, p j ^ 2 with hP
  set S := ∑ j, g j * p j with hS
  have P0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs : S ^ 2 ≤ G2 * P := by rw [hG]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have a1 : |lip * |e| * S| ≤ mu * P + cov * e ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (lip * |e| * S) ^ 2 = lip * lip * e ^ 2 * S ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    have b1 : lip * lip * e ^ 2 * S ^ 2 ≤ lip * lip * e ^ 2 * (G2 * P) :=
      mul_le_mul_of_nonneg_left cs (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
    have b2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg e) P0)
    nlinarith [sq_nonneg (mu * P - cov * e ^ 2)]
  have a2 : |dev * S| ≤ rho * P + extra := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have b1 : dev * dev * S ^ 2 ≤ dev * dev * (G2 * P) :=
      mul_le_mul_of_nonneg_left cs (mul_self_nonneg _)
    have b2 := mul_le_mul_of_nonneg_right h3 P0
    nlinarith [sq_nonneg (rho * P - extra)]
  have a3 : (κ - K) * S ≤ |lip * |e| * S| + |dev * S| := by
    have d0 : 0 ≤ |S| := abs_nonneg _
    calc (κ - K) * S ≤ |κ - K| * |S| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (lip * |e| + dev) * |S| := mul_le_mul_of_nonneg_right hκ d0
      _ = lip * |e| * |S| + dev * |S| := by ring
      _ ≤ |lip * |e| * S| + |dev * S| := by
        rw [abs_mul (lip * |e|), abs_mul dev]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) d0)
          (mul_le_mul_of_nonneg_right (le_abs_self _) d0)
  have a4 : (m - K) * P ≤ -(mu + nu + rho) * P := mul_le_mul_of_nonneg_right (by linarith) P0
  have a5 : 0 ≤ D * e ^ 2 + 2 * e * ∑ j, w j * p j + nu * P - cov * e ^ 2 := by
    have sq0 : 0 ≤ ∑ j, (e * w j + nu * p j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have b := mul_le_mul_of_nonneg_right hw (sq_nonneg e)
    have : 0 ≤ nu * (D * e ^ 2 + 2 * e * ∑ j, w j * p j + nu * P - cov * e ^ 2) := by
      simp only [hP, Fin.sum_univ_three] at sq0 b ⊢
      nlinarith
    exact (mul_nonneg_iff_of_pos_left hnu).1 this
  linarith

/-- What the checks of one tetrahedron say, for real numbers, at each of its points. -/
structure Facts (k : ℕ) : Prop where
  law_ok : (L.law k).ok (L.low k) = true
  gentle : (L.law k).gentle (L.lip k) = true
  lip0 : 0 ≤ L.lip k
  mu0 : (0 : ℝ) < L.mu k
  nu0 : (0 : ℝ) < L.nu k
  rho0 : (0 : ℝ) ≤ L.rho k
  cov0 : (0 : ℝ) ≤ L.cov k
  extra0 : (0 : ℝ) ≤ L.extra k
  parts : (L.m k : ℝ) + L.mu k + L.nu k + L.rho k ≤ L.low k
  lipG : (L.lip k : ℝ) * L.lip k * L.G2 k ≤ 4 * L.mu k * L.cov k
  devG : (L.dev k : ℝ) * L.dev k * L.G2 k ≤ 4 * L.rho k * L.extra k
  near : ∀ z ∈ L.mesh.T k, |(L.law k).k (Poly3.ev (L.uh k) z) -
    ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z)| ≤ L.dev k
  covers : ∀ z ∈ L.mesh.T k, ∑ j, Poly3.ev (L.wmesh.s k j) z ^ 2 + (L.nu k : ℝ) * L.cov k ≤
    L.nu k * (3 * L.wd k)
  rim : ∀ i < 4, L.base.kind k i = 3 → (4 * (L.wf k i : ℝ) ≤ L.base.h k i) ∧ ∀ v : ℝ × ℝ,
    dot (fun j => Poly3.ev (L.wmesh.r k j)) (cross (pt (L.base.fQ k i) - pt (L.base.fP k i))
      (pt (L.base.fR k i) - pt (L.base.fP k i))) (L.base.on k i v) = 2 * L.wf k i

lemma ev_w (k : ℕ) (j : Fin 3) (z : P3) : Poly3.ev (L.wmesh.s k j) z =
    (L.wa k j : ℝ) + L.wd k * (![z.1, z.2.1, z.2.2] j) := by
  fin_cases j <;> simp [wmesh, ev_lin]

lemma facts (h : L.ok = true) {k : ℕ} (hk : k < L.base.n) : L.Facts k := by
  simp only [ok, Bool.and_eq_true, Par.all_eq, List.all_eq_true, List.mem_range] at h
  have h := h.2 k hk
  simp only [lawOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, _⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  refine ⟨h1, h2, h4, by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7,
    by exact_mod_cast h8, by exact_mod_cast h9, by exact_mod_cast h11, by exact_mod_cast h12,
    by exact_mod_cast h13, fun z hz => ?_, fun z hz => ?_, fun i hi h3 => ?_⟩
  · obtain ⟨t, t0, t1, z1, z2, z3⟩ := L.weights hz
    have e : Poly3.ev (L.uh k) z = ∑ i, t i * (L.at_ k (L.base.p k i) : ℝ) := by
      have t1' := t1
      simp only [Fin.sum_univ_four] at t1' z1 z2 z3 ⊢
      rw [uh, ev_lin, z1, z2, z3]
      simp only [at_]
      push_cast
      linear_combination (-(L.c0 k : ℝ)) * t1'
    have r4 : List.range 4 = [0, 1, 2, 3] := rfl
    simp only [r4, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at h3
    refine ValueLaw.k_near h1 h3 ?_ ?_
    · rw [e]
      set lo := min (min (min (min (L.at_ k (L.base.p k 0)) (L.at_ k (L.base.p k 0)))
        (L.at_ k (L.base.p k 1))) (L.at_ k (L.base.p k 2))) (L.at_ k (L.base.p k 3)) with hlo
      have b : ∀ i : Fin 4, (lo : ℝ) ≤ L.at_ k (L.base.p k i) := fun i => by
        refine Rat.cast_le.2 ?_
        fin_cases i <;> simp [hlo]
      calc (lo : ℝ) = ∑ i, t i * (lo : ℝ) := by rw [← Finset.sum_mul, t1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (t0 i)
    · rw [e]
      set hi := max (max (max (max (L.at_ k (L.base.p k 0)) (L.at_ k (L.base.p k 0)))
        (L.at_ k (L.base.p k 1))) (L.at_ k (L.base.p k 2))) (L.at_ k (L.base.p k 3)) with hhi
      have b : ∀ i : Fin 4, (L.at_ k (L.base.p k i) : ℝ) ≤ hi := fun i => by
        refine Rat.cast_le.2 ?_
        fin_cases i <;> simp [hhi]
      calc _ ≤ ∑ i, t i * (hi : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (t0 i)
        _ = hi := by rw [← Finset.sum_mul, t1, one_mul]
  · obtain ⟨t, t0, t1, z1, z2, z3⟩ := L.weights hz
    -- At the corners.
    set y : Fin 4 → Fin 3 → ℝ := fun i =>
      ![(L.wa k 0 : ℝ) + L.wd k * (L.base.p k i).1, (L.wa k 1 : ℝ) + L.wd k * (L.base.p k i).2.1,
        (L.wa k 2 : ℝ) + L.wd k * (L.base.p k i).2.2] with hy
    have c : ∀ i : Fin 4, ∑ j, y i j ^ 2 ≤ (L.nu k : ℝ) * (3 * L.wd k) - L.nu k * L.cov k := by
      intro i
      have := h14 i i.isLt
      simp only [LawMesh.covers, decide_eq_true_eq] at this
      have : ((((L.wa k 0 + L.wd k * (L.base.p k i).1) * (L.wa k 0 + L.wd k * (L.base.p k i).1) +
        (L.wa k 1 + L.wd k * (L.base.p k i).2.1) * (L.wa k 1 + L.wd k * (L.base.p k i).2.1) +
        (L.wa k 2 + L.wd k * (L.base.p k i).2.2) * (L.wa k 2 + L.wd k * (L.base.p k i).2.2) +
          L.nu k * L.cov k : ℚ)) : ℝ) ≤ ((L.nu k * (3 * L.wd k) : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at this
      simp only [hy, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith
    have e : ∀ j, Poly3.ev (L.wmesh.s k j) z = ∑ i, t i * y i j := by
      intro j
      have t1' := t1
      rw [ev_w]
      simp only [Fin.sum_univ_four] at t1' z1 z2 z3 ⊢
      fin_cases j
      · simp [hy, z1]; linear_combination (-(L.wa k 0 : ℝ)) * t1'
      · simp [hy, z2]; linear_combination (-(L.wa k 1 : ℝ)) * t1'
      · simp [hy, z3]; linear_combination (-(L.wa k 2 : ℝ)) * t1'
    have conv : ∀ j, Poly3.ev (L.wmesh.s k j) z ^ 2 ≤ ∑ i, t i * y i j ^ 2 := by
      intro j
      rw [e j]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(t i))
        (fun i => √(t i) * y i j)
      have s1 : ∀ i, √(t i) * (√(t i) * y i j) = t i * y i j := fun i => by
        rw [← mul_assoc, Real.mul_self_sqrt (t0 i)]
      simp only [s1, mul_pow, Real.sq_sqrt (t0 _), t1, one_mul] at this
      exact this
    have s : ∑ j, ∑ i, t i * y i j ^ 2 ≤
        (L.nu k : ℝ) * (3 * L.wd k) - L.nu k * L.cov k := by
      rw [Finset.sum_comm]
      calc _ = ∑ i, t i * ∑ j, y i j ^ 2 := by simp only [Finset.mul_sum]
        _ ≤ ∑ i, t i * ((L.nu k : ℝ) * (3 * L.wd k) - L.nu k * L.cov k) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (c i) (t0 i)
        _ = _ := by rw [← Finset.sum_mul, t1, one_mul]
    have := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => conv j).trans s
    linarith
  · have := h15 i hi
    simp only [rimOk, h3, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    refine ⟨by exact_mod_cast this.2, fun v => ?_⟩
    have e := Poly2.ev_eq_zero_of_isZero _ this.1 v
    rw [Poly2.ev_add, Mesh.ev_flux] at e
    simp only [Poly2.ev, Poly.ev, mul_zero, add_zero] at e
    push_cast at e
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans e)

end LawMesh

/-- A true solution of the model: a function of the right kind (`Pre`) for which the model holds in
the weak sense: for every test function `v`, `Σ ∫ (k(u) ∇u · ∇v + c u v)` plus the exchange weighted
by `v` is `Σ ∫ f v` plus the inflow weighted by `v`. -/
structure LawSol (L : LawMesh) extends Pre L.mesh where
  weak : ∀ v v', Adm L.mesh v v' →
    (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, ((L.law k).k (u z) * ∑ j, u' z (E j) *
        v' k z (E j) + (L.base.c k : ℝ) * u z * v k z)) + L.mesh.exch (fun _ => u) v =
      (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, Poly3.ev (L.base.f k) z * v k z) +
        L.mesh.inflowOf v

namespace LawSol

variable {L : LawMesh} (S : LawSol L)

/-- **The size of the error**: `Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²)` over the tetrahedra, plus half
of the exchange coefficient times the average of `(u − u_h)²` on each face that exchanges. -/
noncomputable def size : ℝ :=
  (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
    ((L.m k : ℝ) * ∑ j, S.ed k j z ^ 2 + (L.base.c k : ℝ) * S.e k z ^ 2)) +
      L.mesh.exch S.e S.e / 2

/-- The true slope against the slope of the error. -/
noncomputable def sl (k : ℕ) (z : P3) : ℝ := ∑ j, S.u' z (E j) * S.ed k j z

lemma ed_eq (k : ℕ) (j : Fin 3) (z : P3) : S.ed k j z = S.u' z (E j) - L.G k j := by
  have : L.mesh.uh k = LawMesh.lin (L.c0 k) (L.G k 0) (L.G k 1) (L.G k 2) := rfl
  rw [Pre.ed, this, LawMesh.ev_der_lin]
  fin_cases j <;> simp

lemma ev_l (k : ℕ) (j : Fin 3) (z : P3) : Poly3.ev (L.mesh.l k j) z =
    L.G k j * (L.m k - ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z)) := by
  simp only [LawMesh.mesh, Poly3.ev_smul, Poly3.ev_add, LawMesh.ev_lin]
  push_cast; ring

lemma int_sl {k : ℕ} (hk : k < L.base.n) : IntegrableOn (S.sl k) (L.mesh.T k) :=
  L.mesh.int_sum fun j =>
    L.mesh.int_prod2 (S.int k hk j) (S.sq k hk j) (S.int_ed hk j) (S.int_ed2 hk j)

lemma int_K (h : L.ok = true) {k : ℕ} (hk : k < L.base.n) :
    IntegrableOn (fun z => (L.law k).k (S.u z) * S.sl k z) (L.mesh.T k) := by
  have c : ContinuousOn (fun z => (L.law k).k (S.u z)) (L.mesh.T k) :=
    (ValueLaw.k_continuous (L.facts h hk).law_ok).comp_continuousOn (S.cont k hk)
  exact (S.int_sl hk).continuousOn_mul c (L.mesh.T_compact k)

lemma ok_mesh (h : L.ok = true) : L.mesh.ok = true := by
  simp only [LawMesh.ok, Bool.and_eq_true] at h
  exact L.mesh.okPar_eq ▸ h.1.1

lemma ok_wmesh (h : L.ok = true) : L.wmesh.ok = true := by
  simp only [LawMesh.ok, Bool.and_eq_true] at h
  exact L.wmesh.okPar_eq ▸ h.1.2

/-- What is missing in the weak form of the linear problem, as an integral. -/
lemma defectE_eq (h : L.ok = true) : S.defectE = ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
    (((L.m k : ℝ) - (L.law k).k (S.u z)) * S.sl k z -
      ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z) := by
  have w1 : ∀ k z j, (S.u' z - dP (L.mesh.uh k) z) (E j) = S.ed k j z := by
    intro k z j; simp only [sub_apply, Mesh.dP_der, Pre.ed]
  have hw := S.weak _ _ (S.adm_e (L.mesh.allFacts (ok_mesh h)))
  simp only [w1] at hw
  have hd : S.defectE = (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
      ((L.m k : ℝ) * S.sl k z + (L.base.c k : ℝ) * S.u z * S.e k z)) +
        L.mesh.exch (fun _ => S.u) (fun k => S.e k) -
      ((∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (Poly3.ev (L.base.f k) z * S.e k z +
        ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z)) + L.mesh.inflowOf fun k => S.e k) := by
    simp only [Pre.defectE, Pre.defect, w1]; rfl
  have iA : ∀ k < L.base.n, IntegrableOn (fun z => (L.m k : ℝ) * S.sl k z +
      (L.base.c k : ℝ) * S.u z * S.e k z) (L.mesh.T k) := fun k hk =>
    ((S.int_sl hk).const_mul _).add (L.mesh.int_cont
      ((continuousOn_const.mul (S.cont k hk)).mul (S.e_cont hk)))
  have iF : ∀ k < L.base.n, IntegrableOn (fun z => Poly3.ev (L.base.f k) z * S.e k z)
      (L.mesh.T k) := fun k hk =>
    L.mesh.int_cont ((Poly3.continuous_ev _).continuousOn.mul (S.e_cont hk))
  have iL : ∀ k < L.base.n, IntegrableOn (fun z => ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z)
      (L.mesh.T k) := fun k hk => by
    refine L.mesh.int_sum fun j => ?_
    simpa only [mul_comm] using L.mesh.int_mul (S.int_ed hk j) (L.mesh.l k j)
  have iC : ∀ k < L.base.n, IntegrableOn (fun z => (L.law k).k (S.u z) * S.sl k z +
      (L.base.c k : ℝ) * S.u z * S.e k z) (L.mesh.T k) := fun k hk =>
    (S.int_K h hk).add (L.mesh.int_cont
      ((continuousOn_const.mul (S.cont k hk)).mul (S.e_cont hk)))
  have per : ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
      (((L.m k : ℝ) - (L.law k).k (S.u z)) * S.sl k z -
        ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z) =
      ((∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
        ((L.m k : ℝ) * S.sl k z + (L.base.c k : ℝ) * S.u z * S.e k z)) -
        ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (Poly3.ev (L.base.f k) z * S.e k z +
          ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z)) -
      ((∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, ((L.law k).k (S.u z) * S.sl k z +
        (L.base.c k : ℝ) * S.u z * S.e k z)) -
        ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, Poly3.ev (L.base.f k) z * S.e k z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have iB := (iF k hk).add (iL k hk)
    have i1 := (iA k hk).sub iB
    have i2 := (iC k hk).sub (iF k hk)
    simp only [Pi.sub_def, Pi.add_def] at iB i1 i2
    rw [← integral_sub (iA k hk) iB, ← integral_sub (iC k hk) (iF k hk), ← integral_sub i1 i2]
    refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
    ring
  have hw' : (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, ((L.law k).k (S.u z) * S.sl k z +
      (L.base.c k : ℝ) * S.u z * S.e k z)) + L.mesh.exch (fun _ => S.u) (fun k => S.e k) =
      (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, Poly3.ev (L.base.f k) z * S.e k z) +
        L.mesh.inflowOf fun k => S.e k := hw
  rw [hd, per]
  linarith

/-! ### The second field -/

/-- The derivative of the square of the error. -/
noncomputable def dsq (k : ℕ) (z : P3) : P3 →L[ℝ] ℝ :=
  S.e k z • (S.u' z - dP (L.uh k) z) + S.e k z • (S.u' z - dP (L.uh k) z)

lemma dsq_E (k : ℕ) (z : P3) (j : Fin 3) : S.dsq k z (E j) = 2 * S.e k z * S.ed k j z := by
  have : S.ed k j z = S.u' z (E j) - Poly3.ev (der j (L.uh k)) z := rfl
  simp only [dsq, add_apply, smul_apply, sub_apply, Mesh.dP_der, smul_eq_mul, this]
  ring

/-- The square of the error is a test function for the second field. -/
lemma adm_sq (h : L.ok = true) : Adm L.wmesh (fun k z => S.e k z * S.e k z) S.dsq := by
  have H := S.adm_e (L.mesh.allFacts (ok_mesh h))
  refine ⟨fun k hk => (S.e_cont hk).mul (S.e_cont hk),
    fun k hk z hz => (H.diff k hk z hz).mul (H.diff k hk z hz), ?_, ?_, ?_, ?_⟩
  · intro k hk j
    simp only [dsq_E]
    refine IntegrableOn.congr_fun (((S.int_ed hk j).continuousOn_mul (S.e_cont hk)
      (L.mesh.T_compact k)).const_mul 2) (fun z _ => ?_) (L.mesh.T_meas k)
    ring
  · intro k hk j
    simp only [dsq_E]
    refine IntegrableOn.congr_fun (((S.int_ed2 hk j).continuousOn_mul ((S.e_cont hk).pow 2)
      (L.mesh.T_compact k)).const_mul 4) (fun z _ => ?_) (L.mesh.T_meas k)
    simp only [Pi.pow_apply]; ring
  · intro k hk i hi h0 t ht
    have : S.e k (L.mesh.on k i t) = S.e (L.mesh.nbr k i).1 (L.mesh.on k i t) :=
      H.shared k hk i hi h0 t ht
    change S.e k (L.mesh.on k i t) * S.e k (L.mesh.on k i t) =
      S.e (L.mesh.nbr k i).1 (L.mesh.on k i t) * S.e (L.mesh.nbr k i).1 (L.mesh.on k i t)
    rw [this]
  · intro k hk i hi h2 t ht
    have : S.e k (L.mesh.on k i t) = 0 := H.fixed k hk i hi h2 t ht
    change S.e k (L.mesh.on k i t) * S.e k (L.mesh.on k i t) = 0
    rw [this, mul_zero]

/-- What the second field carries, weighted by the square of the error, is paid by a quarter of the
exchange. -/
lemma second_le (h : L.ok = true) : ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
    (3 * (L.wd k : ℝ) * S.e k z ^ 2 +
      2 * S.e k z * ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z) ≤ L.mesh.exch S.e S.e / 4 := by
  have H := S.adm_sq h
  have hF := L.wmesh.allFacts (ok_wmesh h)
  have er : ∀ k j z, Poly3.ev (L.wmesh.r k j) z = Poly3.ev (L.wmesh.s k j) z := by
    intro k j z
    have : L.wmesh.r k j = Mesh.sub3 (L.wmesh.s k j) [] := rfl
    rw [this, Mesh.ev_sub3]; simp [Poly3.ev]
  have e1 : ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (3 * (L.wd k : ℝ) * S.e k z ^ 2 +
      2 * S.e k z * ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z) =
      ∑ x ∈ Finset.range L.base.n ×ˢ Finset.range 4,
        Adm.rim L.wmesh (fun k z => S.e k z * S.e k z) x := by
    refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) (H.faces_sum hF)
    have hk := Finset.mem_range.1 hk
    refine Eq.trans (setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_) (H.div_k hk (hF hk))
    have b := (hF hk).bal z
    have b1 : Poly3.ev (L.wmesh.f k) z = -(3 * (L.wd k : ℝ)) := by
      simp [LawMesh.wmesh, LawMesh.ev_lin]
    have b2 : (L.wmesh.c k : ℝ) = 0 := by simp [LawMesh.wmesh]
    rw [b1, b2, zero_mul, sub_zero] at b
    have b3 : ∑ j, Poly3.ev (der j (L.wmesh.r k j)) z = 3 * (L.wd k : ℝ) := by linarith
    simp only [b3, er, dsq_E, Fin.sum_univ_three]
    ring
  rw [e1, Mesh.exch, Finset.sum_div]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < L.base.n ∧ x.2 < 4 := by simpa using hx
  by_cases h3 : L.base.kind x.1 x.2 = 3
  · have k3 : L.wmesh.kind x.1 x.2 = 3 := h3
    have k3' : L.mesh.kind x.1 x.2 = 3 := h3
    obtain ⟨r1, r2⟩ := (L.facts h hk).rim x.2 hi h3
    simp only [Adm.rim, k3, k3', ite_true]
    have ce := S.e_cont hk
    have i2 := L.mesh.int_on hi (ce.mul ce)
    simp only [Pi.mul_apply] at i2
    have e : Adm.Sd L.wmesh (fun k z => S.e k z * S.e k z) x.1 x.2 = ∫ t in DivTri.T0,
        2 * (L.wf x.1 x.2 : ℝ) *
          (S.e x.1 (L.mesh.on x.1 x.2 t) * S.e x.1 (L.mesh.on x.1 x.2 t)) := by
      rw [Adm.Sd, face, fi]
      refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
      have f := r2 t
      change dot _ (cross (pt (L.wmesh.fQ x.1 x.2) - pt (L.wmesh.fP x.1 x.2))
        (pt (L.wmesh.fR x.1 x.2) - pt (L.wmesh.fP x.1 x.2))) (L.mesh.on x.1 x.2 t) = _ at f
      change dot (Adm.fld L.wmesh (fun k z => S.e k z * S.e k z) x.1) _ (L.mesh.on x.1 x.2 t) = _
      simp only [dot, Adm.fld] at f ⊢
      linear_combination (S.e x.1 (L.mesh.on x.1 x.2 t) * S.e x.1 (L.mesh.on x.1 x.2 t)) * f
    rw [e, ← integral_div]
    refine setIntegral_mono (i2.const_mul _) ((i2.const_mul _).div_const 4) fun t => ?_
    have sq0 := mul_self_nonneg (S.e x.1 (L.mesh.on x.1 x.2 t))
    have : (L.mesh.h x.1 x.2 : ℝ) = L.base.h x.1 x.2 := rfl
    simp only [this]
    nlinarith [mul_le_mul_of_nonneg_right r1 sq0]
  · have k3 : L.wmesh.kind x.1 x.2 ≠ 3 := h3
    have k3' : L.mesh.kind x.1 x.2 ≠ 3 := h3
    have i0 : (L.wmesh.inflow x.1 x.2 : ℝ) = 0 := by simp [LawMesh.wmesh]
    simp only [Adm.rim, k3, k3', ite_false, i0, mul_zero, zero_mul, integral_zero, ite_self,
      zero_div, le_refl]

/-- **The changed coefficient costs at most** a quarter of the exchange, and `extra` per volume. -/
lemma defectE_le (h : L.ok = true) : S.defectE ≤ L.mesh.exch S.e S.e / 4 +
    ((∑ k ∈ Finset.range L.base.n, L.vol k * L.extra k : ℚ) : ℝ) := by
  have i2 : ∀ k < L.base.n, IntegrableOn (fun z => 3 * (L.wd k : ℝ) * S.e k z ^ 2 +
      2 * S.e k z * ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z) (L.mesh.T k) := by
    intro k hk
    have a := L.mesh.int_sum fun j => L.mesh.int_mul (S.int_ed hk j) (L.wmesh.s k j)
    have b := (a.continuousOn_mul (S.e_cont hk) (L.mesh.T_compact k)).const_mul 2
    refine IntegrableOn.congr_fun ((L.mesh.int_cont (((S.e_cont hk).pow 2).const_smul
      (3 * (L.wd k : ℝ)))).add b) (fun z _ => ?_) (L.mesh.T_meas k)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have i3 : ∀ k, IntegrableOn (fun _ : P3 => (L.extra k : ℝ)) (L.mesh.T k) := fun k =>
    L.mesh.int_cont continuousOn_const
  have vol : ∀ k < L.base.n, ((L.vol k * L.extra k : ℚ) : ℝ) =
      ∫ _ in L.mesh.T k, (L.extra k : ℝ) := by
    intro k hk
    rw [Rat.cast_mul, LawMesh.vol, L.mesh.mulOn_eq (L.mesh.facts (ok_mesh h) hk),
      ← integral_mul_const]
    refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
    simp [Poly3.ev, Poly2.ev, Poly.ev]
  have s := S.second_le h
  rw [S.defectE_eq h, Rat.cast_sum]
  refine le_trans ?_ (add_le_add_left s _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have F := L.facts h hk
  rw [vol k hk, ← integral_add (i2 k hk) (i3 k)]
  have iL : IntegrableOn (fun z => ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z)
      (L.mesh.T k) := by
    refine L.mesh.int_sum fun j => ?_
    simpa only [mul_comm] using L.mesh.int_mul (S.int_ed hk j) (L.mesh.l k j)
  have iD : IntegrableOn (fun z => ((L.m k : ℝ) - (L.law k).k (S.u z)) * S.sl k z -
      ∑ j, Poly3.ev (L.mesh.l k j) z * S.ed k j z) (L.mesh.T k) := by
    refine IntegrableOn.congr_fun ((((S.int_sl hk).const_mul (L.m k : ℝ)).sub
      (S.int_K h hk)).sub iL) (fun z _ => ?_) (L.mesh.T_meas k)
    simp only [Pi.sub_apply]; ring
  refine setIntegral_mono_on iD ((i2 k hk).add (i3 k)) (L.mesh.T_meas k) fun z hz => ?_
  have hκ : |((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z) - (L.law k).k (S.u z)| ≤
      (L.lip k : ℝ) * |S.e k z| + L.dev k := by
    have a := F.near z hz
    have b := ValueLaw.k_lip F.law_ok F.gentle F.lip0 (Poly3.ev (L.uh k) z) (S.u z)
    have c : |Poly3.ev (L.uh k) z - S.u z| = |S.e k z| := abs_sub_comm _ _
    rw [c] at b
    have t := abs_sub_le ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z)
      ((L.law k).k (Poly3.ev (L.uh k) z)) ((L.law k).k (S.u z))
    rw [abs_sub_comm _ ((L.law k).k (Poly3.ev (L.uh k) z))] at t
    linarith
  have G2 : ((L.G2 k : ℚ) : ℝ) = ∑ j, (L.G k j : ℝ) ^ 2 := by
    rw [LawMesh.G2, Fin.sum_univ_three]; push_cast; ring
  have key := LawMesh.pay (p := fun j => S.ed k j z) (ValueLaw.low_le F.law_ok (S.u z)) hκ F.parts
    G2 F.lipG F.devG F.mu0 F.nu0 F.rho0 F.cov0 F.extra0 (F.covers z hz)
  refine le_of_eq_of_le ?_ key
  have u' : ∀ j, S.u' z (E j) = S.ed k j z + L.G k j := fun j => by rw [S.ed_eq]; ring
  simp only [sl, ev_l, u', Fin.sum_univ_three]
  ring

/-- **The error is at most `bound`**: for every solution `u` of the model with the coefficients that
depend on `u`, `Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²)` plus half of the exchange coefficient times the
average of `(u − u_h)²` on each face that exchanges. -/
theorem size_le (h : L.ok = true) : S.size ≤ L.bound := by
  have h1 := S.toPre.energy_le_add (ok_mesh h)
  have h2 := S.defectE_le h
  have e : S.energy = S.size + L.mesh.exch S.e S.e / 2 := by
    have : S.energy = (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
      ((L.m k : ℝ) * ∑ j, S.ed k j z ^ 2 + (L.base.c k : ℝ) * S.e k z ^ 2)) +
        L.mesh.exch S.e S.e := rfl
    rw [this, size]; ring
  have b1 : (L.mesh.eta2 : ℝ) ≤ L.mesh.eta2Par := by exact_mod_cast L.mesh.eta2_le_eta2Par
  have b2 : 2 * ((∑ k ∈ Finset.range L.base.n, L.vol k * L.extra k : ℚ) : ℝ) ≤ L.extraUp := by
    have : 2 * ∑ k ∈ Finset.range L.base.n, L.vol k * L.extra k ≤ L.extraUp := by
      rw [LawMesh.extraUp, Par.sum_range, Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _
    exact_mod_cast this
  rw [LawMesh.bound, Rat.cast_add]
  linarith

end LawSol

end HyperTet

end Englib
