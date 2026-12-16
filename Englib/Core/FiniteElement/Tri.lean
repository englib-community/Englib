/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Tri
public import Englib.Core.Parallel

/-!
# A proved bound on the error of finite elements on a triangle mesh (Prager–Synge)

The model: on a region made of triangles, `−div (a ∇u) + c u = f`, with `a > 0` and `c ≥ 0`
constant on each triangle and `f` a polynomial on each triangle. Each side on the edge of the
region is either *insulated* (nothing flows across it) or *fixed* (`u = g` there, with `g` a
polynomial).

A solver gives an approximation `u_h`, a polynomial on each triangle, and a *balanced flux*
`σ`, also a polynomial on each triangle. The checker verifies, exactly with fractions:
* each triangle has its corners counterclockwise, `a > 0`, `c ≥ 0`;
* balance: `f + div σ − c u_h = 0` on each triangle;
* on a side shared by two triangles: the two triangles meet corner to corner, `u_h` is the same
  on both, and so is the flow of `σ` across the side;
* on an insulated side, no flow of `σ` across it; on a fixed side, `u_h = g`.

Then, for the true solution `u`, whatever it is, the error in energy
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `η² = Σ ∫ |σ − a ∇u_h|² / a`, a fraction
computed exactly (`energy_le`).

What "the true solution" means here (`Sol`): `u` is continuous on each triangle, has a
derivative inside each triangle, its slope has finite energy, `u = g` on the fixed sides, and it
satisfies the model in the usual *weak* sense (`Sol.weak`). The slope may blow up near corners
and sides, and may jump from one triangle to the next.

What is not checked: that the triangles do not overlap and cover the intended region once (the
sums run over the triangles as given); that the model fits a real problem. One-group diffusion,
heat conduction and the like are simplifications: this says nothing about a real device or its
safety.

## Main definitions

* `HyperTri.Mesh`: the data; `Mesh.ok`: the exact checks; `Mesh.eta2`: the bound.
* `HyperTri.Mesh.eta2Up`: the bound with each term rounded up to short fractions, as checkers
  compute it (`Mesh.eta2_le_eta2Up`).
* `HyperTri.Sol`: a true solution of the model on the mesh.

## Main statements

* `HyperTri.Sol.energy_le`: **the error in energy is at most `eta2`**.

## Summary

- Contents: error bounds for finite elements on triangle meshes
- Results: **the error in energy is at most a number the checker computes exactly**, whatever the
  true solution; its slope may blow up near corners
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

open Poly2 DivTri PolyTri

namespace HyperTri

/-- The next corner of a triangle: `0 → 1 → 2 → 0`. Side `i` goes from corner `i` to corner
`nx i`. -/
def nx (i : ℕ) : ℕ := if i = 2 then 0 else i + 1

/-- A finite element result on a mesh of `n` triangles. Triangle `k` has corners `p k 0`,
`p k 1`, `p k 2` (counterclockwise). Its side `i` (from corner `i` to corner `nx i`) is of kind
`0` (shared with side `(nbr k i).2` of triangle `(nbr k i).1`), `1` (insulated) or `2` (fixed). -/
structure Mesh where
  /-- Number of triangles. -/
  n : ℕ
  /-- Corner `i` of triangle `k`. -/
  p : ℕ → ℕ → ℚ × ℚ
  /-- Coefficient `a` (for example a conductivity or diffusion coefficient), per triangle. -/
  a : ℕ → ℚ
  /-- Coefficient `c` (for example an absorption), per triangle. -/
  c : ℕ → ℚ
  /-- Source `f`, a polynomial per triangle. -/
  f : ℕ → List (List ℚ)
  /-- The approximate solution `u_h`, a polynomial per triangle. -/
  uh : ℕ → List (List ℚ)
  /-- The balanced flux `σ`, part along `x`, a polynomial per triangle. -/
  sx : ℕ → List (List ℚ)
  /-- The balanced flux `σ`, part along `y`, a polynomial per triangle. -/
  sy : ℕ → List (List ℚ)
  /-- The value `g` on the fixed sides. -/
  g : List (List ℚ)
  /-- The other side, for a shared side: (triangle, side). -/
  nbr : ℕ → ℕ → ℕ × ℕ
  /-- Kind of side: 0 shared, 1 insulated, 2 fixed. -/
  kind : ℕ → ℕ → ℕ
  /-- A load on the slope, part along `x`, per triangle (usually 0): the model becomes
  `−div (a ∇u − F) + c u = f`, with `F = (fx, fy)`. It is used to bound averages of the slope. -/
  fx : ℕ → List (List ℚ)
  /-- A load on the slope, part along `y`, per triangle (usually 0). -/
  fy : ℕ → List (List ℚ)

namespace Mesh

variable (M : Mesh)

/-- Twice the signed area of a triangle, with fractions. -/
def Jq (P0 P1 P2 : ℚ × ℚ) : ℚ := (P1.1 - P0.1) * (P2.2 - P0.2) - (P2.1 - P0.1) * (P1.2 - P0.2)

/-- Difference of two polynomials. -/
def sub2 (p r : List (List ℚ)) : List (List ℚ) := add p (smul (-1) r)

/-- Every coefficient of a polynomial in one variable is 0. -/
def z1 (q : List ℚ) : Bool := q.all (· == 0)

/-- The flow of `(sx, sy)` across the side from `P` to `Q`, per unit of `t`:
`sx (Q.2 − P.2) − sy (Q.1 − P.1)` at `P + t (Q − P)`, as a polynomial in `t`. -/
def flux (P Q : ℚ × ℚ) (sx sy : List (List ℚ)) : List ℚ :=
  Poly.add (Poly.smul (Q.2 - P.2) (onSide P Q sx)) (Poly.smul (-(Q.1 - P.1)) (onSide P Q sy))

/-- The flux minus the load on the slope, `ρ = σ − F`, part along `x`: what must balance and
flow continuously. -/
def rx (k : ℕ) : List (List ℚ) := sub2 (M.sx k) (M.fx k)

/-- `ρ = σ − F`, part along `y`. -/
def ry (k : ℕ) : List (List ℚ) := sub2 (M.sy k) (M.fy k)

/-- The checks on side `i` of triangle `k`, by kind. -/
def sideOk (k i : ℕ) : Bool :=
  let P := M.p k i
  let Q := M.p k (nx i)
  if M.kind k i = 0 then
    let k' := (M.nbr k i).1
    let i' := (M.nbr k i).2
    decide (k' < M.n) && decide (i' < 3) && decide (M.nbr k' i' = (k, i)) &&
      decide (M.kind k' i' = 0) && decide (M.p k' i' = Q) && decide (M.p k' (nx i') = P) &&
      z1 (onSide P Q (sub2 (M.uh k) (M.uh k'))) &&
      z1 (flux P Q (sub2 (M.rx k) (M.rx k')) (sub2 (M.ry k) (M.ry k')))
  else if M.kind k i = 1 then z1 (flux P Q (M.rx k) (M.ry k))
  else if M.kind k i = 2 then z1 (onSide P Q (sub2 (M.uh k) M.g))
  else false

/-- Balance on triangle `k`: `f + div σ − c u_h`, which must be 0. -/
def bal (k : ℕ) : List (List ℚ) :=
  add (add (M.f k) (add (dx (M.rx k)) (dy (M.ry k)))) (smul (-M.c k) (M.uh k))

/-- The checks on triangle `k`. -/
def triOk (k : ℕ) : Bool :=
  decide (0 < Jq (M.p k 0) (M.p k 1) (M.p k 2)) && decide (0 < M.a k) && decide (0 ≤ M.c k) &&
    isZero (M.bal k) && M.sideOk k 0 && M.sideOk k 1 && M.sideOk k 2

/-- All the checks. -/
def ok : Bool := (List.range M.n).all M.triOk

/-- `ok` checked on several cores (`Par.all`): the same answer (`okPar_eq`). -/
def okPar : Bool := Par.all M.triOk (List.range M.n)

theorem okPar_eq : M.okPar = M.ok := Par.all_eq _ _

/-- The mismatch `σ − a ∇u_h` on triangle `k`, part along `x`. -/
def tx (k : ℕ) : List (List ℚ) := sub2 (M.sx k) (smul (M.a k) (dx (M.uh k)))

/-- The mismatch `σ − a ∇u_h` on triangle `k`, part along `y`. -/
def ty (k : ℕ) : List (List ℚ) := sub2 (M.sy k) (smul (M.a k) (dy (M.uh k)))

/-- `|σ − a ∇u_h|² / a` on triangle `k`. -/
def q (k : ℕ) : List (List ℚ) :=
  smul (1 / M.a k) (add (mul (M.tx k) (M.tx k)) (mul (M.ty k) (M.ty k)))

/-- **The bound** `η² = Σ ∫ |σ − a ∇u_h|² / a` over the triangles, computed with fractions. -/
def eta2 : ℚ := ∑ k ∈ Finset.range M.n, intTri (M.q k) (M.p k 0) (M.p k 1) (M.p k 2)

/-- How many significant bits each triangle's share of `eta2` keeps in `eta2Up`. -/
def etaBits : ℕ := 64

/-- `x` rounded up to a multiple of a power of two, keeping about `etaBits` significant bits:
a short fraction at least `x`. Any power of two would be sound (`le_upBits`); this one keeps the
relative excess below about `2 ^ (-etaBits)`. -/
def upBits (x : ℚ) : ℚ :=
  let s : ℚ := 2 ^ (etaBits + x.den.log2 - x.num.natAbs.log2)
  (⌈x * s⌉ : ℚ) / s

lemma le_upBits (x : ℚ) : x ≤ upBits x := by
  unfold upBits
  have hs : (0 : ℚ) < 2 ^ (etaBits + x.den.log2 - x.num.natAbs.log2) := by positivity
  rw [le_div_iff₀ hs]
  exact Int.le_ceil _

/-- **The bound as the checker computes it**: `eta2` with each triangle's share rounded up by
`upBits` before the sum. The exact sum has a denominator that grows with every triangle, so its
cost grows with the square of their number; this one keeps short fractions. It is at least
`eta2` (`eta2_le_eta2Up`), so a claim `eta2Up ≤ tol²` proves `eta2 ≤ tol²`. -/
def eta2Up : ℚ :=
  ∑ k ∈ Finset.range M.n, upBits (intTri (M.q k) (M.p k 0) (M.p k 1) (M.p k 2))

theorem eta2_le_eta2Up : M.eta2 ≤ M.eta2Up :=
  Finset.sum_le_sum fun _ _ => le_upBits _

/-- `eta2Up` computed on several cores (`Par.sum`): the same fraction (`eta2Par_eq`). -/
def eta2Par : ℚ :=
  Par.sum (fun k => upBits (intTri (M.q k) (M.p k 0) (M.p k 1) (M.p k 2))) (List.range M.n)

theorem eta2Par_eq : M.eta2Par = M.eta2Up := Par.sum_range _ _

/-! ### What the checks say, for real numbers -/

/-- Triangle `k`, closed. -/
noncomputable def T (k : ℕ) : Set (ℝ × ℝ) := tri (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2))

/-- The inside of triangle `k`. -/
noncomputable def TO (k : ℕ) : Set (ℝ × ℝ) := triO (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2))

/-- The point at position `t` along side `i` of triangle `k` (`t = 0` at corner `i`, `t = 1` at
corner `nx i`). -/
noncomputable def seg (k i : ℕ) (t : ℝ) : ℝ × ℝ :=
  pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i))

lemma ev_sub2 (p r : List (List ℚ)) (z : ℝ × ℝ) : Poly2.ev (sub2 p r) z = ev p z - ev r z := by
  simp [sub2, ev_add, ev_smul]; ring

lemma ev_z1 {q : List ℚ} (h : z1 q = true) (t : ℝ) : Poly.ev q t = 0 :=
  ev_eq_zero_of_isZero1 q h t

lemma ev_flux (P Q : ℚ × ℚ) (sx sy : List (List ℚ)) (t : ℝ) :
    Poly.ev (flux P Q sx sy) t = ev sx (pt P + t • (pt Q - pt P)) * ((Q.2 - P.2 : ℚ) : ℝ) -
      ev sy (pt P + t • (pt Q - pt P)) * ((Q.1 - P.1 : ℚ) : ℝ) := by
  simp only [flux, Poly.ev_add, Poly.ev_smul, ev_onSide]
  push_cast
  ring

/-- What `ok` says about one side, for real numbers. -/
structure SideFacts (k i : ℕ) : Prop where
  kind_le : M.kind k i ≤ 2
  nbr_lt : M.kind k i = 0 → (M.nbr k i).1 < M.n ∧ (M.nbr k i).2 < 3
  nbr_nbr : M.kind k i = 0 → M.nbr (M.nbr k i).1 (M.nbr k i).2 = (k, i)
  nbr_kind : M.kind k i = 0 → M.kind (M.nbr k i).1 (M.nbr k i).2 = 0
  nbr_P : M.kind k i = 0 → M.p (M.nbr k i).1 (M.nbr k i).2 = M.p k (nx i)
  nbr_Q : M.kind k i = 0 → M.p (M.nbr k i).1 (nx (M.nbr k i).2) = M.p k i
  nbr_uh : M.kind k i = 0 → ∀ t : ℝ,
    ev (M.uh k) (M.seg k i t) = ev (M.uh (M.nbr k i).1) (M.seg k i t)
  nbr_flux : M.kind k i = 0 → ∀ t : ℝ,
    (ev (M.rx k) (M.seg k i t) - ev (M.rx (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (nx i)).2 - (M.p k i).2 : ℚ) -
      (ev (M.ry k) (M.seg k i t) - ev (M.ry (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (nx i)).1 - (M.p k i).1 : ℚ) = 0
  ins : M.kind k i = 1 → ∀ t : ℝ,
    ev (M.rx k) (M.seg k i t) * ((M.p k (nx i)).2 - (M.p k i).2 : ℚ) -
      ev (M.ry k) (M.seg k i t) * ((M.p k (nx i)).1 - (M.p k i).1 : ℚ) = 0
  fix : M.kind k i = 2 → ∀ t : ℝ, ev (M.uh k) (M.seg k i t) = ev M.g (M.seg k i t)

lemma sideFacts {k i : ℕ} (h : M.sideOk k i = true) : M.SideFacts k i := by
  unfold sideOk at h
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5, fun _ => h6,
      fun _ t => ?_, fun _ t => ?_, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
    · have := ev_z1 h7 t
      rw [ev_onSide, ev_sub2] at this
      exact sub_eq_zero.1 this
    · have := ev_z1 h8 t
      rw [ev_flux, ev_sub2, ev_sub2] at this
      exact this
  · by_cases h1 : M.kind k i = 1
    · rw [ite_eq_right h0, ite_eq_left h1] at h
      refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun _ t => ?_, fun h => absurd h (by omega)⟩
      have := ev_z1 h t
      rw [ev_flux] at this
      exact this
    · by_cases h2 : M.kind k i = 2
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at h
        refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h1, fun _ t => ?_⟩
        have := ev_z1 h t
        rw [ev_onSide, ev_sub2] at this
        exact sub_eq_zero.1 this
      · simp [h0, h1, h2] at h

/-- What `ok` says about one triangle, for real numbers. -/
structure TriFacts (k : ℕ) : Prop where
  J_pos : 0 < J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2))
  a_pos : (0 : ℝ) < M.a k
  c_nonneg : (0 : ℝ) ≤ M.c k
  bal : ∀ z, ev (M.f k) z + (ev (dx (M.rx k)) z + ev (dy (M.ry k)) z) - M.c k * ev (M.uh k) z = 0
  side : ∀ i < 3, M.SideFacts k i

lemma triFacts {k : ℕ} (h : M.triOk k = true) : M.TriFacts k := by
  simp only [triOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hJ, ha⟩, hc⟩, hb⟩, s0⟩, s1⟩, s2⟩ := h
  refine ⟨?_, by exact_mod_cast ha, by exact_mod_cast hc, fun z => ?_, fun i hi => ?_⟩
  · have e : J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) =
        ((Jq (M.p k 0) (M.p k 1) (M.p k 2) : ℚ) : ℝ) := by
      simp only [J, Jq, pt]; push_cast; ring
    rw [e]; exact_mod_cast hJ
  · have := ev_eq_zero_of_isZero _ hb z
    simp only [bal, ev_add, ev_smul] at this
    push_cast at this
    linarith
  · interval_cases i
    · exact M.sideFacts s0
    · exact M.sideFacts s1
    · exact M.sideFacts s2

lemma facts (h : M.ok = true) {k : ℕ} (hk : k < M.n) : M.TriFacts k := by
  simp only [ok, List.all_eq_true, List.mem_range] at h
  exact M.triFacts (h k hk)

/-! ### Tools for the proof -/

/-- The derivative of the polynomial `p` at `z`, as a linear map. -/
noncomputable def dP (p : List (List ℚ)) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  Poly2.ev (dx p) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Poly2.ev (dy p) z • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma dP_10 (p : List (List ℚ)) (z : ℝ × ℝ) : dP p z (1, 0) = Poly2.ev (dx p) z := by simp [dP]

lemma dP_01 (p : List (List ℚ)) (z : ℝ × ℝ) : dP p z (0, 1) = Poly2.ev (dy p) z := by simp [dP]

lemma T_compact (k : ℕ) : IsCompact (M.T k) := tri_compact _ _ _

lemma T_meas (k : ℕ) : MeasurableSet (M.T k) := (M.T_compact k).isClosed.measurableSet

lemma int_cont {k : ℕ} {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (M.T k)) : IntegrableOn h (M.T k) :=
  hh.integrableOn_compact (M.T_compact k)

lemma int_mul {k : ℕ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (M.T k)) (p : List (List ℚ)) :
    IntegrableOn (fun z => h z * Poly2.ev p z) (M.T k) :=
  hh.mul_continuousOn (Poly2.continuous_ev p).continuousOn (M.T_compact k)

/-- **Turning the side around changes the sign of the flow.** -/
lemma side_rev (F G : ℝ × ℝ → ℝ) (P Q : ℝ × ℝ) : side F G Q P = -side F G P Q := by
  have e : ∀ t : ℝ, Q + t • (P - Q) = P + (1 - t) • (Q - P) := by
    intro t; ext <;> simp <;> ring
  simp only [side, e]
  rw [← intervalIntegral.integral_neg]
  have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => -(F (P + t • (Q - P)) * (Q.2 - P.2) - G (P + t • (Q - P)) * (Q.1 - P.1))) 1
  simp only [sub_zero, sub_self] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma nx_lt {i : ℕ} (hi : i < 3) : nx i < 3 := by
  unfold nx; split_ifs <;> omega

end Mesh

/-! ### The true solution -/

/-- Test functions for the weak form: one function `v k` per triangle, continuous on the closed
triangle, with a derivative `v' k` inside whose parts have finite integral and finite energy,
taking the same values on both sides of a shared side, and `0` on the fixed sides. -/
structure Adm (M : Mesh) (v : ℕ → ℝ × ℝ → ℝ) (v' : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) : Prop where
  cont : ∀ k < M.n, ContinuousOn (v k) (M.T k)
  diff : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt (v k) (v' k z) z
  intx : ∀ k < M.n, IntegrableOn (fun z => v' k z (1, 0)) (M.T k)
  inty : ∀ k < M.n, IntegrableOn (fun z => v' k z (0, 1)) (M.T k)
  sqx : ∀ k < M.n, IntegrableOn (fun z => v' k z (1, 0) ^ 2) (M.T k)
  sqy : ∀ k < M.n, IntegrableOn (fun z => v' k z (0, 1) ^ 2) (M.T k)
  shared : ∀ k < M.n, ∀ i < 3, M.kind k i = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
    v k (M.seg k i t) = v (M.nbr k i).1 (M.seg k i t)
  fixed : ∀ k < M.n, ∀ i < 3, M.kind k i = 2 → ∀ t ∈ Icc (0 : ℝ) 1, v k (M.seg k i t) = 0

/-- A true solution of the model on the mesh: `u` with derivative `u'`.
* `u` is continuous on each closed triangle and has a derivative inside each triangle (it may
  have a kink where two triangles meet, and its slope may blow up near corners and sides);
* the slope has finite integral and finite energy on each triangle;
* `u = g` on the fixed sides;
* `weak`: the model holds in the weak sense, the usual meaning of a solution of
  `−div (a ∇u) + c u = f` with insulated and fixed sides: for every test function `v`,
  `Σ ∫ (a ∇u · ∇v + c u v) = Σ ∫ f v`. -/
structure Sol (M : Mesh) where
  /-- The true solution. -/
  u : ℝ × ℝ → ℝ
  /-- Its derivative, inside the triangles. -/
  u' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  cont : ∀ k < M.n, ContinuousOn u (M.T k)
  diff : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt u (u' z) z
  intx : ∀ k < M.n, IntegrableOn (fun z => u' z (1, 0)) (M.T k)
  inty : ∀ k < M.n, IntegrableOn (fun z => u' z (0, 1)) (M.T k)
  sqx : ∀ k < M.n, IntegrableOn (fun z => u' z (1, 0) ^ 2) (M.T k)
  sqy : ∀ k < M.n, IntegrableOn (fun z => u' z (0, 1) ^ 2) (M.T k)
  fixed : ∀ k < M.n, ∀ i < 3, M.kind k i = 2 → ∀ t ∈ Icc (0 : ℝ) 1,
    u (M.seg k i t) = Poly2.ev M.g (M.seg k i t)
  weak : ∀ v v', Adm M v v' →
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
        ((M.a k : ℝ) * (u' z (1, 0) * v' k z (1, 0) + u' z (0, 1) * v' k z (0, 1)) +
          (M.c k : ℝ) * u z * v k z) =
      ∑ k ∈ Finset.range M.n, ∫ z in M.T k, (Poly2.ev (M.f k) z * v k z +
        (Poly2.ev (M.fx k) z * v' k z (1, 0) + Poly2.ev (M.fy k) z * v' k z (0, 1)))

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The error `u − u_h` on triangle `k`. -/
noncomputable def e (k : ℕ) (z : ℝ × ℝ) : ℝ := S.u z - Poly2.ev (M.uh k) z

/-- The error in slope along `x` on triangle `k`. -/
noncomputable def ex (k : ℕ) (z : ℝ × ℝ) : ℝ := S.u' z (1, 0) - Poly2.ev (dx (M.uh k)) z

/-- The error in slope along `y` on triangle `k`. -/
noncomputable def ey (k : ℕ) (z : ℝ × ℝ) : ℝ := S.u' z (0, 1) - Poly2.ev (dy (M.uh k)) z

/-- **The error in energy**: `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` over the triangles. -/
noncomputable def energy : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
    ((M.a k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) + (M.c k : ℝ) * S.e k z ^ 2)

lemma e_cont {k : ℕ} (hk : k < M.n) : ContinuousOn (S.e k) (M.T k) :=
  (S.cont k hk).sub (Poly2.continuous_ev _).continuousOn

lemma int_ex {k : ℕ} (hk : k < M.n) : IntegrableOn (S.ex k) (M.T k) :=
  (S.intx k hk).sub (M.int_cont (Poly2.continuous_ev _).continuousOn)

lemma int_ey {k : ℕ} (hk : k < M.n) : IntegrableOn (S.ey k) (M.T k) :=
  (S.inty k hk).sub (M.int_cont (Poly2.continuous_ev _).continuousOn)

lemma int_sq {k : ℕ} {w : ℝ × ℝ → ℝ} (p : List (List ℚ)) (hw : IntegrableOn w (M.T k))
    (hw2 : IntegrableOn (fun z => w z ^ 2) (M.T k)) :
    IntegrableOn (fun z => (w z - Poly2.ev p z) ^ 2) (M.T k) := by
  have h := (hw2.sub ((M.int_mul hw p).const_mul 2)).add
    (M.int_cont (Poly2.continuous_ev (mul p p)).continuousOn)
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  show _ = _
  rw [Pi.add_apply, Pi.sub_apply, ev_mul]
  ring

lemma int_ex2 {k : ℕ} (hk : k < M.n) : IntegrableOn (fun z => S.ex k z ^ 2) (M.T k) :=
  int_sq _ (S.intx k hk) (S.sqx k hk)

lemma int_ey2 {k : ℕ} (hk : k < M.n) : IntegrableOn (fun z => S.ey k z ^ 2) (M.T k) :=
  int_sq _ (S.inty k hk) (S.sqy k hk)

lemma int_lin {k : ℕ} (hk : k < M.n) {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (M.T k))
    (p r : List (List ℚ)) :
    IntegrableOn (fun z => Poly2.ev p z * w z + S.e k z * Poly2.ev r z) (M.T k) := by
  have h := (M.int_mul hw p).add
    (M.int_cont ((S.e_cont hk).mul (Poly2.continuous_ev r).continuousOn))
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- The flow of `σ (u − u_h)` out through side `i` of triangle `k`. -/
noncomputable def Sd (k i : ℕ) : ℝ :=
  side (fun z => Poly2.ev (M.rx k) z * S.e k z) (fun z => Poly2.ev (M.ry k) z * S.e k z)
    (pt (M.p k i)) (pt (M.p k (nx i)))

/-- The divergence theorem for `σ (u − u_h)` on triangle `k`. -/
lemma div_k {k : ℕ} (hk : k < M.n) (hF : M.TriFacts k) :
    ∫ z in M.T k, ((Poly2.ev (dx (M.rx k)) z + Poly2.ev (dy (M.ry k)) z) * S.e k z +
        (Poly2.ev (M.rx k) z * S.ex k z + Poly2.ev (M.ry k) z * S.ey k z)) =
      S.Sd k 0 + S.Sd k 1 + S.Sd k 2 := by
  set U := M.uh k
  set F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    Poly2.ev (M.rx k) z • (S.u' z - Mesh.dP U z) + S.e k z • Mesh.dP (M.rx k) z
  set G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    Poly2.ev (M.ry k) z • (S.u' z - Mesh.dP U z) + S.e k z • Mesh.dP (M.ry k) z
  have v1 : ∀ z, F' z (1, 0) =
      Poly2.ev (M.rx k) z * S.ex k z + S.e k z * Poly2.ev (dx (M.rx k)) z := by
    intro z; simp only [F', add_apply, smul_apply, sub_apply, Mesh.dP_10, smul_eq_mul, ex, U]
  have v2 : ∀ z, F' z (0, 1) =
      Poly2.ev (M.rx k) z * S.ey k z + S.e k z * Poly2.ev (dy (M.rx k)) z := by
    intro z; simp only [F', add_apply, smul_apply, sub_apply, Mesh.dP_01, smul_eq_mul, ey, U]
  have v3 : ∀ z, G' z (1, 0) =
      Poly2.ev (M.ry k) z * S.ex k z + S.e k z * Poly2.ev (dx (M.ry k)) z := by
    intro z; simp only [G', add_apply, smul_apply, sub_apply, Mesh.dP_10, smul_eq_mul, ex, U]
  have v4 : ∀ z, G' z (0, 1) =
      Poly2.ev (M.ry k) z * S.ey k z + S.e k z * Poly2.ev (dy (M.ry k)) z := by
    intro z; simp only [G', add_apply, smul_apply, sub_apply, Mesh.dP_01, smul_eq_mul, ey, U]
  have h := integral_div_tri hF.J_pos
    (F := fun z => Poly2.ev (M.rx k) z * S.e k z) (G := fun z => Poly2.ev (M.ry k) z * S.e k z)
    (F' := F') (G' := G')
    ((Poly2.continuous_ev _).continuousOn.mul (S.e_cont hk))
    ((Poly2.continuous_ev _).continuousOn.mul (S.e_cont hk))
    (fun z hz => (hasFDerivAt_ev (M.rx k) z).mul ((S.diff k hk z hz).sub (hasFDerivAt_ev U z)))
    (fun z hz => (hasFDerivAt_ev (M.ry k) z).mul ((S.diff k hk z hz).sub (hasFDerivAt_ev U z)))
    (by rw [show (fun z => F' z (1, 0)) = _ from funext v1]; exact S.int_lin hk (S.int_ex hk) _ _)
    (by rw [show (fun z => F' z (0, 1)) = _ from funext v2]; exact S.int_lin hk (S.int_ey hk) _ _)
    (by rw [show (fun z => G' z (1, 0)) = _ from funext v3]; exact S.int_lin hk (S.int_ex hk) _ _)
    (by rw [show (fun z => G' z (0, 1)) = _ from funext v4]; exact S.int_lin hk (S.int_ey hk) _ _)
  have e1 : ∫ z in M.T k, ((Poly2.ev (dx (M.rx k)) z + Poly2.ev (dy (M.ry k)) z) * S.e k z +
        (Poly2.ev (M.rx k) z * S.ex k z + Poly2.ev (M.ry k) z * S.ey k z)) =
      ∫ z in M.T k, (F' z (1, 0) + G' z (0, 1)) := by
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    rw [v1, v4]; ring
  rw [e1]
  exact h

/-- On a shared side, the flows out of the two triangles cancel. -/
lemma Sd_pair (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 3) (h0 : M.kind k i = 0) :
    S.Sd k i + S.Sd (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have F := (M.facts h hk).side i hi
  set k' := (M.nbr k i).1
  set i' := (M.nbr k i).2
  have e2 : S.Sd k' i' =
      -side (fun z => Poly2.ev (M.rx k') z * S.e k' z) (fun z => Poly2.ev (M.ry k') z * S.e k' z)
        (pt (M.p k i)) (pt (M.p k (nx i))) := by
    rw [Sd, F.nbr_P h0, F.nbr_Q h0, Mesh.side_rev]
  have e1 : S.Sd k i =
      side (fun z => Poly2.ev (M.rx k') z * S.e k' z) (fun z => Poly2.ev (M.ry k') z * S.e k' z)
        (pt (M.p k i)) (pt (M.p k (nx i))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hu := F.nbr_uh h0 t
    have hf := F.nbr_flux h0 t
    simp only [Mesh.seg] at hu hf
    set z := pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i))
    have he : S.e k z = S.e k' z := by simp only [e, hu, k']
    simp only [he]
    simp only [pt] at hf ⊢
    push_cast at hf
    linear_combination (S.e k' z) * hf
  rw [e1, e2]; ring

/-- On an insulated or a fixed side, the flow of `σ (u − u_h)` is 0. -/
lemma Sd_zero (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 3) (h0 : M.kind k i ≠ 0) :
    S.Sd k i = 0 := by
  have F := (M.facts h hk).side i hi
  rw [Sd, side]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
  rw [uIcc_of_le zero_le_one] at ht
  have hk12 : M.kind k i = 1 ∨ M.kind k i = 2 := by have := F.kind_le; omega
  rcases hk12 with h1 | h2
  · have hf := F.ins h1 t
    simp only [Mesh.seg] at hf
    set z := pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i))
    simp only [pt] at hf ⊢
    push_cast at hf
    linear_combination (S.e k z) * hf
  · have h3 : S.e k (M.seg k i t) = 0 := by
      rw [e, S.fixed k hk i hi h2 t ht, F.fix h2 t, sub_self]
    simp only [Mesh.seg] at h3
    simp only [h3, mul_zero, zero_mul, sub_zero]

/-- **The flows of `σ (u − u_h)` through all the sides add up to 0.** -/
lemma sides_zero (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2) = 0 := by
  have e : ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 3, S.Sd x.1 x.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_range_succ]
  rw [e]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 3, x.1 < M.n ∧ x.2 < 3 := by
    intro x hx; simpa using hx
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 3,
      S.Sd x.1 x.2 + S.Sd (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x).1
        (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x).2 = 0 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · rw [ite_eq_left h0]; exact S.Sd_pair h hk hi h0
    · rw [ite_eq_right h0, S.Sd_zero h hk hi h0, add_zero]
  refine Finset.sum_involution (fun x _ => if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x)
    g1 (fun x hx hne heq => hne ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have := g1 x hx
    rw [heq] at this
    linarith
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).side x.2 hi
      rw [ite_eq_left h0]
      simpa using F.nbr_lt h0
    · rw [ite_eq_right h0]; exact hx
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).side x.2 hi
      simp only [ite_eq_left h0, F.nbr_kind h0, F.nbr_nbr h0, ite_true]
    · simp only [ite_eq_right h0]

/-- The weak form, used with the error `u − u_h` as the test function. -/
lemma weak_e (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
        ((M.a k : ℝ) * (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z) +
          (M.c k : ℝ) * S.u z * S.e k z) =
      ∑ k ∈ Finset.range M.n, ∫ z in M.T k, (Poly2.ev (M.f k) z * S.e k z +
        (Poly2.ev (M.fx k) z * S.ex k z + Poly2.ev (M.fy k) z * S.ey k z)) := by
  have w1 : ∀ k z, (S.u' z - Mesh.dP (M.uh k) z) (1, 0) = S.ex k z := by
    intro k z; simp only [sub_apply, Mesh.dP_10, ex]
  have w2 : ∀ k z, (S.u' z - Mesh.dP (M.uh k) z) (0, 1) = S.ey k z := by
    intro k z; simp only [sub_apply, Mesh.dP_01, ey]
  have adm : Adm M (fun k => S.e k) (fun k z => S.u' z - Mesh.dP (M.uh k) z) := by
    refine ⟨fun k hk => S.e_cont hk,
      fun k hk z hz => (S.diff k hk z hz).sub (hasFDerivAt_ev (M.uh k) z), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp only [w1]; exact S.int_ex hk
    · intro k hk; simp only [w2]; exact S.int_ey hk
    · intro k hk; simp only [w1]; exact S.int_ex2 hk
    · intro k hk; simp only [w2]; exact S.int_ey2 hk
    · intro k hk i hi h0 t _
      simp only [e, ((M.facts h hk).side i hi).nbr_uh h0 t]
    · intro k hk i hi h2 t ht
      simp only [e, S.fixed k hk i hi h2 t ht, ((M.facts h hk).side i hi).fix h2 t, sub_self]
  have := S.weak _ _ adm
  simpa only [w1, w2] using this

/-- **The error in energy is at most `η²`**: if the checks pass (`ok`), then for the true
solution `u`, whatever it is, `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ eta2`. -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  -- The parts, per triangle.
  set W : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z) +
      (M.c k : ℝ) * S.u z * S.e k z
  set D : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (Poly2.ev (dx (M.rx k)) z + Poly2.ev (dy (M.ry k)) z) * S.e k z +
      (Poly2.ev (M.rx k) z * S.ex k z + Poly2.ev (M.ry k) z * S.ey k z)
  set τ : ℕ → ℝ × ℝ → ℝ := fun k z =>
    S.ex k z * Poly2.ev (M.tx k) z + S.ey k z * Poly2.ev (M.ty k) z
  set En : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) + (M.c k : ℝ) * S.e k z ^ 2
  set fe : ℕ → ℝ × ℝ → ℝ := fun k z => Poly2.ev (M.f k) z * S.e k z +
    (Poly2.ev (M.fx k) z * S.ex k z + Poly2.ev (M.fy k) z * S.ey k z)
  have tx_ev : ∀ k z, Poly2.ev (M.tx k) z =
      Poly2.ev (M.sx k) z - (M.a k : ℝ) * Poly2.ev (dx (M.uh k)) z := by
    intro k z; simp [Mesh.tx, Mesh.ev_sub2, ev_smul]
  have ty_ev : ∀ k z, Poly2.ev (M.ty k) z =
      Poly2.ev (M.sy k) z - (M.a k : ℝ) * Poly2.ev (dy (M.uh k)) z := by
    intro k z; simp [Mesh.ty, Mesh.ev_sub2, ev_smul]
  -- Integrability.
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.T k) := fun k hk =>
    (((S.int_ex2 hk).add (S.int_ey2 hk)).const_mul _).add
      ((M.int_cont ((S.e_cont hk).pow 2)).const_mul _)
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.T k) := fun k hk =>
    (M.int_mul (S.int_ex hk) _).add (M.int_mul (S.int_ey hk) _)
  have iD : ∀ k < M.n, IntegrableOn (D k) (M.T k) := fun k hk => by
    have h1 := M.int_cont (((Poly2.continuous_ev (dx (M.rx k))).add
      (Poly2.continuous_ev (dy (M.ry k)))).continuousOn.mul (S.e_cont hk))
    have h2 := (M.int_mul (S.int_ex hk) (M.rx k)).add (M.int_mul (S.int_ey hk) (M.ry k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, D]; ring
  have ife : ∀ k < M.n, IntegrableOn (fe k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((Poly2.continuous_ev (M.f k)).continuousOn.mul (S.e_cont hk))
    have h2 := (M.int_mul (S.int_ex hk) (M.fx k)).add (M.int_mul (S.int_ey hk) (M.fy k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, fe]; ring
  have iq : ∀ k, IntegrableOn (fun z => Poly2.ev (M.q k) z) (M.T k) := fun k =>
    M.int_cont (Poly2.continuous_ev _).continuousOn
  -- The identity `En = (W − f e) − D + τ`, from the balance.
  have ident : ∀ k < M.n, ∀ z, En k z = (W k z - fe k z) - D k z + τ k z := by
    intro k hk z
    have hb := (M.facts h hk).bal z
    have r1 : Poly2.ev (M.rx k) z = Poly2.ev (M.sx k) z - Poly2.ev (M.fx k) z := Mesh.ev_sub2 _ _ _
    have r2 : Poly2.ev (M.ry k) z = Poly2.ev (M.sy k) z - Poly2.ev (M.fy k) z := Mesh.ev_sub2 _ _ _
    simp only [En, W, fe, D, τ, tx_ev, ty_ev, r1, r2, ex, ey, e] at hb ⊢
    linear_combination (S.u z - Poly2.ev (M.uh k) z) * hb
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine ((((iEn k hk).add (iD k hk)).sub (iτ k hk)).add (ife k hk)).congr_fun
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, ident k hk z]; ring
  -- The energy is the sum of the integrals of `τ`.
  have hD : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, D k z = 0 := by
    rw [← S.sides_zero h]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact S.div_k (Finset.mem_range.1 hk) (M.facts h (Finset.mem_range.1 hk))
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ z in M.T k, W k z) - ∫ z in M.T k, fe k z) = 0 := by
    rw [Finset.sum_sub_distrib, S.weak_e h, sub_self]
  have hE : S.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, τ k z := by
    have : ∀ k ∈ Finset.range M.n, ∫ z in M.T k, En k z =
        ((∫ z in M.T k, W k z) - ∫ z in M.T k, fe k z) - (∫ z in M.T k, D k z) +
          ∫ z in M.T k, τ k z := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun z => W k z - fe k z) (M.T k) := (iW k hk).sub (ife k hk)
      have h1 : IntegrableOn (fun z => W k z - fe k z - D k z) (M.T k) := h0.sub (iD k hk)
      calc ∫ z in M.T k, En k z = ∫ z in M.T k, ((W k z - fe k z - D k z) + τ k z) :=
            setIntegral_congr_fun (M.T_meas k) fun z _ => ident k hk z
        _ = (∫ z in M.T k, (W k z - fe k z - D k z)) + ∫ z in M.T k, τ k z :=
            integral_add h1 (iτ k hk)
        _ = ((∫ z in M.T k, (W k z - fe k z)) - ∫ z in M.T k, D k z) + ∫ z in M.T k, τ k z := by
            rw [integral_sub h0 (iD k hk)]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [energy, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf,
      hD]
    ring
  -- Each `τ` is at most half of `q` plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ z in M.T k, τ k z ≤
      (∫ z in M.T k, Poly2.ev (M.q k) z) / 2 + (∫ z in M.T k, En k z) / 2 := by
    intro k hk
    have F := M.facts h hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((iq k).div_const 2) ((iEn k hk).div_const 2)]
    refine setIntegral_mono (iτ k hk) (((iq k).div_const 2).add ((iEn k hk).div_const 2))
      fun z => ?_
    have hq : Poly2.ev (M.q k) z = 1 / (M.a k : ℝ) *
        (Poly2.ev (M.tx k) z ^ 2 + Poly2.ev (M.ty k) z ^ 2) := by
      simp [Mesh.q, ev_smul, ev_add, ev_mul, sq]
    have ha := F.a_pos
    have hc := F.c_nonneg
    set A : ℝ := (M.a k : ℝ)
    set X := Poly2.ev (M.tx k) z
    set Y := Poly2.ev (M.ty k) z
    have key : 1 / A * (X ^ 2 + Y ^ 2) / 2 + (A * (S.ex k z ^ 2 + S.ey k z ^ 2) +
        (M.c k : ℝ) * S.e k z ^ 2) / 2 - (S.ex k z * X + S.ey k z * Y) =
        ((X - A * S.ex k z) ^ 2 + (Y - A * S.ey k z) ^ 2) / (2 * A) +
          (M.c k : ℝ) * S.e k z ^ 2 / 2 := by
      field_simp; ring
    have pos : 0 ≤ ((X - A * S.ex k z) ^ 2 + (Y - A * S.ey k z) ^ 2) / (2 * A) +
        (M.c k : ℝ) * S.e k z ^ 2 / 2 :=
      add_nonneg (div_nonneg (by positivity) (by positivity))
        (div_nonneg (mul_nonneg hc (sq_nonneg _)) zero_le_two)
    simp only [τ, En, hq]
    linarith
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Poly2.ev (M.q k) z := by
    rw [Mesh.eta2, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (integral_tri _ (M.facts h (Finset.mem_range.1 hk)).J_pos).symm
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [← hE, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hη] at hsum
  have : S.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, En k z := rfl
  rw [← this] at hsum
  linarith

end Sol

end HyperTri

end Englib
