/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Poly2
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Error bounds for finite elements on a rectangular plate (Prager–Synge in 2D)

The model: `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on a rectangle. Each of the four edges is either
**held** (`u = g`, a given polynomial) or **insulated** (no flow across it: `∂u/∂n = 0`). It
describes steady heat in a plate with a heat source, a stretched membrane under a pressure, or
the stress function of a bar in torsion (`c = 0`); one-group neutron diffusion with a source, a
cooling fin, or a membrane on an elastic support (`c > 0`). Here `a > 0` and `c ≥ 0` are
constants and `f` is a polynomial.

The rectangle is cut into a grid of cells `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁]`. A finite element program gives
its solution `u_h` as one polynomial per cell (bilinear, biquadratic, …). The checker also needs
a **balanced flux** `σ = (σx, σy)`, one polynomial pair per cell, that the producer builds. The
checker tests, exactly with fractions:

1. `u_h` is continuous across every inner edge and equals `g` on the held outer edges.
2. `σ` balances the load exactly in every cell: `∂σx/∂x + ∂σy/∂y = c u_h − f`.
3. The normal part of `σ` is continuous across every inner edge (`σx` across vertical edges,
   `σy` across horizontal ones), and is 0 on the insulated outer edges.

Then for **every** exact solution `u`, the energy of the error is at most
`η² = Σ ∫ |σ − a ∇u_h|² / a` over the cells (Prager and Synge, 1947):
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²`. The proof uses the divergence theorem on each cell
(Mathlib); the edge terms cancel between neighbours. On an outer edge they vanish: on a held
edge the error is 0, and on an insulated edge both the true flux and `σ`'s normal part are 0.

## Main definitions

* `Hypercircle2.Plate`: the model, the grid, `u_h` and `σ`; `Plate.ok`: the checks above.
* `Plate.eta2`: the bound `η²`, computed with fractions.
* `Plate.Sol`: `u` is an exact solution, with continuous second derivatives.

## Main statements

* `Plate.energy_le`: **the energy of the error is at most `η²`**.

## Implementation notes

The exact solution is assumed to have derivatives up to order two at every point of the closed
rectangle (as for a solution on a slightly larger plate), with continuous second derivatives.
This needs data that fit together at the corners. For example, where two held edges with `g = 0`
meet, both `∂²u/∂x²` and `∂²u/∂y²` vanish, so `f` must be 0 there. For a uniform load with all
edges held at 0, no such solution exists, and the theorem then says nothing. Solutions with
weaker smoothness are not covered. In two dimensions an energy bound does not give a bound at
each point.
-/

open Set MeasureTheory

namespace Englib

namespace Hypercircle2

open Poly2

/-- The model `−a Δu = f`, the edge conditions, the grid, the finite element solution `uh` and
the balanced flux `(sx, sy)`, one polynomial (in `x` and `y`) per cell `(i, j)`. -/
structure Plate where
  /-- Coefficient of `−Δu` (conductivity, membrane tension, `1 / shear modulus`). -/
  a : ℚ
  /-- The load, as a polynomial in `x` and `y`. -/
  f : List (List ℚ)
  /-- Number of cells along `x`. -/
  N : ℕ
  /-- Number of cells along `y`. -/
  M : ℕ
  /-- Grid lines along `x`: `x 0 < x 1 < … < x N`. -/
  x : ℕ → ℚ
  /-- Grid lines along `y`. -/
  y : ℕ → ℚ
  /-- The finite element solution on cell `(i, j)`. -/
  uh : ℕ → ℕ → List (List ℚ)
  /-- First part of the balanced flux on cell `(i, j)`. -/
  sx : ℕ → ℕ → List (List ℚ)
  /-- Second part of the balanced flux on cell `(i, j)`. -/
  sy : ℕ → ℕ → List (List ℚ)
  /-- The value of `u` on the held edges, a polynomial in `x` and `y`. -/
  g : List (List ℚ)
  /-- The left edge `x = x 0` is insulated (otherwise held). -/
  insL : Bool
  /-- The right edge `x = x N` is insulated. -/
  insR : Bool
  /-- The bottom edge `y = y 0` is insulated. -/
  insB : Bool
  /-- The top edge `y = y M` is insulated. -/
  insT : Bool
  /-- Coefficient of `u` (absorption, heat loss through the faces, elastic support); `c ≥ 0`. -/
  c : ℚ

/-- Every coefficient of a polynomial in one variable is 0. -/
def zero1 (q : List ℚ) : Bool := q.all (· == 0)

/-- Two polynomials in one variable are the same. -/
def same1 (q r : List ℚ) : Bool := zero1 (Poly.add q (Poly.smul (-1) r))

lemma ev_zero1 {q : List ℚ} (h : zero1 q = true) (t : ℝ) : Poly.ev q t = 0 :=
  ev_eq_zero_of_isZero1 q h t

lemma ev_same1 {q r : List ℚ} (h : same1 q r = true) (t : ℝ) : Poly.ev q t = Poly.ev r t :=
  eq_of_isZero1 h t

namespace Plate

variable (P : Plate)

/-- The checks on cell `(i, j)`: balance, continuity with the next cells, and the outer edges
(`u_h = g` on held ones, normal flux 0 on insulated ones). -/
def cellOk (i j : ℕ) : Bool :=
  isZero (add (add (add (dx (P.sx i j)) (dy (P.sy i j))) P.f) (smul (-P.c) (P.uh i j))) &&
  (!decide (j + 1 < P.M) ||
    same1 (atY (P.uh i j) (P.y (j + 1))) (atY (P.uh i (j + 1)) (P.y (j + 1))) &&
    same1 (atY (P.sy i j) (P.y (j + 1))) (atY (P.sy i (j + 1)) (P.y (j + 1)))) &&
  (!decide (i + 1 < P.N) ||
    same1 (atX (P.uh i j) (P.x (i + 1))) (atX (P.uh (i + 1) j) (P.x (i + 1))) &&
    same1 (atX (P.sx i j) (P.x (i + 1))) (atX (P.sx (i + 1) j) (P.x (i + 1)))) &&
  (!decide (j = 0) || (!P.insB || zero1 (atY (P.sy i j) (P.y j))) &&
    (P.insB || same1 (atY (P.uh i j) (P.y j)) (atY P.g (P.y j)))) &&
  (!decide (j + 1 = P.M) || (!P.insT || zero1 (atY (P.sy i j) (P.y (j + 1)))) &&
    (P.insT || same1 (atY (P.uh i j) (P.y (j + 1))) (atY P.g (P.y (j + 1))))) &&
  (!decide (i = 0) || (!P.insL || zero1 (atX (P.sx i j) (P.x i))) &&
    (P.insL || same1 (atX (P.uh i j) (P.x i)) (atX P.g (P.x i)))) &&
  (!decide (i + 1 = P.N) || (!P.insR || zero1 (atX (P.sx i j) (P.x (i + 1)))) &&
    (P.insR || same1 (atX (P.uh i j) (P.x (i + 1))) (atX P.g (P.x (i + 1)))))

/-- All the checks: `a > 0`, `c ≥ 0`, increasing grid lines, and every cell. -/
def ok : Bool :=
  decide (0 < P.a) && decide (0 ≤ P.c) &&
  (List.range P.N).all (fun i => decide (P.x i < P.x (i + 1))) &&
  (List.range P.M).all (fun j => decide (P.y j < P.y (j + 1))) &&
  (List.range P.N).all fun i => (List.range P.M).all fun j => P.cellOk i j

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, first part. -/
def tx (i j : ℕ) : List (List ℚ) := add (P.sx i j) (smul (-P.a) (dx (P.uh i j)))

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, second part. -/
def ty (i j : ℕ) : List (List ℚ) := add (P.sy i j) (smul (-P.a) (dy (P.uh i j)))

/-- `|σ − a ∇u_h|² / a` on cell `(i, j)`. -/
def q (i j : ℕ) : List (List ℚ) :=
  smul (1 / P.a) (add (mul (P.tx i j) (P.tx i j)) (mul (P.ty i j) (P.ty i j)))

/-- The bound `η² = Σ ∫ |σ − a ∇u_h|² / a` over the cells. -/
def eta2 : ℚ :=
  ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    intRect (P.q i j) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1))

/-- What `ok` says, for real numbers. -/
structure Facts : Prop where
  a_pos : 0 < P.a
  c_nonneg : 0 ≤ P.c
  x_lt : ∀ i < P.N, P.x i < P.x (i + 1)
  y_lt : ∀ j < P.M, P.y j < P.y (j + 1)
  bal : ∀ i < P.N, ∀ j < P.M, ∀ z,
    ev (dx (P.sx i j)) z + ev (dy (P.sy i j)) z + ev P.f z - P.c * ev (P.uh i j) z = 0
  uhY : ∀ i < P.N, ∀ j, j + 1 < P.M → ∀ t : ℝ,
    ev (P.uh i j) (t, P.y (j + 1)) = ev (P.uh i (j + 1)) (t, P.y (j + 1))
  syY : ∀ i < P.N, ∀ j, j + 1 < P.M → ∀ t : ℝ,
    ev (P.sy i j) (t, P.y (j + 1)) = ev (P.sy i (j + 1)) (t, P.y (j + 1))
  uhX : ∀ i, i + 1 < P.N → ∀ j < P.M, ∀ t : ℝ,
    ev (P.uh i j) (P.x (i + 1), t) = ev (P.uh (i + 1) j) (P.x (i + 1), t)
  sxX : ∀ i, i + 1 < P.N → ∀ j < P.M, ∀ t : ℝ,
    ev (P.sx i j) (P.x (i + 1), t) = ev (P.sx (i + 1) j) (P.x (i + 1), t)
  botI : P.insB = true → ∀ i < P.N, 0 < P.M → ∀ t : ℝ, ev (P.sy i 0) (t, P.y 0) = 0
  botD : P.insB = false → ∀ i < P.N, 0 < P.M → ∀ t : ℝ,
    ev (P.uh i 0) (t, P.y 0) = ev P.g (t, P.y 0)
  topI : P.insT = true → ∀ i < P.N, ∀ j, j + 1 = P.M → ∀ t : ℝ,
    ev (P.sy i j) (t, P.y (j + 1)) = 0
  topD : P.insT = false → ∀ i < P.N, ∀ j, j + 1 = P.M → ∀ t : ℝ,
    ev (P.uh i j) (t, P.y (j + 1)) = ev P.g (t, P.y (j + 1))
  leftI : P.insL = true → ∀ j < P.M, 0 < P.N → ∀ t : ℝ, ev (P.sx 0 j) (P.x 0, t) = 0
  leftD : P.insL = false → ∀ j < P.M, 0 < P.N → ∀ t : ℝ,
    ev (P.uh 0 j) (P.x 0, t) = ev P.g (P.x 0, t)
  rightI : P.insR = true → ∀ i, i + 1 = P.N → ∀ j < P.M, ∀ t : ℝ,
    ev (P.sx i j) (P.x (i + 1), t) = 0
  rightD : P.insR = false → ∀ i, i + 1 = P.N → ∀ j < P.M, ∀ t : ℝ,
    ev (P.uh i j) (P.x (i + 1), t) = ev P.g (P.x (i + 1), t)

variable {P}

lemma facts (h : P.ok = true) : P.Facts := by
  simp only [ok, cellOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨ha, hcn⟩, hx⟩, hy⟩, hc⟩ := h
  refine ⟨ha, hcn, hx, hy, fun i hi j hj z => ?_, fun i hi j hj t => ?_, fun i hi j hj t => ?_,
    fun i hi j hj t => ?_, fun i hi j hj t => ?_,
    fun hI i hi hM t => ?_, fun hD i hi hM t => ?_, fun hI i hi j hj t => ?_,
    fun hD i hi j hj t => ?_, fun hI j hj hN t => ?_, fun hD j hj hN t => ?_,
    fun hI i hi j hj t => ?_, fun hD i hi j hj t => ?_⟩
  · have := ev_eq_zero_of_isZero _ (hc i hi j hj).1.1.1.1.1.1 z
    simp only [ev_add, ev_smul, Rat.cast_neg] at this
    linarith
  · have := (((hc i hi j (by omega)).1.1.1.1.1.2).resolve_left (by omega)).1
    rw [← ev_atY, ← ev_atY]; exact ev_same1 this t
  · have := (((hc i hi j (by omega)).1.1.1.1.1.2).resolve_left (by omega)).2
    rw [← ev_atY, ← ev_atY]; exact ev_same1 this t
  · have := (((hc i (by omega) j hj).1.1.1.1.2).resolve_left (by omega)).1
    rw [← ev_atX, ← ev_atX]; exact ev_same1 this t
  · have := (((hc i (by omega) j hj).1.1.1.1.2).resolve_left (by omega)).2
    rw [← ev_atX, ← ev_atX]; exact ev_same1 this t
  · have := (((hc i hi 0 hM).1.1.1.2).resolve_left (by omega)).1.resolve_left (by simp [hI])
    rw [← ev_atY]; exact ev_zero1 this t
  · have := (((hc i hi 0 hM).1.1.1.2).resolve_left (by omega)).2.resolve_left (by simp [hD])
    rw [← ev_atY, ← ev_atY]; exact ev_same1 this t
  · have := (((hc i hi j (by omega)).1.1.2).resolve_left (by omega)).1.resolve_left
      (by simp [hI])
    rw [← ev_atY]; exact ev_zero1 this t
  · have := (((hc i hi j (by omega)).1.1.2).resolve_left (by omega)).2.resolve_left
      (by simp [hD])
    rw [← ev_atY, ← ev_atY]; exact ev_same1 this t
  · have := (((hc 0 hN j hj).1.2).resolve_left (by omega)).1.resolve_left (by simp [hI])
    rw [← ev_atX]; exact ev_zero1 this t
  · have := (((hc 0 hN j hj).1.2).resolve_left (by omega)).2.resolve_left (by simp [hD])
    rw [← ev_atX, ← ev_atX]; exact ev_same1 this t
  · have := (((hc i (by omega) j hj).2).resolve_left (by omega)).1.resolve_left (by simp [hI])
    rw [← ev_atX]; exact ev_zero1 this t
  · have := (((hc i (by omega) j hj).2).resolve_left (by omega)).2.resolve_left (by simp [hD])
    rw [← ev_atX, ← ev_atX]; exact ev_same1 this t

lemma mono {g : ℕ → ℚ} {K : ℕ} (hg : ∀ i < K, g i < g (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ K) : g i ≤ g j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hg j (by omega)).le
    · rw [le_antisymm hij h]

variable (P)

/-- The whole rectangle. -/
def R : Set (ℝ × ℝ) := Icc ((P.x 0 : ℝ), (P.y 0 : ℝ)) ((P.x P.N : ℝ), (P.y P.M : ℝ))

/-- Cell `(i, j)`. -/
def cell (i j : ℕ) : Set (ℝ × ℝ) :=
  Icc ((P.x i : ℝ), (P.y j : ℝ)) ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ))

/-- An exact solution `u`, with its first derivatives `ux`, `uy` and second derivatives, at every
point of the closed rectangle; continuous second derivatives; the equation; `u = g` on the held
edges and no flow across the insulated ones. -/
structure Sol where
  /-- The solution. -/
  u : ℝ × ℝ → ℝ
  /-- `∂u/∂x`. -/
  ux : ℝ × ℝ → ℝ
  /-- `∂u/∂y`. -/
  uy : ℝ × ℝ → ℝ
  /-- `∂²u/∂x²`. -/
  uxx : ℝ × ℝ → ℝ
  /-- `∂²u/∂x∂y`. -/
  uxy : ℝ × ℝ → ℝ
  /-- `∂²u/∂y∂x`. -/
  uyx : ℝ × ℝ → ℝ
  /-- `∂²u/∂y²`. -/
  uyy : ℝ × ℝ → ℝ
  du : ∀ z ∈ P.R, HasFDerivAt u (ux z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    uy z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dux : ∀ z ∈ P.R, HasFDerivAt ux (uxx z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    uxy z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  duy : ∀ z ∈ P.R, HasFDerivAt uy (uyx z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    uyy z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  cxx : ContinuousOn uxx P.R
  cyy : ContinuousOn uyy P.R
  eq : ∀ z ∈ P.R, -(P.a : ℝ) * (uxx z + uyy z) + P.c * u z = ev P.f z
  held : ∀ z ∈ P.R, (z.1 = P.x 0 ∧ P.insL = false) ∨ (z.1 = P.x P.N ∧ P.insR = false) ∨
    (z.2 = P.y 0 ∧ P.insB = false) ∨ (z.2 = P.y P.M ∧ P.insT = false) → u z = ev P.g z
  insX : ∀ z ∈ P.R, (z.1 = P.x 0 ∧ P.insL = true) ∨ (z.1 = P.x P.N ∧ P.insR = true) → ux z = 0
  insY : ∀ z ∈ P.R, (z.2 = P.y 0 ∧ P.insB = true) ∨ (z.2 = P.y P.M ∧ P.insT = true) → uy z = 0

variable {P} (S : P.Sol)

namespace Sol

/-- The energy of the error on cell `(i, j)`: `∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`. -/
noncomputable def energy (i j : ℕ) : ℝ :=
  ∫ z in P.cell i j, ((P.a : ℝ) * ((S.ux z - ev (dx (P.uh i j)) z) ^ 2 +
    (S.uy z - ev (dy (P.uh i j)) z) ^ 2) + P.c * (S.u z - ev (P.uh i j) z) ^ 2)

/-! ### On one cell -/

lemma cell_sub (hf : P.Facts) {i j : ℕ} (hi : i < P.N) (hj : j < P.M) : P.cell i j ⊆ P.R := by
  have h1 : (P.x 0 : ℝ) ≤ P.x i := by exact_mod_cast mono hf.x_lt (Nat.zero_le i) hi.le
  have h2 : (P.x (i + 1) : ℝ) ≤ P.x P.N := by exact_mod_cast mono hf.x_lt hi le_rfl
  have h3 : (P.y 0 : ℝ) ≤ P.y j := by exact_mod_cast mono hf.y_lt (Nat.zero_le j) hj.le
  have h4 : (P.y (j + 1) : ℝ) ≤ P.y P.M := by exact_mod_cast mono hf.y_lt hj le_rfl
  exact Icc_subset_Icc (Prod.mk_le_mk.2 ⟨h1, h3⟩) (Prod.mk_le_mk.2 ⟨h2, h4⟩)

lemma contOn {g : ℝ × ℝ → ℝ} {g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (h : ∀ z ∈ P.R, HasFDerivAt g (g' z) z) : ContinuousOn g P.R :=
  fun z hz => (h z hz).continuousAt.continuousWithinAt

/-- The error `u − u_h` on cell `(i, j)`. -/
noncomputable def e (i j : ℕ) (z : ℝ × ℝ) : ℝ := S.u z - ev (P.uh i j) z

/-- `a ∂u/∂x − σx` on cell `(i, j)`. -/
noncomputable def hx (i j : ℕ) (z : ℝ × ℝ) : ℝ := P.a * S.ux z - ev (P.sx i j) z

/-- `a ∂u/∂y − σy` on cell `(i, j)`. -/
noncomputable def hy (i j : ℕ) (z : ℝ × ℝ) : ℝ := P.a * S.uy z - ev (P.sy i j) z

/-- The derivative of `e`. -/
noncomputable def eD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (S.ux z - ev (dx (P.uh i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (S.uy z - ev (dy (P.uh i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of `hx`. -/
noncomputable def hxD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (P.a * S.uxx z - ev (dx (P.sx i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (P.a * S.uxy z - ev (dy (P.sx i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of `hy`. -/
noncomputable def hyD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (P.a * S.uyx z - ev (dx (P.sy i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (P.a * S.uyy z - ev (dy (P.sy i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma hasFDerivAt_e {i j : ℕ} {z : ℝ × ℝ} (hz : z ∈ P.R) :
    HasFDerivAt (S.e i j) (S.eD i j z) z := by
  have := (S.du z hz).sub (hasFDerivAt_ev (P.uh i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [eD]

lemma hasFDerivAt_hx {i j : ℕ} {z : ℝ × ℝ} (hz : z ∈ P.R) :
    HasFDerivAt (S.hx i j) (S.hxD i j z) z := by
  have := ((S.dux z hz).const_mul (P.a : ℝ)).sub (hasFDerivAt_ev (P.sx i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [hxD]

lemma hasFDerivAt_hy {i j : ℕ} {z : ℝ × ℝ} (hz : z ∈ P.R) :
    HasFDerivAt (S.hy i j) (S.hyD i j z) z := by
  have := ((S.duy z hz).const_mul (P.a : ℝ)).sub (hasFDerivAt_ev (P.sy i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [hyD]

/-- The integrand `∇e · (a ∇u − σ) + c e²`. -/
noncomputable def A (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (S.ux z - ev (dx (P.uh i j)) z) * S.hx i j z + (S.uy z - ev (dy (P.uh i j)) z) * S.hy i j z +
    P.c * (S.u z - ev (P.uh i j) z) ^ 2

lemma continuousOn_ux : ContinuousOn S.ux P.R := contOn S.dux

lemma continuousOn_uy : ContinuousOn S.uy P.R := contOn S.duy

lemma continuousOn_u : ContinuousOn S.u P.R := contOn S.du

lemma continuousOn_A (i j : ℕ) : ContinuousOn (S.A i j) P.R := by
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.R)
  exact ((S.continuousOn_ux.sub (c _)).mul (((continuous_const.continuousOn).mul
    S.continuousOn_ux).sub (c _))).add ((S.continuousOn_uy.sub (c _)).mul
    (((continuous_const.continuousOn).mul S.continuousOn_uy).sub (c _))) |>.add
    (continuous_const.continuousOn.mul ((S.continuousOn_u.sub (c _)).pow 2))

/-- Flux of `e (a ∇u − σ)` through the top edge of cell `(i, j)` (outward). -/
noncomputable def top (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), S.e i j (t, P.y (j + 1)) * S.hy i j (t, P.y (j + 1))

/-- Flux through the bottom edge of cell `(i, j)` (inward). -/
noncomputable def bot (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), S.e i j (t, P.y j) * S.hy i j (t, P.y j)

/-- Flux through the right edge of cell `(i, j)` (outward). -/
noncomputable def rgt (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), S.e i j (P.x (i + 1), t) * S.hx i j (P.x (i + 1), t)

/-- Flux through the left edge of cell `(i, j)` (inward). -/
noncomputable def lft (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), S.e i j (P.x i, t) * S.hx i j (P.x i, t)

/-- **Divergence theorem on a cell**: `∫ ∇e · (a ∇u − σ)` is the flux of `e (a ∇u − σ)` through
the four edges. -/
lemma integral_A (hf : P.Facts) {i j : ℕ} (hi : i < P.N) (hj : j < P.M) :
    ∫ z in P.cell i j, S.A i j z = (S.top i j - S.bot i j) + (S.rgt i j - S.lft i j) := by
  have sub := cell_sub hf hi hj
  have hle : ((P.x i : ℝ), (P.y j : ℝ)) ≤ ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ)) :=
    Prod.mk_le_mk.2 ⟨by exact_mod_cast (hf.x_lt i hi).le, by exact_mod_cast (hf.y_lt j hj).le⟩
  have int : ∀ z ∈ Ioo (P.x i : ℝ) (P.x (i + 1)) ×ˢ Ioo (P.y j : ℝ) (P.y (j + 1)), z ∈ P.R :=
    fun z hz => sub ⟨Prod.mk_le_mk.2 ⟨hz.1.1.le, hz.2.1.le⟩, Prod.mk_le_mk.2 ⟨hz.1.2.le, hz.2.2.le⟩⟩
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.R)
  have ce : ContinuousOn (S.e i j) P.R := S.continuousOn_u.sub (c _)
  have chx : ContinuousOn (S.hx i j) P.R :=
    ((continuous_const.continuousOn).mul S.continuousOn_ux).sub (c _)
  have chy : ContinuousOn (S.hy i j) P.R :=
    ((continuous_const.continuousOn).mul S.continuousOn_uy).sub (c _)
  -- On the cell, the divergence of `e (a ∇u − σ)` is `A`, because `a Δu = −f = div σ`.
  have key : ∀ z ∈ P.cell i j,
      (S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z) (1, 0) +
        (S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) (0, 1) = S.A i j z := by
    intro z hz
    have h1 := S.eq z (sub hz)
    have h2 := hf.bal i hi j hj z
    simp only [hxD, smul_add, eD, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', mul_zero, add_zero, hyD, zero_add, A, e]
    linear_combination (-(S.u z - ev (P.uh i j) z)) * h1 + (-(S.u z - ev (P.uh i j) z)) * h2
  have hint : IntegrableOn (fun z => (S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z) (1, 0) +
      (S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) (0, 1)) (P.cell i j) := by
    refine ((S.continuousOn_A i j).mono sub).integrableOn_compact isCompact_Icc |>.congr_fun
      (fun z hz => (key z hz).symm) measurableSet_Icc
  have hd := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun z => S.e i j z * S.hx i j z) (fun z => S.e i j z * S.hy i j z)
    (fun z => S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z)
    (fun z => S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) _ _ hle
    ((ce.mul chx).mono sub) ((ce.mul chy).mono sub)
    (fun z hz => (S.hasFDerivAt_e (int z hz)).mul (S.hasFDerivAt_hx (int z hz)))
    (fun z hz => (S.hasFDerivAt_e (int z hz)).mul (S.hasFDerivAt_hy (int z hz))) hint
  unfold cell at key
  unfold cell
  rw [← setIntegral_congr_fun measurableSet_Icc key]
  refine hd.trans ?_
  simp only [top, bot, rgt, lft]
  ring

/-- `a x² ≤ 2 x p + t² / a` when `p + t = a x` (the step `x t ≤ (a x² + t² / a) / 2`). -/
lemma pw {a x p t : ℝ} (ha : 0 < a) (h : p + t = a * x) : a * x ^ 2 ≤ 2 * (x * p) + t ^ 2 / a := by
  have hp : p = a * x - t := by linarith
  subst hp
  have e : t ^ 2 / a = (a * x - t) ^ 2 / a + 2 * x * t - a * x ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (a * x - t) ^ 2 / a := by positivity
  rw [e]
  nlinarith

lemma ev_q (i j : ℕ) (z : ℝ × ℝ) :
    ev (P.q i j) z = ((ev (P.sx i j) z - P.a * ev (dx (P.uh i j)) z) ^ 2 +
      (ev (P.sy i j) z - P.a * ev (dy (P.uh i j)) z) ^ 2) / P.a := by
  simp only [q, tx, ty, ev_smul, ev_add, ev_mul]
  push_cast
  ring

/-- The energy on one cell is at most `2 ∫ A + ∫ |σ − a ∇u_h|² / a`. -/
lemma energy_cell (hf : P.Facts) {i j : ℕ} (hi : i < P.N) (hj : j < P.M) :
    S.energy i j ≤ 2 * (∫ z in P.cell i j, S.A i j z) +
      ∫ z in P.cell i j, ev (P.q i j) z := by
  have sub := cell_sub hf hi hj
  have ha : (0 : ℝ) < P.a := by exact_mod_cast hf.a_pos
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.R)
  have cE : ContinuousOn (fun z => (P.a : ℝ) * ((S.ux z - ev (dx (P.uh i j)) z) ^ 2 +
      (S.uy z - ev (dy (P.uh i j)) z) ^ 2) + P.c * (S.u z - ev (P.uh i j) z) ^ 2) P.R :=
    (continuous_const.continuousOn.mul (((S.continuousOn_ux.sub (c _)).pow 2).add
      ((S.continuousOn_uy.sub (c _)).pow 2))).add
      (continuous_const.continuousOn.mul ((S.continuousOn_u.sub (c _)).pow 2))
  have iA : IntegrableOn (S.A i j) (P.cell i j) :=
    ((S.continuousOn_A i j).mono sub).integrableOn_compact isCompact_Icc
  have iQ : IntegrableOn (ev (P.q i j)) (P.cell i j) :=
    ((c (P.q i j)).mono sub).integrableOn_compact isCompact_Icc
  rw [← integral_const_mul, ← integral_add (iA.const_mul 2) iQ]
  refine setIntegral_mono_on ((cE.mono sub).integrableOn_compact isCompact_Icc)
    ((iA.const_mul 2).add iQ) measurableSet_Icc fun z _ => ?_
  rw [ev_q]
  have p1 := pw (x := S.ux z - ev (dx (P.uh i j)) z) (p := S.hx i j z)
    (t := ev (P.sx i j) z - P.a * ev (dx (P.uh i j)) z) ha (by simp only [hx]; ring)
  have p2 := pw (x := S.uy z - ev (dy (P.uh i j)) z) (p := S.hy i j z)
    (t := ev (P.sy i j) z - P.a * ev (dy (P.uh i j)) z) ha (by simp only [hy]; ring)
  have hc : (0 : ℝ) ≤ P.c := by exact_mod_cast hf.c_nonneg
  have p3 := mul_nonneg hc (sq_nonneg (S.u z - ev (P.uh i j) z))
  simp only [A, add_div]
  linarith

/-! ### Edge terms cancel -/

/-- A sum of `top j − bottom j` over a column of cells is 0 when each top equals the next bottom
and the outer ones are 0. -/
lemma tele (T B : ℕ → ℝ) (M : ℕ) (h : ∀ j, j + 1 < M → T j = B (j + 1))
    (hT : ∀ j, j + 1 = M → T j = 0) (hB : 0 < M → B 0 = 0) :
    ∑ j ∈ Finset.range M, (T j - B j) = 0 := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ', hT m rfl,
      hB (Nat.succ_pos m), Finset.sum_congr rfl fun j hj => h j (by simp at hj; omega)]
    ring

lemma mem_R_of {i : ℕ} (hf : P.Facts) (hi : i < P.N) {t s : ℝ}
    (ht : t ∈ uIcc (P.x i : ℝ) (P.x (i + 1))) (hs0 : (P.y 0 : ℝ) ≤ s) (hs1 : s ≤ P.y P.M) :
    (t, s) ∈ P.R := by
  have hle : (P.x i : ℝ) ≤ P.x (i + 1) := by exact_mod_cast (hf.x_lt i hi).le
  rw [uIcc_of_le hle] at ht
  have h1 : (P.x 0 : ℝ) ≤ P.x i := by exact_mod_cast mono hf.x_lt (Nat.zero_le i) hi.le
  have h2 : (P.x (i + 1) : ℝ) ≤ P.x P.N := by exact_mod_cast mono hf.x_lt hi le_rfl
  exact ⟨Prod.mk_le_mk.2 ⟨h1.trans ht.1, hs0⟩, Prod.mk_le_mk.2 ⟨ht.2.trans h2, hs1⟩⟩

lemma mem_R_of' {j : ℕ} (hf : P.Facts) (hj : j < P.M) {t s : ℝ}
    (ht : t ∈ uIcc (P.y j : ℝ) (P.y (j + 1))) (hs0 : (P.x 0 : ℝ) ≤ s) (hs1 : s ≤ P.x P.N) :
    (s, t) ∈ P.R := by
  have hle : (P.y j : ℝ) ≤ P.y (j + 1) := by exact_mod_cast (hf.y_lt j hj).le
  rw [uIcc_of_le hle] at ht
  have h1 : (P.y 0 : ℝ) ≤ P.y j := by exact_mod_cast mono hf.y_lt (Nat.zero_le j) hj.le
  have h2 : (P.y (j + 1) : ℝ) ≤ P.y P.M := by exact_mod_cast mono hf.y_lt hj le_rfl
  exact ⟨Prod.mk_le_mk.2 ⟨hs0, h1.trans ht.1⟩, Prod.mk_le_mk.2 ⟨hs1, ht.2.trans h2⟩⟩

lemma sum_A (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∫ z in P.cell i j, S.A i j z = 0 := by
  have x0N : (P.x 0 : ℝ) ≤ P.x P.N := by exact_mod_cast mono hf.x_lt (Nat.zero_le _) le_rfl
  have y0M : (P.y 0 : ℝ) ≤ P.y P.M := by exact_mod_cast mono hf.y_lt (Nat.zero_le _) le_rfl
  have ymono : ∀ j ≤ P.M, (P.y 0 : ℝ) ≤ P.y j ∧ (P.y j : ℝ) ≤ P.y P.M := fun j hj =>
    ⟨by exact_mod_cast mono hf.y_lt (Nat.zero_le j) hj, by exact_mod_cast mono hf.y_lt hj le_rfl⟩
  have xmono : ∀ i ≤ P.N, (P.x 0 : ℝ) ≤ P.x i ∧ (P.x i : ℝ) ≤ P.x P.N := fun i hi =>
    ⟨by exact_mod_cast mono hf.x_lt (Nat.zero_le i) hi, by exact_mod_cast mono hf.x_lt hi le_rfl⟩
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    S.integral_A hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => S.rgt i j - S.lft i j)]
  rw [Finset.sum_eq_zero fun i hi => ?_, Finset.sum_eq_zero fun j hj => ?_, add_zero]
  · -- Along a row of cells: right edges meet the next left edges; the outer ones are 0.
    have hj := Finset.mem_range.1 hj
    refine tele _ _ P.N (fun i h => ?_) (fun i h => ?_) (fun h => ?_)
    · simp only [rgt, lft, e, hx, hf.uhX i h j hj, hf.sxX i h j hj]
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      have hm := mem_R_of' hf hj ht (xmono _ h.le).1 (xmono _ h.le).2
      have hx1 : ((P.x (i + 1) : ℝ), t).1 = P.x P.N := by simp [h]
      cases hb : P.insR
      · simp [e, S.held _ hm (Or.inr (Or.inl ⟨hx1, hb⟩)), hf.rightD hb i h j hj t]
      · simp [hx, S.insX _ hm (Or.inr ⟨hx1, hb⟩), hf.rightI hb i h j hj t]
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      have hm := mem_R_of' hf hj ht le_rfl (xmono 0 (Nat.zero_le _)).2
      cases hb : P.insL
      · simp [e, S.held _ hm (Or.inl ⟨rfl, hb⟩), hf.leftD hb j hj h t]
      · simp [hx, S.insX _ hm (Or.inl ⟨rfl, hb⟩), hf.leftI hb j hj h t]
  · -- Along a column of cells: tops meet the next bottoms; the outer ones are 0.
    have hi := Finset.mem_range.1 hi
    refine tele _ _ P.M (fun j h => ?_) (fun j h => ?_) (fun h => ?_)
    · simp only [top, bot, e, hy, hf.uhY i hi j h, hf.syY i hi j h]
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      have hm := mem_R_of hf hi ht (ymono _ h.le).1 (ymono _ h.le).2
      have hy1 : (t, (P.y (j + 1) : ℝ)).2 = P.y P.M := by simp [h]
      cases hb : P.insT
      · simp [e, S.held _ hm (Or.inr (Or.inr (Or.inr ⟨hy1, hb⟩))), hf.topD hb i hi j h t]
      · simp [hy, S.insY _ hm (Or.inr ⟨hy1, hb⟩), hf.topI hb i hi j h t]
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
        intervalIntegral.integral_zero
      have hm := mem_R_of hf hi ht le_rfl (ymono 0 (Nat.zero_le _)).2
      cases hb : P.insB
      · simp [e, S.held _ hm (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))), hf.botD hb i hi h t]
      · simp [hy, S.insY _ hm (Or.inl ⟨rfl, hb⟩), hf.botI hb i hi h t]

/-! ### The bound -/

lemma sum_q (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∫ z in P.cell i j, ev (P.q i j) z =
      (P.eta2 : ℝ) := by
  simp only [eta2, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact integral_rect _ (hf.x_lt i (Finset.mem_range.1 hi)).le
    (hf.y_lt j (Finset.mem_range.1 hj)).le

/-- **The energy of the error is at most `η²`**: for every exact solution `u`,
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²` over the cells. -/
theorem energy_le (hf : P.Facts) :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, S.energy i j ≤ P.eta2 := by
  calc ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, S.energy i j
      ≤ ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
          (2 * (∫ z in P.cell i j, S.A i j z) + ∫ z in P.cell i j, ev (P.q i j) z) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          S.energy_cell hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
    _ = 2 * (∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∫ z in P.cell i j, S.A i j z) +
          ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M, ∫ z in P.cell i j, ev (P.q i j) z := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = P.eta2 := by rw [S.sum_A hf, sum_q hf]; ring

end Sol

end Plate

end Hypercircle2

end Englib
