/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Cholesky.Defs
public import Englib.Core.Float.Error
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rounding in Cholesky's method

`A x = b`, `A` symmetric positive definite, solved by Cholesky's method `A = L Lᵀ` and two
triangular solves, in floating point. The exact factor has square roots, which are not
fractions, so the checker follows a reference computation in fractions: each square root and
each value rounded to about 64 bits, with a bound on the distance from every computed value to
its reference (`Float.cRun`), the square root correctly rounded (`RoundsSqrt`). The reference
solution is then compared with the exact solution of `A x = b`, which the checker computes in
fractions and checks.

## Main definitions

* `Float.RoundsSqrt`: `y` may be the computed square root of `a`.
* `Float.CRun`: the runs of a program with square roots.

## Main statements

* `Float.rootStep_spec`: **a square root of a value within its bound is within the bound of
  the checker.**
* `Float.cRun_spec`: every run of a program ends within the checker's bounds.
* `Float.cholErrUp_spec`: **every run of Cholesky's method in the format computes every unknown
  within the checker's bound of the exact solution of `A x = b`.**

## Summary

- Contents: the rounding error of `A x = b` solved by Cholesky's method (`L Lᵀ`, square roots)
  and substitution, in floating point, against the exact solution
- Results: every run in the format, the square roots correctly rounded, is within the checker's
  bound

## Field

400299 (Numerical and computational mathematics not elsewhere classified)

## Tags

floating point, rounding error, Cholesky factorization, square root, linear system
-/

@[expose] public section

namespace Englib

namespace Float

/-- `y` may be the floating-point square root of `a ≥ 0` in the format `F`: if `√a` does not
overflow, `|y − √a| ≤ u √a + eta`. This is what rounding `√a` to nearest gives (IEEE 754-2019
lists `squareRoot` among the operations of clause 5.4.1, rounded as clause 5.1 says of every
operation: the exact result, then rounded); `a` negative is not covered (the checker proves
every computed `a` positive). -/
def RoundsSqrt (F : Fmt) (a y : ℚ) : Prop :=
  Real.sqrt a ≤ F.max → |(y : ℝ) - Real.sqrt a| ≤ F.u * Real.sqrt a + F.eta

/-- `h'` may be the store after a run of the program in `F` from the store `h`: a step `.lin`
pushes `fl(s / d)` as in `SlpRun`, a step `.root p` pushes `fl(√x)`, `x` the value at `p`. -/
inductive CRun (F : Fmt) : Array ℚ → List CStep → Array ℚ → Prop
  /-- No step. -/
  | nil (h : Array ℚ) : CRun F h [] h
  /-- One more step `fl(fl(b − Σ lₖ xₖ) / d)`. -/
  | lin {h h' : Array ℚ} {s : SlpStep} {rest : List CStep} {v x : ℚ} :
      RSum F (h.getD s.b 0 :: s.terms.map fun p => -(h.getD p.1 0 * h.getD p.2 0)) v →
      Rounds F (v / h.getD s.d 0) x → CRun F (h.push x) rest h' → CRun F h (.lin s :: rest) h'
  /-- One more step `fl(√x)`. -/
  | root {h h' : Array ℚ} {p : ℕ} {rest : List CStep} {x : ℚ} :
      RoundsSqrt F (h.getD p 0) x → CRun F (h.push x) rest h' → CRun F h (.root p :: rest) h'

lemma sqrt_mul_self' {z : ℚ} (hz : 0 ≤ z) : Real.sqrt ((z : ℝ) * z) = z :=
  Real.sqrt_mul_self (by exact_mod_cast hz)

/-- **A square root**: if the computed value at `p` is within its error of its reference and
`rootStep F st p = some q`, the computed square root is within `q.2` of the reference `q.1`. -/
theorem rootStep_spec {F : Fmt} (hu : 0 ≤ F.u) {h : Array ℚ} {st : Array (ℚ × ℚ)}
    (hc : Close h st) {p : ℕ}
    {x : ℚ} {q : ℚ × ℚ} (hx : RoundsSqrt F (h.getD p 0) x) (hq : rootStep F st p = some q) :
    |x - q.1| ≤ q.2 := by
  unfold rootStep at hq
  dsimp only at hq
  split at hq
  case isFalse => cases hq
  rename_i hcd
  cases hq
  set v := (st.getD p (0, 0)).1
  set e := (st.getD p (0, 0)).2
  set z := (sqrtNear v).1
  set δ := (sqrtNear v).2
  set z' := (sqrtNear (v - e)).1
  set S := (sqrtNear (v + e)).1 + (sqrtNear (v + e)).2
  obtain ⟨hz, hδ0, hzv, hvz, hve, hz'0, hz', hS, hS0, hSm⟩ := hcd
  set a := h.getD p 0
  have ha : |a - v| ≤ e := hc.2 p
  have ha1 := (abs_le.mp ha).1
  have ha2 := (abs_le.mp ha).2
  -- in the reals
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hδ : (0 : ℝ) ≤ z + δ := by
    have : (0 : ℚ) ≤ z + δ := by linarith
    exact_mod_cast this
  have sa_le : Real.sqrt a ≤ S := by
    rw [← sqrt_mul_self' hS0]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show a ≤ S * S by linarith))
  have z_le : (z : ℝ) ≤ Real.sqrt v := by
    rw [← sqrt_mul_self' hz.le]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hzv)
  have le_zd : Real.sqrt v ≤ (z : ℝ) + δ := by
    have := Real.sqrt_le_sqrt (show (v : ℝ) ≤ ((z + δ : ℚ) : ℝ) * ((z + δ : ℚ) : ℝ) by
      exact_mod_cast hvz)
    rwa [Real.sqrt_mul_self (by exact_mod_cast (show (0 : ℚ) ≤ z + δ by linarith)),
      Rat.cast_add] at this
  have z'_le : (z' : ℝ) ≤ Real.sqrt a := by
    rw [← sqrt_mul_self' hz'0]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show z' * z' ≤ a by linarith))
  have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast (show (0 : ℚ) ≤ v by linarith)
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast (show (0 : ℚ) ≤ a by linarith)
  -- `|√a − √v| ≤ e / (z + z')`
  have hsum : (0 : ℝ) < Real.sqrt a + Real.sqrt v := by
    have := Real.sqrt_nonneg (a : ℝ)
    linarith
  have hroot : |Real.sqrt a - Real.sqrt v| ≤ (e : ℝ) / (z + z') := by
    have hzz : (0 : ℝ) < z + z' := by
      have : (0 : ℝ) ≤ z' := by exact_mod_cast hz'0
      linarith
    have key : (Real.sqrt a - Real.sqrt v) * (Real.sqrt a + Real.sqrt v) = a - v := by
      have h1 := Real.mul_self_sqrt ha0
      have h2 := Real.mul_self_sqrt hv0
      ring_nf
      nlinarith [h1, h2]
    have haR : |(a : ℝ) - v| ≤ e := by exact_mod_cast ha
    rw [le_div_iff₀ hzz]
    calc |Real.sqrt a - Real.sqrt v| * (z + z')
        ≤ |Real.sqrt a - Real.sqrt v| * (Real.sqrt a + Real.sqrt v) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |(a : ℝ) - v| := by rw [← key, abs_mul, abs_of_pos hsum]
      _ ≤ e := haR
  -- the rounding
  have hr := hx (sa_le.trans (by exact_mod_cast hSm))
  have hu : (0 : ℝ) ≤ F.u := by exact_mod_cast hu
  have hfin : |(x : ℝ) - z| ≤ F.u * S + F.eta + e / (z + z') + δ := by
    have := abs_sub_le (x : ℝ) (Real.sqrt a) z
    have := abs_sub_le (Real.sqrt a) (Real.sqrt v) z
    have : |Real.sqrt v - z| ≤ δ := by
      rw [abs_le]; constructor <;> linarith
    have : (F.u : ℝ) * Real.sqrt a ≤ F.u * S := mul_le_mul_of_nonneg_left sa_le hu
    linarith
  have hup := le_upQ (F.u * S + F.eta + e / (z + z') + δ)
  have : ((F.u * S + F.eta + e / (z + z') + δ : ℚ) : ℝ) =
      (F.u : ℝ) * S + F.eta + e / (z + z') + δ := by push_cast; ring
  have hfin' : |(x : ℝ) - z| ≤ ((upQ (F.u * S + F.eta + e / (z + z') + δ) : ℚ) : ℝ) :=
    hfin.trans (by rw [← this]; exact_mod_cast hup)
  exact_mod_cast hfin'

/-- **One step**: if the computed values are within the errors of the store, the computed
result of the step is within the error `cStep` gives of its reference. -/
theorem cStep_spec_lin {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {h : Array ℚ}
    {st : Array (ℚ × ℚ)} (hc : Close h st) {s : SlpStep} {v x : ℚ} {q : ℚ × ℚ}
    (hs : RSum F (h.getD s.b 0 :: s.terms.map fun p => -(h.getD p.1 0 * h.getD p.2 0)) v)
    (hx : Rounds F (v / h.getD s.d 0) x) (hq : cStep F st (.lin s) = some q) :
    |x - q.1| ≤ q.2 := by
  simp only [cStep] at hq
  obtain ⟨q0, hq0, rfl⟩ := Option.map_eq_some_iff.mp hq
  have h1 := slpStep_spec hu he hc hs hx hq0
  have h2 := le_upQ q0.1
  have h3 := le_upQ (q0.2 + (upQ q0.1 - q0.1))
  have := abs_sub_le x q0.1 (upQ q0.1)
  have e : |q0.1 - upQ q0.1| = upQ q0.1 - q0.1 := by
    rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  dsimp only
  linarith

/-- **The checker's program with square roots**: if `cRun F st prog = some st'` and the
computed values start within the errors of `st`, every run of the program in `F` ends within
the errors of `st'`. -/
theorem cRun_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {h h' : Array ℚ}
    {prog : List CStep} (hr : CRun F h prog h') :
    ∀ {st st' : Array (ℚ × ℚ)}, Close h st → cRun F st prog = some st' → Close h' st' := by
  induction hr with
  | nil h =>
    intro st st' hc hs
    simp only [cRun, Option.some.injEq] at hs
    subst hs
    exact hc
  | lin hs hx _ ih =>
    intro st st' hc hrun
    simp only [cRun] at hrun
    obtain ⟨q, hq, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    refine ih ⟨by simp [hc.1], fun i => ?_⟩ hrun
    rw [array_getD_push, array_getD_push, ← hc.1]
    split_ifs
    · exact cStep_spec_lin hu he hc hs hx hq
    · exact hc.2 i
  | root hx _ ih =>
    intro st st' hc hrun
    simp only [cRun] at hrun
    obtain ⟨q, hq, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    refine ih ⟨by simp [hc.1], fun i => ?_⟩ hrun
    rw [array_getD_push, array_getD_push, ← hc.1]
    split_ifs
    · exact rootStep_spec hu hc hx hq
    · exact hc.2 i

lemma foldl_max_pairs (f : ℕ × ℚ → ℚ) : ∀ (l : List (ℕ × ℚ)) (m : ℚ),
    m ≤ l.foldl (fun m p => max m (f p)) m ∧ ∀ p ∈ l, f p ≤ l.foldl (fun m p => max m (f p)) m
  | [], m => by simp
  | a :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_max_pairs f l (max m (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_trans (le_max_right _ _) h1
    · exact h2 b hb

/-- **Cholesky's method**: if `cholErrUp F A b = some (x, E)`, then `A x = b` (row by row), and
every run of the program `cholProgram` in `F` from `A`, `b` and `1` (products rounded or fused,
sums in any order, square roots correctly rounded: `CRun`) computes each unknown within `E` of
`x`. It does not cover a run that computes `Lᵀ` by columns in another order of operations than
the rows of `cholProgram`'s steps allow (the sums may be in any order), nor overflow outside
`F.max` (the checker refuses inputs where a bound may overflow). -/
theorem cholErrUp_spec {F : Fmt} {A : List (List ℚ)} {b x : List ℚ} {E : ℚ}
    (h : cholErrUp F A b = some (x, E)) {h' : Array ℚ}
    (hr : CRun F (A.flatten ++ b ++ [1]).toArray (cholProgram b.length).1 h') :
    (∀ rb ∈ A.zip b, (List.zipWith (· * ·) rb.1 x).sum = rb.2) ∧
      ∀ z ∈ ((cholProgram b.length).2.toList.map fun i => h'.getD i 0).zip x, |z.1 - z.2| ≤ E := by
  unfold cholErrUp at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨hu, he, -, -, hs⟩ := hc
  obtain ⟨st', hst, hq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  refine ⟨luSolves_spec hs, ?_⟩
  have cl := (cRun_spec hu he hr (close_luStore A b) hst).2
  intro z hz
  rw [List.zip_map_left] at hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  have h1 := cl p.1
  have h2 := le_upQ ((st'.getD p.1 (0, 0)).2 + qabs ((st'.getD p.1 (0, 0)).1 - p.2))
  have h3 := (foldl_max_pairs (fun p => upQ ((st'.getD p.1 (0, 0)).2 +
    qabs ((st'.getD p.1 (0, 0)).1 - p.2))) _ 0).2 p hp
  have hq := qabs_eq ((st'.getD p.1 (0, 0)).1 - p.2)
  have := abs_sub_le (h'.getD p.1 0) (st'.getD p.1 (0, 0)).1 p.2
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  linarith

end Float

end Englib
