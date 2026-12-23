/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Float.Error
public import Englib.Core.Float.Error
public import Englib.Core.Float.Loop
public import Englib.Core.Float.Cholesky
public import Englib.Core.Float.Expr

/-!
# Floating-point error bound certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFloatErrorBound.sum`, `.dot`, `.horner`, `.lower`, `.upper`, `.lu`, `.ldlt`,
  `.cholesky`, `.recurrence`, `.loop`, `.formula`: every run of the algorithm in the format is
  within the claimed bound of the exact result.
-/

@[expose] public section

open Englib.Float

namespace Englib.Cert.VerifiedFloatErrorBound

variable (V : VerifiedFloatErrorBound)

/-- **A sum**: every floating-point sum of the terms, in any order and grouping, each addition
rounded in the format, is within the claimed bound of the exact sum. -/
theorem sum {ts : List ℚ} (h : V.algo = .sum ts) {y : ℚ} (hy : TSum V.F ts y) :
    |y - ts.sum| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (sumErrUp_spec e hy).trans V.hle

/-- **A dot product**: every floating-point dot product of `a` and `b` (each product rounded or
fused, the sum in any order and grouping) is within the claimed bound of `Σ aᵢ bᵢ`. -/
theorem dot {a b : List ℚ} (h : V.algo = .dot a b) {y : ℚ}
    (hy : RSum V.F (List.zipWith (· * ·) a b) y) :
    |y - (List.zipWith (· * ·) a b).sum| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (dotErrUp_spec e hy).trans V.hle

/-- **Horner's rule**: every evaluation of the polynomial by Horner's rule in the format, with
or without fused multiply-add, is within the claimed bound of its exact value. -/
theorem horner {as : List ℚ} {x : ℚ} (h : V.algo = .horner as x) {y : ℚ}
    (hy : Horner V.F x as y) : |y - hornerEval x as| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (hornerErrUp_spec e hy).trans V.hle

/-- **Forward substitution**: every solution of `L x = b` computed by forward substitution in
the format (each row's sum in any order, products rounded or fused, then the division rounded)
has every unknown within the claimed bound of the exact one (the exact forward substitution of
the same rows, `triExact`). -/
theorem lower {L : List (List ℚ)} {b : List ℚ} (h : V.algo = .lower L b) {xs : List ℚ}
    (hx : TriSolve V.F (lowerRows L b) xs) :
    ∀ z ∈ xs.zip (triExact (lowerRows L b)), |z.1 - z.2| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact fun z hz => (triErrUp_spec e hx z hz).trans V.hle

/-- **Back substitution**: the same for `U x = b`, `U` upper triangular. -/
theorem upper {U : List (List ℚ)} {b : List ℚ} (h : V.algo = .upper U b) {xs : List ℚ}
    (hx : TriSolve V.F (upperRows U b) xs) :
    ∀ z ∈ xs.zip (triExact (upperRows U b)), |z.1 - z.2| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact fun z hz => (triErrUp_spec e hx z hz).trans V.hle

/-- **LU factorization**: every solution of `A x = b` computed in the format by LU
factorization (Doolittle, no pivoting) and forward and back substitution, from the inputs as
given (each row's sum in any order, products rounded or fused), has every unknown within the
claimed bound of an exact solution `xs` of `A x = b`. -/
theorem lu {A : List (List ℚ)} {b : List ℚ} (h : V.algo = .lu A b) {h' : Array ℚ}
    (hr : SlpRun V.F (A.flatten ++ b ++ [1]).toArray (luProgram b.length).1 h') :
    ∃ xs : List ℚ, (∀ rb ∈ A.zip b, (List.zipWith (· * ·) rb.1 xs).sum = rb.2) ∧
      ∀ z ∈ ((luProgram b.length).2.toList.map fun i => h'.getD i 0).zip xs,
        |z.1 - z.2| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  simp only [FloatAlgo.errUp] at e
  obtain ⟨r, hr', e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e with hs
  have he : r.2 = V.err := Option.some.inj e
  exact ⟨r.1, luSolves_spec hs, fun z hz =>
    ((luErrUp_spec (E := r.2) hr' hr z hz).trans he.le).trans V.hle⟩

/-- **`L D Lᵀ` factorization**: every solution of `A x = b`, `A` symmetric, computed in the
format by `L D Lᵀ` factorization (no pivoting) and the three substitutions, from the inputs as
given, has every unknown within the claimed bound of an exact solution `xs` of `A x = b`. -/
theorem ldlt {A : List (List ℚ)} {b : List ℚ} (h : V.algo = .ldlt A b) {h' : Array ℚ}
    (hr : SlpRun V.F (A.flatten ++ b ++ [1, 0, -1]).toArray (ldltProgram b.length).1 h') :
    ∃ xs : List ℚ, (∀ rb ∈ A.zip b, (List.zipWith (· * ·) rb.1 xs).sum = rb.2) ∧
      ∀ z ∈ ((ldltProgram b.length).2.toList.map fun i => h'.getD i 0).zip xs,
        |z.1 - z.2| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  simp only [FloatAlgo.errUp] at e
  obtain ⟨r, hr', e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e with hs
  have he : r.2 = V.err := Option.some.inj e
  exact ⟨r.1, luSolves_spec hs, fun z hz =>
    ((ldltErrUp_spec (E := r.2) hr' hr z hz).trans he.le).trans V.hle⟩

/-- **Cholesky's method**: every solution of `A x = b`, `A` symmetric positive definite,
computed in the format by Cholesky's method `A = L Lᵀ` (no pivoting, square roots correctly
rounded) and the two substitutions, from the inputs as given, has every unknown within the
claimed bound of an exact solution `xs` of `A x = b`. -/
theorem cholesky {A : List (List ℚ)} {b : List ℚ} (h : V.algo = .cholesky A b) {h' : Array ℚ}
    (hr : CRun V.F (A.flatten ++ b ++ [1]).toArray (cholProgram b.length).1 h') :
    ∃ xs : List ℚ, (∀ rb ∈ A.zip b, (List.zipWith (· * ·) rb.1 xs).sum = rb.2) ∧
      ∀ z ∈ ((cholProgram b.length).2.toList.map fun i => h'.getD i 0).zip xs,
        |z.1 - z.2| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  simp only [FloatAlgo.errUp] at e
  obtain ⟨r, hr', he⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨h1, h2⟩ := cholErrUp_spec (x := r.1) (E := r.2) hr' hr
  exact ⟨r.1, h1, fun z hz => ((h2 z hz).trans he.le).trans V.hle⟩

/-- **Recurrences**: every run in the format of `x_{t+1} = A x_t + B u_t` from `x₀` (each
component a dot product, products rounded or fused, in any order), with any inputs `|u_t| ≤ U`,
computes every state within the claimed bound of the exact state for the same inputs: at every
step up to `steps`, or at every step if `steps` is not given. -/
theorem recurrence {A B : List (List ℚ)} {x0 : List ℚ} {U : ℚ} {steps : Option ℕ} {X E : ℚ}
    (h : V.algo = .recurrence A B x0 U steps X E) {xh u : ℕ → List ℚ} (hx0 : xh 0 = x0)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep V.F A B (xh t ++ u t) (xh (t + 1))) (t : ℕ)
    (ht : ∀ k, steps = some k → t ≤ k) :
    List.Forall₂ (fun a b => |a - b| ≤ V.bound) (xh t) (recTraj A B x0 u t) := by
  have e := V.herr
  rw [h] at e
  exact (recErrUp_spec e hx0 hub hlu hrun t ht).imp fun _ _ k => k.trans V.hle

/-- **Loops contracting over several steps**: every run in the format of
`x_{t+1} = A x_t + B u_t` from `x₀` (each component a dot product, products rounded or fused, in
any order), with any inputs `|u_t| ≤ U`, computes every state within the claimed bound of the
exact state for the same inputs, at every step. -/
theorem loop {A B : List (List ℚ)} {x0 : List ℚ} {U X : ℚ} {N : ℕ}
    (h : V.algo = .loop A B x0 U X N) {xh u : ℕ → List ℚ} (hx0 : xh 0 = x0)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep V.F A B (xh t ++ u t) (xh (t + 1))) (t : ℕ) :
    List.Forall₂ (fun a b => |a - b| ≤ V.bound) (xh t) (recTraj A B x0 u t) := by
  have e := V.herr
  rw [h] at e
  exact (loopErrUp_spec e hx0 hub hlu hrun t).imp fun _ _ k => k.trans V.hle

/-- **Formulas**: every run in the format of the formula on its inputs (each operation rounded
with the model of the certificate and keeping its exact result when that is a number of the
format, `RoundsE`; square roots rounded, `RoundsSqrt`; negations exact) gives a result (its last
value) within the claimed bound of the exact result of the formula, over the reals. -/
theorem formula {xs : List ℚ} {prog : List ENode} (h : V.algo = .formula xs prog) {zs : List ℚ}
    (hrun : ERun V.F V.ex xs prog zs) :
    |(zs.getLast? |>.getD 0 : ℝ) -
        ((eExact (xs.map fun x : ℚ => (x : ℝ)) prog).getLast? |>.getD 0)| ≤ V.bound := by
  have e := V.herr
  rw [h] at e
  exact (exprErrUp_spec e hrun).trans (by exact_mod_cast V.hle)

end Englib.Cert.VerifiedFloatErrorBound
