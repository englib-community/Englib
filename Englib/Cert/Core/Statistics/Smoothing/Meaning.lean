/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.Smoothing
public import Englib.Core.Statistics.Binomial
public import Englib.Core.Statistics.Smoothing

/-!
# Smoothing: what a verified certificate means

The theorems about verified `smoothing-radius` certificates, apart from the checker so that the
checker runs without Mathlib.

## Main statements

* `Cert.VerifiedSmoothing.needs`: what the class needs to keep the radius.
* `Cert.VerifiedSmoothing.rejects`.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory
open scoped unitInterval

namespace Englib.Cert.VerifiedSmoothing

variable (V : VerifiedSmoothing) {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **If the class comes with probability at least `1 − bound` at `x`, it is the most frequent
answer at every input within the radius**: it comes there with a probability above a half. `f` is
any classifier that is measurable for this class, of any size and in any dimension. -/
theorem needs {f : E → K} {a : K} (hf : MeasurableSet (f ⁻¹' {a})) {x x' : E}
    (hx : ‖x' - x‖ < V.radius) (hp : 1 - (V.bound : ℝ) ≤ Smoothing.prob f V.sigma x a) :
    1 / 2 < Smoothing.prob f V.sigma x' a := by
  refine Smoothing.half_lt_prob hf (by exact_mod_cast V.pos.1) hx (le_trans ?_ hp)
  have h := V.radius_ok
  unfold radiusOk at h
  split at h
  · rename_i q hq
    have h1 := Smoothing.Phi_le_PhiUp hq
    have h2 : (q : ℝ) ≤ 1 - V.bound := by exact_mod_cast of_decide_eq_true h
    push_cast at h1
    exact h1.trans h2
  · simp at h

/-- **If some input within the radius lost the class, so many hits had a probability at most
`risk`**: suppose that at `x'`, within the radius of `x`, the class is not the answer to more than
half of the noisy copies. Then, `p` being the probability of another answer at `x`, at most
`samples − hits` other answers in `samples` independent draws (Mathlib's binomial distribution) has
probability at most `risk`. So, at confidence `1 − risk`, there is no such input. -/
theorem rejects {f : E → K} {a : K} (hf : MeasurableSet (f ⁻¹' {a})) {x x' : E}
    (hx : ‖x' - x‖ < V.radius) (hlost : Smoothing.prob f V.sigma x' a ≤ 1 / 2) (p : I)
    (hp : (p : ℝ) = 1 - Smoothing.prob f V.sigma x a) :
    Bin(V.samples, p).real (Set.Iic (V.samples - V.hits)) ≤ (V.risk : ℝ) := by
  refine Statistics.binomial_Iic_le_of_le V.pos.2 (by
    exact_mod_cast (Statistics.binomCdf_eq _ _ _).trans_le (Statistics.cdf_le_of_tailOk V.tail))
    p ?_
  by_contra h
  exact absurd (V.needs hf hx (by linarith [not_le.1 h])) (not_lt.2 hlost)

end Englib.Cert.VerifiedSmoothing
