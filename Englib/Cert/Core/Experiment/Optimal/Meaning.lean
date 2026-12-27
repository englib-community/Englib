/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Experiment.Optimal
public import Englib.Core.Experiment.Optimal

/-!
# What a verified `optimal-design` certificate proves

The meaning of `Englib.Cert.Core.Experiment.Optimal`, apart so that the checker runs without
Mathlib. Points, levels and shares are real numbers.

## Main statements

* `Cert.VerifiedOptimal.det_le`: **no plan on the domain has an information matrix with a greater
  determinant, by more than the efficiency says**.
* `Cert.VerifiedOptimal.spread_le`, `exists_spread_ge`: **the variance of the fitted value is at
  most `p / e` everywhere, and every other plan reaches at least `p` somewhere**.

## Tags

certificate, optimal design, D-optimal, G-optimal, efficiency
-/

@[expose] public section

open Finset

namespace Englib.Cert

open Englib.Optimal

namespace VerifiedOptimal

variable (V : VerifiedOptimal) {ι : Type} [Fintype ι] {T : ι → ℕ → ℝ} {w : ι → ℝ}

/-- **The D-efficiency is at least `e`**: for any points `T i` of the domain and shares `w i ≥ 0`
with sum 1, `det M' · e^p ≤ det M`, with `p` the number of terms. -/
theorem det_le (hT : ∀ i, T i ∈ V.P.set) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    (infoR T w V.P.f).det * (V.P.eff : ℝ) ^ V.P.model.size ≤ V.P.M.det :=
  Problem.det_le V.ok hT hw h1

/-- **The fitted value**: `f(x)ᵀ M⁻¹ f(x) ≤ p / e` at every point of the domain. -/
theorem spread_le {x : ℕ → ℝ} (hx : x ∈ V.P.set) :
    quadForm V.P.GR (fun a => V.P.f a x) ≤ V.P.model.size / V.P.eff :=
  Problem.spread_le V.ok hx

/-- **The G-efficiency is at least `e`**: in every plan whose information matrix has an inverse
`G'`, some of its own points has `f(x)ᵀ G' f(x) ≥ p`, while the checked plan stays below `p / e`. -/
theorem exists_spread_ge (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {G' : Matrix (Fin V.P.model.size) (Fin V.P.model.size) ℝ} (hG : G' * infoR T w V.P.f = 1) :
    ∃ i, (V.P.model.size : ℝ) ≤ quadForm G' fun a => V.P.f a (T i) :=
  Problem.exists_spread_ge hw h1 hG

end VerifiedOptimal

end Englib.Cert
