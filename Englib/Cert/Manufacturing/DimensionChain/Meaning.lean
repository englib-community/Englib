/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.DimensionChain
public import Englib.Manufacturing.DimensionChain
public import Mathlib.Basic.Real.Basic

/-!
# Dimension-chain certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDimChain.placed`.
* `Cert.VerifiedDimChain.consistent`.
* `Cert.VerifiedDimChain.reference_closes`.
* `Cert.VerifiedDimChain.requirement_holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedDimChain

variable (V : VerifiedDimChain)

/-- **No missing dimension**: two sets of positions (in mm, say, real numbers) that agree with
the same values of the dimensions and at the datum agree at every feature. -/
theorem placed {v q q' : ℕ → ℝ} (hq : V.C.Sat v q) (hq' : V.C.Sat v q') (h0 : q 0 = q' 0) :
    ∀ k < V.C.n, q k = q' k :=
  DimChain.Chain.placed V.tree hq hq' h0

/-- **No redundant dimension**: whatever values the dimensions take, positions of the features
agree with all of them. So two dimensions never fix the same thing twice. -/
theorem consistent (v : ℕ → ℝ) : ∃ q : ℕ → ℝ, q 0 = 0 ∧ V.C.Sat v q :=
  DimChain.Chain.consistent V.tree v

/-- **The reference dimensions add up**: with every dimension at its nominal value, each
reference dimension has the value shown. -/
theorem reference_closes {r : ℕ × ℕ × ℚ} (hr : r ∈ V.refs) {q : ℕ → ℝ}
    (hq : V.C.Sat (fun i => ((V.C.dim i).nom : ℝ)) q) : q r.2.1 - q r.1 = r.2.2 := by
  have h := of_decide_eq_true (List.all_eq_true.1 V.refOk r hr)
  simp only [V.C.posQ_eq] at h
  exact DimChain.Chain.reference_closes V.tree h.1 h.2.1 h.2.2 hq

/-- **The worst-case stack-up meets each limit**: if every dimension is within its tolerance,
the distance from `from` to `to` lies within `[min, max]`. -/
theorem requirement_holds {r : ℕ × ℕ × ℚ × ℚ} (hr : r ∈ V.reqs) {v q : ℕ → ℝ}
    (hv : V.C.InTol v) (hq : V.C.Sat v q) :
    (r.2.2.1 : ℝ) ≤ q r.2.1 - q r.1 ∧ q r.2.1 - q r.1 ≤ r.2.2.2 := by
  have h := of_decide_eq_true (List.all_eq_true.1 V.reqOk r hr)
  simp only [V.C.lowGapQ_eq, V.C.highGapQ_eq] at h
  have g := DimChain.Chain.gap_within V.tree hv hq h.1 h.2.1
  have l1 : (r.2.2.1 : ℝ) ≤ (V.C.lowGap r.1 r.2.1 : ℝ) := by exact_mod_cast h.2.2.1
  have l2 : (V.C.highGap r.1 r.2.1 : ℝ) ≤ r.2.2.2 := by exact_mod_cast h.2.2.2
  exact ⟨l1.trans g.1, g.2.trans l2⟩

end VerifiedDimChain

end Englib.Cert
