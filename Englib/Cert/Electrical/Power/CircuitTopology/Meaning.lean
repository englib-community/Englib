/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.CircuitTopology
public import Englib.Electrical.Power.CircuitTopology
public import Mathlib.Analysis.Complex.Basic

/-!
# Circuit-topology certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTopo.within_ratings`: every cable and device within its rating.
* `Cert.VerifiedTopo.fed`: every load is fed.
* `Cert.VerifiedTopo.protection`: every load is protected.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedTopo

variable (V : VerifiedTopo)

/-- **Every cable and device within its rating**: for AC currents (complex amperes) that obey
Kirchhoff's law at every part, with each part drawing at most its design current, the cable that
feeds each part carries at most its rating; a protective device carries at most its rated
current; and the nearest device upstream of each cable is rated no higher than the cable. -/
theorem within_ratings {load I : ℕ → ℂ} (hI : V.N.KCL load I)
    (hL : ∀ k < V.N.n, ‖load k‖ ≤ V.N.L k) {k : ℕ} (hk : k < V.N.n)
    (hs : V.N.src k = false) :
    ‖I k‖ ≤ V.N.rating k ∧ (V.N.dev k = true → ‖I k‖ ≤ V.N.devRating k) ∧
      ∀ d, V.N.guard k = some d → (V.N.devRating d : ℝ) ≤ V.N.rating k :=
  Topo.Net.within_ratings (V.N.ratingOkQ_eq ▸ V.ratings) hI hL hk hs

/-- **Every load is fed** from some source by a chain of cables. -/
theorem fed {l : Fin V.N.n} (hl : V.N.isLoad l = true) :
    ∃ s : Fin V.N.n, V.N.src s = true ∧ (V.N.graph fun _ => true).Reach s l :=
  Topo.Net.fed V.graph hl

/-- **Every load is protected**: with the cables that touch a protective device cut, no load is
joined to any source. -/
theorem protection {l s : Fin V.N.n} (hl : V.N.isLoad l = true) (hs : V.N.src s = true) :
    ¬ V.N.cut.Reach s l :=
  Topo.Net.protection V.graph hl hs

end VerifiedTopo

end Englib.Cert
