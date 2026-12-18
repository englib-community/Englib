/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.SinglePoints
public import Englib.Practice.SinglePoints

/-!
# Single-point certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSinglePoints.cut`.
* `Cert.VerifiedSinglePoints.avoid`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every route from the source to the target passes through each part named.** -/
theorem VerifiedSinglePoints.cut (V : VerifiedSinglePoints) {i : ℕ} (hi : i < V.W.cut.size)
    {p : List (Fin V.n)} (hp : V.net.Walk V.s V.t p) : V.W.cut[i] ∈ p :=
  SinglePoints.cut (SinglePoints.check_of_checkB V.ok) hi hp

/-- **Every other part has a way around: a route from the source to the target without it.** -/
theorem VerifiedSinglePoints.avoid (V : VerifiedSinglePoints) {w : Fin V.n} (hs : w ≠ V.s)
    (ht : w ≠ V.t) (hw : w ∉ V.W.cut) : ∃ p, V.net.Walk V.s V.t p ∧ w ∉ p :=
  SinglePoints.avoid (SinglePoints.check_of_checkB V.ok) hs ht hw

end Englib.Cert
