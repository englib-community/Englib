/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Construction.Lifts
public import Englib.Civil.Construction.Lifts
public import Std.Data.HashMap

/-!
# Lift certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLifts.within_chart`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every lift is within its crane's chart**, read at the next larger listed radius. -/
theorem VerifiedLifts.within_chart (V : VerifiedLifts) {k : ℕ} (hk : k < V.m) :
    let chart := V.charts.getD (V.crane k) #[]
    V.r k ≤ Lifts.rad chart (V.row k) ∧ (∀ i < V.row k, Lifts.rad chart i < V.r k) ∧
      V.w k ≤ V.share * Lifts.cap chart (V.row k) :=
  Lifts.within_chart V.ok hk

end Englib.Cert
