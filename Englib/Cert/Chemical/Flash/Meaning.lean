/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.Flash
public import Englib.Chemical.Flash

/-!
# Flash certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFlash.share_mem`.
* `Cert.VerifiedFlash.exists_split`.
-/

@[expose] public section

open Englib.Run Finset
open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every split lies in the bracket.** -/
theorem VerifiedFlash.share_mem (V : VerifiedFlash) {x y : Fin V.n → ℝ} {v : ℝ}
    (hs : Flash.IsSplit (fun i => (V.feed.z i : ℝ)) (fun i => (V.feed.k i : ℝ)) x y v) :
    (V.feed.lo : ℝ) ≤ v ∧ v ≤ V.feed.hi := by
  have h_V_ok := V.ok
  simp only [Englib.Flash.Feed.CheckQ_eq] at h_V_ok
  exact Flash.Feed.share_mem h_V_ok hs

end Englib.Cert

namespace Englib.Cert


/-- **There is a split.** -/
theorem VerifiedFlash.exists_split (V : VerifiedFlash) : ∃ v x y,
    Flash.IsSplit (fun i => (V.feed.z i : ℝ)) (fun i => (V.feed.k i : ℝ)) x y v := by
  have h_V_ok := V.ok
  simp only [Englib.Flash.Feed.CheckQ_eq] at h_V_ok
  exact Flash.Feed.exists_split h_V_ok

end Englib.Cert
