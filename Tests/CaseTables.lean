/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Case tables: no gap, no overlap

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Case tables: no gap, no overlap -/

open CaseTable in
/-- `x ≤ 1` and `1 < x` cover `[0, 2]` exactly once; `x < 1` and `1 < x` leave a gap at 1. -/
example : partitionOk #[⟨0, 2⟩] [[⟨0, none, some (1, false)⟩], [⟨0, some (1, true), none⟩]] ∧
    partitionOk #[⟨0, 2⟩] [[⟨0, none, some (1, true)⟩], [⟨0, some (1, true), none⟩]] = false := by
  decide +kernel

/-! ## The checker's copies, without Mathlib -/

/-- `isChainB` tests that neighbours are related: `1 < 2 < 3` is increasing, `1, 3, 2` is not. -/
example : isChainB (fun a b : ℕ => decide (a < b)) [1, 2, 3] = true ∧
    isChainB (fun a b : ℕ => decide (a < b)) [1, 3, 2] = false := by
  decide +kernel

open CaseTable in
/-- The checker's `partitionOkQ` agrees with `partitionOk` on the two tables above. -/
example : partitionOkQ #[⟨0, 2⟩] [[⟨0, none, some (1, false)⟩], [⟨0, some (1, true), none⟩]] ∧
    partitionOkQ #[⟨0, 2⟩] [[⟨0, none, some (1, true)⟩], [⟨0, some (1, true), none⟩]] = false := by
  decide +kernel
