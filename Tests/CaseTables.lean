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
