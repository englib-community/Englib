/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.ToolRoom
public import Englib.Practice.ToolRoom

/-!
# Tool-room certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedToolRoom.room`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every bolt has room for its tool.** -/
theorem VerifiedToolRoom.room (V : VerifiedToolRoom) : ToolRoom.Clear V.sites V.obs := by
  obtain ⟨_, _, _, h⟩ := V.ok
  exact ToolRoom.fastCheck_clear h

end Englib.Cert
