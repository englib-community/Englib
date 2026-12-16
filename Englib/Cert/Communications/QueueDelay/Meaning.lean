/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.QueueDelay
public import Englib.Communications.Queue

/-!
# Queue delay certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedQueueDelay.delay_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Packets wait at most the time claimed** with this traffic and any less, and Little's law
holds. -/
theorem VerifiedQueueDelay.delay_le (V : VerifiedQueueDelay) {l' : ℚ} (h : l' ≤ V.l) :
    Queue.delay l' V.mu ≤ V.W ∧ Queue.number V.l V.mu = V.l * Queue.delay V.l V.mu := by
  obtain ⟨h0, h1, hW⟩ := V.ok
  exact ⟨(Queue.delay_mono h h1).trans hW, Queue.little (by linarith) h1⟩

end Englib.Cert
