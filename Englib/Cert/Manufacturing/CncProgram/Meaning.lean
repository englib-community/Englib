/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.CncProgram
public import Englib.Manufacturing.Cnc

/-!
# CNC program certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCncProgram.safe`: every move of the program is allowed by the machine, and no
  cylinder of its tool contains a point of any obstacle, at any place of the tool tip.
-/

@[expose] public section

open Englib.Manufacturing.Cnc

namespace Englib.Cert

/-- **Every move of the program is allowed by the machine and clear of every obstacle.** The moves
are those that `Cnc.parse` reads from the program (`V.parsed`), and the trees hold exactly the
prisms of the certificate's obstacles (`V.solidIs`, `V.stockIs`). For each move: the tool tip is in
the travel of the machine at every place it may have (the line for a cutting move, the box of the
two ends for a rapid one); a cutting move has a feed and a spindle speed within the limits; the
tool of the move is in the list; and no cylinder of that tool contains a point of any obstacle
(the cutting part may enter an obstacle marked as stock while it cuts). With cutter compensation
on (`G41`, `G42`; `m.grow` is the reach that the certificate gives, else 0), the travel is smaller
by that reach on each side in the plane and each cylinder is wider by it, so the tool is safe
wherever it really is within that reach of the programmed point. An arc whose centre is computed
from `R` is widened by `rFormPad`. This is about the tool tip
and the shapes listed in the certificate; it does not say that the program makes the right part. -/
theorem VerifiedCncProgram.safe (V : VerifiedCncProgram) :
    ∀ m ∈ V.moves, m.Allowed (V.M.shrink m.grow) ∧
      ∃ t ∈ V.tools, t.number = m.tool ∧ ∀ c ∈ t.cyls, (c.grown m.grow).Clear V.M.rapid m V.S := by
  have hr : ∀ t ∈ V.tools, ∀ c ∈ t.cyls, 0 ≤ c.r := by
    have h := V.toolsGood
    simp only [Englib.Manufacturing.Cnc.toolsOk, List.all_eq_true, decide_eq_true_eq] at h
    exact h
  exact checkMoves_sound hr V.treesGood.1 V.treesGood.2 V.ok

end Englib.Cert
