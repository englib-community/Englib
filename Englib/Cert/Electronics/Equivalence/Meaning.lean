/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Equivalence
public import Englib.Electronics.SeqEquivalence

/-!
# Logic-equivalence certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLogicEquivalence.equivalent`.
* `Cert.VerifiedSeqEquivalence.equivalent`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The two netlists do the same**: for every input and state, and any values on the nets
that obey every gate of each, the outputs and the next state agree. -/
theorem VerifiedLogicEquivalence.equivalent (V : VerifiedLogicEquivalence) {x st wL wR : ℕ → Bool}
    (hL : V.L.Consistent x st wL) (hR : V.R.Consistent x st wR) :
    (V.L.outs ++ V.L.ffD).map wL = (V.R.outs ++ V.R.ffD).map wR :=
  Netlist.equivalent V.ok hL hR

/-- **The two netlists do the same after reset**: for every input sequence, runs started in
the reset states give the same outputs at every clock step (and the invariant holds). -/
theorem VerifiedSeqEquivalence.equivalent (V : VerifiedSeqEquivalence) {x wL wR : ℕ → ℕ → Bool}
    (hL : V.L.Steps x wL) (hR : V.R.Steps x wR)
    (h0L : ∀ j < V.L.nFF, wL 0 (V.L.nIn + j) = V.reset.1.getD j false)
    (h0R : ∀ j < V.R.nFF, wR 0 (V.R.nIn + j) = V.reset.2.getD j false) :
    ∀ t, V.L.outs.map (wL t) = V.R.outs.map (wR t) :=
  fun t => (Netlist.seq_equivalent V.ok hL hR h0L h0R t).1

end Englib.Cert
