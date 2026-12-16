/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.Clash
public import Englib.Building.Clash

/-!
# Clash certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedClash.complete`.
* `Cert.VerifiedClash.sound`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Two boxes not listed share no point.** -/
theorem VerifiedClash.complete (V : VerifiedClash) {i j : Fin V.n} (hij : i < j)
    (h : (i.val, j.val) ∉ V.pairs) : ¬ ∃ p, Clash.Mem p (V.box i) ∧ Clash.Mem p (V.box j) :=
  Clash.not_overlap fun ho => h ((V.ok.2 i j hij).1 ho)

end Englib.Cert

namespace Englib.Cert

/-- Two boxes listed do share a point. -/
theorem VerifiedClash.sound (V : VerifiedClash) {i j : Fin V.n} (hij : i < j)
    (h : (i.val, j.val) ∈ V.pairs) : ∃ p, Clash.Mem p (V.box i) ∧ Clash.Mem p (V.box j) :=
  Clash.overlap_common (V.ok.1 i) (V.ok.1 j) ((V.ok.2 i j hij).2 h)

end Englib.Cert
