/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.FailureTolerance
public import Englib.Practice.FailureTolerance

/-!
# Networks that survive k failures: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFailureTolerance.survives_links`, `survives_parts`.
* `Cert.VerifiedFailureTolerance.cut_links`, `cut_parts`.
-/

@[expose] public section

open Englib.FailureTolerance

namespace Englib.Cert.VerifiedFailureTolerance

variable (V : VerifiedFailureTolerance)

/-- **Any `k` failed links leave a route** (a certificate about links): for every set of at
most `k` failed links, some route from the source to the target uses none of them. -/
theorem survives_links (h : V.ofLinks = true) (F : Finset ℕ) (hF : F.card ≤ V.k) :
    ∃ r ∈ V.routes, Walks V.net V.s V.t r ∧ ∀ i ∈ r.2, i ∉ F :=
  FailureTolerance.survives_links V.walks (V.disjoint.1 h) F (by have := V.enough; omega)

/-- **Any `k` failed parts leave a route** (a certificate about parts): for every set of at
most `k` failed parts, some route from the source to the target has none of them between its
ends. -/
theorem survives_parts (h : V.ofLinks = false) (F : Finset (Fin V.n)) (hF : F.card ≤ V.k) :
    ∃ r ∈ V.routes, Walks V.net V.s V.t r ∧ ∀ x ∈ inner r, x ∉ F :=
  FailureTolerance.survives_parts V.walks (V.disjoint.2 h) F (by have := V.enough; omega)

/-- **Every route uses a link of the cut**, so losing it separates the target from the
source. -/
theorem cut_links : ∀ c ∈ V.linkCut, ∀ r : Route V.n, Walks V.net V.s V.t r →
    ∃ i ∈ r.2, i ∈ c.val := fun c _ _ hw =>
  let ⟨_, _, h⟩ := c.property
  FailureTolerance.cut_links h hw

/-- **Every route passes through a part of the cut**, so losing it separates the target from
the source. -/
theorem cut_parts : ∀ c ∈ V.partCut, ∀ r : Route V.n, Walks V.net V.s V.t r →
    ∃ x ∈ r.1, x ∈ c.val := fun c _ _ hw =>
  let ⟨_, _, h⟩ := c.property
  FailureTolerance.cut_parts h hw

end Englib.Cert.VerifiedFailureTolerance
