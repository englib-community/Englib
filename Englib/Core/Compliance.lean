/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance.Defs
public import Englib.Core.Country

/-!
# Compliance with laws, regulations and standards

Engineering builds on mathematics and physics, but in many domains what
establishes that something is acceptable is that it **respects a rule**: a
national law, an international regulation, a technical standard. This module
makes compliance a kind of claim of its own, separate from claims about a
physical model.

A rule is written by people, and says where it applies. Some of its
requirements can be computed; others are established by evidence (a test, an
inspection, the signature of a qualified person). Both appear here, and the
second kind always stays visible as a hypothesis.

## Main definitions

* `RuleRef`: the exact text meant (issuer, identifier, edition, clause,
  jurisdiction).
* `Requirement Case`, `Rule Case`: requirements on a type of cases, each with
  its scope of application.
* `Rule.Complies`: every applicable requirement is met.
* `Rule.CompliesGiven`: the same, except for requirements left to evidence.
* `Rule.Guarantees`, `Rule.AtLeastAsStrictAs`: how a rule relates to a property
  of a model and to another rule.

## Main statements

* `Rule.CompliesGiven.complies`: checks plus evidence give compliance.
* `Rule.Guarantees.of_stricter`, `Rule.AtLeastAsStrictAs.trans`.

## Implementation notes

A proof of `Complies` is about the **Lean transcription** of a rule. It does
not show that the transcription is faithful, that the case data are true,
that the rule is in force at the place and date, or that an authority agrees.
Compliance does not imply physical safety, and a safe design need not comply:
either direction needs its own theorem (`Guarantees`). Rules are data of type
`Rule`; none is built in. Only `Core.Country` and Lean core are imported.

## Tags

regulation, standard, law, compliance, design code

## Summary

- Listed as: `Core.Compliance` (Lean core only)
- Contents: laws, regulations and standards: exact references, scope, requirements
- Results: compliance from checks **plus explicit evidence**; stricter rules
-/

@[expose] public section

namespace Englib

namespace Rule

variable {Case : Type}

/-- **Checks plus evidence give compliance.** The hypothesis `he` is exactly
what the evidence has to establish. -/
theorem CompliesGiven.complies {R : Rule Case} {evidence : List RuleRef} {c : Case}
    (h : R.CompliesGiven evidence c)
    (he : ∀ r ∈ R.requirements, r.ref ∈ evidence → r.Applies c → r.Holds c) :
    R.Complies c := fun r hr ha =>
  if hm : r.ref ∈ evidence then he r hr hm ha else h r hr hm ha

/-- Compliance without evidence is compliance. -/
theorem compliesGiven_nil {R : Rule Case} {c : Case} :
    R.CompliesGiven [] c ↔ R.Complies c :=
  ⟨fun h r hr => h r hr (by simp), fun h r hr _ => h r hr⟩

/-- Every rule is at least as strict as itself. -/
theorem AtLeastAsStrictAs.refl (R : Rule Case) : R.AtLeastAsStrictAs R := fun _ h => h

/-- Strictness is transitive. -/
theorem AtLeastAsStrictAs.trans {R S T : Rule Case} (h₁ : R.AtLeastAsStrictAs S)
    (h₂ : S.AtLeastAsStrictAs T) : R.AtLeastAsStrictAs T := fun c h => h₂ c (h₁ c h)

/-- A stricter rule guarantees whatever the weaker one guarantees. -/
theorem Guarantees.of_stricter {R S : Rule Case} {P : Case → Prop}
    (h : S.Guarantees P) (hRS : R.AtLeastAsStrictAs S) : R.Guarantees P :=
  fun c hc => h c (hRS c hc)

end Rule

end Englib
