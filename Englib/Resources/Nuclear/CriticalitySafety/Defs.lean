/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance
public import Englib.Resources.Nuclear.Multiplication.Defs

/-!
# Criticality safety cases and the regulations they follow: definitions

The definitions of `Englib.Resources.Nuclear.CriticalitySafety` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

variable {A : Type}

/-- References of a national text that has these four requirements. -/
structure CriticalityRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Principle on one and two anomalies. -/
  contingencyRef : RuleRef
  /-- What replaces it when it cannot be applied. -/
  alternativeRef : RuleRef
  /-- `k_eff` below `1` with a margin. -/
  marginRef : RuleRef
  /-- Justification of the margin. -/
  justificationRef : RuleRef

/-- An article of the annex of the French decision 2014-DC-0462. -/
def asnRef (article : String) : RuleRef where
  issuer := "Autorité de sûreté nucléaire (ASN)"
  identifier := "Décision 2014-DC-0462, annexe"
  edition := "7 October 2014, approved by the order of 20 November 2014"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Regulations transcribed so far. -/
def criticalityRegulations : List CriticalityRegulation := [
  { country := .france
    name := "asn-2014-dc-0462-v1"
    contingencyRef := asnRef "2-3"
    alternativeRef := asnRef "2-4"
    marginRef := asnRef "3-2.2, first paragraph"
    justificationRef := asnRef "3-2.2, second paragraph" }]

/-- What is left to evidence. -/
def CriticalityRegulation.evidence (R : CriticalityRegulation) : List RuleRef :=
  [R.contingencyRef, R.alternativeRef, R.justificationRef]

variable {R : CriticalityRegulation}

end Nuclear

end Englib

