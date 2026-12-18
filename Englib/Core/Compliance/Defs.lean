/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Country

/-!
# Compliance with laws, regulations and standards: definitions

The definitions of `Englib.Core.Compliance` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- The legal force of a text. -/
inductive LegalForce where
  /-- Law, regulation or decision that must be followed. -/
  | binding
  /-- Guide: other means are accepted if justified. -/
  | recommendation
  /-- Standard: followed when a law or contract refers to it. -/
  | standard
  deriving DecidableEq, Repr

/-- The exact text a requirement comes from. Two editions are two texts. -/
structure RuleRef where
  /-- Who issued it (parliament, agency, standards body). -/
  issuer : String
  /-- Identifier of the law or standard. -/
  identifier : String
  /-- Edition, version or consolidation date. -/
  edition : String
  /-- Article or clause. -/
  clause : String
  /-- Where it has legal force; a standard may have none by itself. -/
  jurisdiction : Jurisdiction
  /-- Its legal force. -/
  force : LegalForce
  deriving DecidableEq, Repr

/-- One requirement of a rule, on cases of type `Case`. -/
structure Requirement (Case : Type) where
  /-- Where the requirement is written. -/
  ref : RuleRef
  /-- The cases it covers. -/
  Applies : Case → Prop
  /-- What it demands of the cases it covers. -/
  Holds : Case → Prop

/-- A rule: a list of requirements. -/
structure Rule (Case : Type) where
  /-- The requirements, possibly from several texts. -/
  requirements : List (Requirement Case)

namespace Rule

variable {Case : Type}

/-- **Compliance**: every requirement that applies to the case is met. A case
outside the scope of every requirement complies vacuously: check `Applies`. -/
def Complies (R : Rule Case) (c : Case) : Prop :=
  ∀ r ∈ R.requirements, r.Applies c → r.Holds c

/-- Compliance except for the requirements whose reference is in `evidence`,
which are established outside Lean. -/
def CompliesGiven (R : Rule Case) (evidence : List RuleRef) (c : Case) : Prop :=
  ∀ r ∈ R.requirements, r.ref ∉ evidence → r.Applies c → r.Holds c

/-- Complying with `R` is enough for the property `P`, for example a statement
about a physical model. Never automatic: it has to be proved. -/
def Guarantees (R : Rule Case) (P : Case → Prop) : Prop := ∀ c, R.Complies c → P c

/-- Complying with `R` implies complying with `S`. -/
def AtLeastAsStrictAs (R S : Rule Case) : Prop := R.Guarantees S.Complies

end Rule

end Englib
