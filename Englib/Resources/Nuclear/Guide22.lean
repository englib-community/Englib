/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# The French guide no. 22 on the design of pressurised water reactors

One reference, shared by the plant and core design checks: an article of the ASN guide no. 22,
"conception des réacteurs à eau sous pression", edition of 18 July 2017. It is a
recommendation, in force in France.

## Main definitions

* `Nuclear.guideRef`: the reference to one article of the guide.

## Tags

nuclear, regulation, France, ASN, guide

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- An article of the French guide no. 22. -/
def guideRef (article : String) : RuleRef where
  issuer := "Autorité de sûreté nucléaire (ASN)"
  identifier := "Guide no. 22, conception des réacteurs à eau sous pression"
  edition := "18 July 2017"
  clause := article
  jurisdiction := .country .france
  force := .recommendation

end Nuclear

end Englib
