/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Head-loss laws of pipes, named and versioned: definitions

The definitions of `Englib.Civil.Hydraulic.HeadLossLaw` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400513`
-/

@[expose] public section

namespace Englib

/-- A head-loss law `h = r · Q · |Q| ^ (p / q)`: a name, a version and the exponent as a
fraction. The flow exponent is `1 + p / q`. -/
structure HeadLossLaw where
  /-- The law's name, such as `"hazen-williams"`. -/
  name : String
  /-- Its version; a released version never changes. -/
  version : Nat
  /-- Numerator of the exponent of `|Q|`. -/
  p : Nat
  /-- Denominator of the exponent of `|Q|`. -/
  q : Nat
  /-- The denominator is not zero. -/
  q_pos : 0 < q
  deriving Repr

namespace HeadLossLaw

/-- Flow exponent 2: Darcy–Weisbach with a fixed friction factor, and Chezy–Manning (EPANET 2.2
Users Manual, Table 3.1). -/
def quadraticV1 : HeadLossLaw := ⟨"quadratic", 1, 1, 1, by decide⟩

/-- Flow exponent 1.852: Hazen–Williams (EPANET 2.2 Users Manual, Table 3.1). So `|Q|` is raised
to `0.852 = 213 / 250`. -/
def hazenWilliamsV1 : HeadLossLaw := ⟨"hazen-williams", 1, 213, 250, by decide⟩

/-- The laws Englib knows, by name and version. -/
def known : List HeadLossLaw := [quadraticV1, hazenWilliamsV1]

end HeadLossLaw

end Englib

