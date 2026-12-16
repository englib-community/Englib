/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Reinforced concrete sections: axial force and moment from a plane of strain: definitions

The definitions of `Englib.Civil.Concrete.Interaction` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Concrete

namespace Interaction

/-- The parabola-rectangle law of the concrete in compression. -/
structure Law (K : Type) where
  /-- Largest stress. -/
  fc : K
  /-- Strain at which the largest stress is reached. -/
  e : K
  /-- Exponent of the parabola. -/
  n : Nat

namespace Law

end Law

noncomputable section

namespace Law

end Law

end

/-- A layer of concrete: one width between two depths. -/
structure Layer (K : Type) where
  /-- Depth of its top. -/
  top : K
  /-- Depth of its bottom. -/
  bottom : K
  /-- Width. -/
  width : K

/-- A bar of steel (or a group of bars at one depth). -/
structure Bar (K : Type) where
  /-- Depth. -/
  depth : K
  /-- Area. -/
  area : K

/-- Elastic, then plastic steel: stress `E s` kept between `−f_y` and `f_y`. -/
structure Steel (K : Type) where
  /-- Yield stress. -/
  fy : K
  /-- Modulus. -/
  modulus : K

/-- A section: its concrete law, its steel, its layers of concrete and its bars. -/
structure Section (K : Type) where
  /-- Law of the concrete. -/
  law : Law K
  /-- Steel. -/
  steel : Steel K
  /-- Layers of concrete. -/
  layers : List (Layer K)
  /-- Bars. -/
  bars : List (Bar K)

/-- The stress of the steel for the strain `s`. Over `Rat`, the model's `stress` (`stressQ_eq`). -/
def Steel.stressQ (st : Steel Rat) (s : Rat) : Rat := max (-st.fy) (min st.fy (st.modulus * s))

namespace Section

end Section

noncomputable section

namespace Law

end Law

end

namespace Law

variable (L : Law Rat)

end Law

namespace Section

variable (S : Section Rat)

end Section

end Interaction

end Concrete

end Englib
