/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.FlameTemperature
public import Englib.Chemical.FlameTemperature

/-!
# Flame temperature certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFlame.below`.
* `Cert.VerifiedFlame.above`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The flame is at least as hot as `low`**: the products at `low` hold at most the enthalpy
of the reactants. -/
theorem VerifiedFlame.below (V : VerifiedFlame) :
    Gas.hmix (Flame.products V.f V.n V.r) V.Tlo ≤ Gas.hmix (Flame.reactants V.f V.n V.r) V.Tin :=
  (Flame.BracketQ_eq _ _ _ _ _ _ ▸ V.ok).below

/-- **The flame is at most as hot as `high`**: the products at `high` hold at least the
enthalpy of the reactants. -/
theorem VerifiedFlame.above (V : VerifiedFlame) :
    Gas.hmix (Flame.reactants V.f V.n V.r) V.Tin ≤ Gas.hmix (Flame.products V.f V.n V.r) V.Thi :=
  (Flame.BracketQ_eq _ _ _ _ _ _ ▸ V.ok).above

end Englib.Cert
