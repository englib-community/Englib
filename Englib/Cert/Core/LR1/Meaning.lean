/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.LR1
public import Englib.Core.LR1

/-!
# LR(1): what a verified certificate means

The theorem about verified `cfg-lr1` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedCfgLR1.unambiguous`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Grammar

/-- **The grammar is unambiguous**: every string of tokens has at most one leftmost derivation
from the start symbol, hence at most one parse tree. -/
theorem VerifiedCfgLR1.unambiguous (V : VerifiedCfgLR1) : Unambiguous V.G V.start :=
  LR1.unambiguous V.ok V.sound

end Englib.Cert
