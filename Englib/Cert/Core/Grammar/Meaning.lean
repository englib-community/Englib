/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Grammar
public import Englib.Core.Grammar

/-!
# Grammar: what a verified one means

The theorems about verified `cfg-ll1` and `cfg-ambiguous` certificates, apart from the checker
so that the checker runs without Mathlib.

## Main statements

* `Cert.VerifiedCfgLL1.unambiguous`, `Cert.VerifiedCfgAmbiguous.ambiguous`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Grammar

/-- **The grammar is unambiguous**: every string of tokens has at most one leftmost derivation
from the start symbol, hence at most one parse tree. -/
theorem VerifiedCfgLL1.unambiguous (V : VerifiedCfgLL1) : Unambiguous V.G V.start :=
  LL1.unambiguous V.ok

/-- **The grammar is ambiguous**: the string has two different leftmost derivations. -/
theorem VerifiedCfgAmbiguous.ambiguous (V : VerifiedCfgAmbiguous) : Ambiguous V.G V.start :=
  ⟨V.q₁, V.q₂, V.w, V.ne, V.h₁, V.h₂⟩

end Englib.Cert
