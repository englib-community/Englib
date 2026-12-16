/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.TradeOff
public import Englib.Practice.TradeOff
public import Std.Data.HashMap

/-!
# Trade-off certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTradeOff.not_beaten`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **No option beats the chosen one**: none is as good on every criterion and better on
one. -/
theorem VerifiedTradeOff.not_beaten (V : VerifiedTradeOff) (o : Fin V.m) :
    ¬ Pareto.Dominates (V.v o) (V.v V.c) :=
  TradeOff.not_beaten V.ok o

end Englib.Cert
