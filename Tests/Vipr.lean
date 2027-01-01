/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Core.Optimization.Vipr

/-!
# Tests: VIPR proofs

No whole number `x` has `2 x = 1`: both sides of the branch `x ≤ 0` or `x ≥ 1` are empty.
-/

namespace Englib.Tests.Vipr

open Englib.Cert

meta def accepts (s : String) : Bool := (verifyVipr { kind := "vipr", proof := s }).toOption.isSome

/-- The proof, with the integer variables and the last step left open. -/
meta def half (ints last : String) : String :=
  s!"VER 1.0\nVAR 1\nx\nINT {ints}\nOBJ min\n0\nCON 2 0\nc0 G 1 1 0 2\nc1 L 1 1 0 2\n\
    RTP infeas\nSOL 0\nDER 5\ndown L 0 1 0 1 \{ asm } -1\nup G 1 1 0 1 \{ asm } -1\n\
    no_down G 1 0 \{ lin 2 0 1 2 -2 } -1\nno_up G 1 0 \{ lin 2 1 1 3 -2 } -1\n{last}\n"

#guard accepts (half "1 0" "none G 1 0 { uns 4 2 5 3 } -1")
-- Without integrality the branch does not cover everything.
#guard !accepts (half "0" "none G 1 0 { uns 4 2 5 3 } -1")
-- A conclusion that still rests on an assumption is not one.
#guard !accepts (half "1 0" "none G 1 0 { lin 1 4 1 } -1")

end Englib.Tests.Vipr
