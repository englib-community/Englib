/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: networks that survive k failures (`failure-tolerance`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- A diamond `s – a – t`, `s – b – t`, with a second cable `a – t`; what fails, the claim, the
routes and the cut (JSON text, or empty). -/
def diamond (what : String) (k : Nat) (routes : String) (cut : String := "") : String :=
  "{\"kind\":\"failure-tolerance\",\"of\":\"" ++ what ++ "\",\"parts\":[\"s\",\"a\",\"b\"," ++
  "\"t\"],\"links\":[[\"s\",\"a\"],[\"s\",\"b\"],[\"a\",\"t\"],[\"b\",\"t\"],[\"a\",\"t\"]]," ++
  "\"source\":\"s\",\"target\":\"t\",\"failures\":" ++ toString k ++ ",\"routes\":" ++ routes ++
  (if cut.isEmpty then "" else ",\"cut\":" ++ cut) ++ "}"

/-- Two routes through `a` and `b`. -/
def twoRoutes : String := "[[\"s\",\"a\",\"t\"],[\"s\",\"b\",\"t\"]]"

/-- Whether a certificate is accepted. -/
def ftOk (s : String) : Bool := (Cert.verifyFailureToleranceJson s).toBool

/- Accepted: one failed link, with the exact cut of the two links out of `s`. -/
#guard ftOk (diamond "links" 1 twoRoutes "[0,1]")
/- Accepted: one failed part, with the cut `a`, `b`. -/
#guard ftOk (diamond "parts" 1 twoRoutes "[\"a\",\"b\"]")
/- Refused: two failures need three routes. -/
#guard !ftOk (diamond "links" 2 twoRoutes)
/- Refused: as parts, two routes through `a` share it. -/
#guard !ftOk (diamond "parts" 1 "[[\"s\",\"a\",\"t\"],[\"s\",\"a\",\"t\"]]")
/- Refused: as links, the routes `s a t` twice share the link `s – a`. -/
#guard !ftOk (diamond "links" 1 "[[\"s\",\"a\",\"t\"],[\"s\",\"a\",\"t\"]]")
/- Refused: the cables into `t` from `a` do not separate `t` (the link `b – t` is left). -/
#guard !ftOk (diamond "links" 1 twoRoutes "[2,4]")
/- Refused: a route that does not reach the target. -/
#guard !ftOk (diamond "links" 0 "[[\"s\",\"a\"]]")
/- Refused: a step with no link. -/
#guard !ftOk (diamond "links" 0 "[[\"s\",\"t\"]]")
/- Refused: the cut holds the target. -/
#guard !ftOk (diamond "parts" 1 twoRoutes "[\"t\"]")

/-- With a certificate about links, any `k` failed links leave a route. -/
example (V : Cert.VerifiedFailureTolerance) (h : V.ofLinks = true) (F : Finset ℕ)
    (hF : F.card ≤ V.k) :
    ∃ r ∈ V.routes, FailureTolerance.Walks V.net V.s V.t r ∧ ∀ i ∈ r.2, i ∉ F :=
  V.survives_links h F hF

end Englib.Tests
