/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: assurance cases (GSN)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

/-- A goal, a strategy and a solution with a passing test; `g` is the goal's links. -/
def gsnCase (g : Array String) (status : String) : Cert.AssuranceCaseLit :=
  { kind := "assurance-case", elements := #[
    { id := "G1", type := "goal", text := "a", supportedBy := some g,
      inContextOf := some #["C1"] },
    { id := "C1", type := "context", text := "c" },
    { id := "S1", type := "strategy", text := "s", supportedBy := some #["G2"] },
    { id := "G2", type := "goal", text := "b", supportedBy := some #["Sn1"] },
    { id := "Sn1", type := "solution", text := "t",
      evidence := some #[{ method := "test", ref := "T1", status := some status }] }] }

/-- The error of a case, or `""`. -/
def gsnError (c : Cert.AssuranceCaseLit) (certs : String → Option String := fun _ => none) :
    String :=
  match Cert.verifyAssuranceCase c certs with
  | .error e => e
  | .ok _ => ""

-- The case passes; its top goal is G1 and its test is evidence still needed.
#guard (match Cert.verifyAssuranceCase (gsnCase #["S1"] "passed") (fun _ => none) with
  | .ok V => V.tops == ["G1"] && V.unchecked == ["test T1 (Sn1)"] && V.c.n == 5
  | .error _ => false)
-- A goal supported by a context: not a link GSN permits.
#guard (gsnError (gsnCase #["S1", "C1"] "passed")).startsWith
  "G1 is supported by C1: a goal cannot be supported by a context"
-- An open test leaves the solution without passing evidence.
#guard (gsnError (gsnCase #["S1"] "open")).startsWith
  "1 element of the argument does not lead to passing evidence yet: Sn1"
-- A failed test refuses the case.
#guard gsnError (gsnCase #["S1"] "failed") == "Sn1: its test T1 failed"
-- A circle: G2 supported by G1 as well.
#guard (gsnError { gsnCase #["S1"] "passed" with
    elements := (gsnCase #["S1"] "passed").elements.modify 3
      (fun e => { e with supportedBy := some #["Sn1", "G1"] }) }).startsWith
  "G1 → S1 → G2 → G1: these SupportedBy links go round in a circle"
-- A certificate that fails refuses the case.
#guard (gsnError { kind := "assurance-case", elements := #[
    { id := "G1", type := "goal", text := "a", supportedBy := some #["Sn1"] },
    { id := "Sn1", type := "solution", text := "t",
      evidence := some #[{ method := "certificate", ref := "x.json" }] }] }
  (fun _ => some "no")) == "Sn1: its certificate x.json fails: no"
-- An undeveloped goal is a gap; an undeveloped solution is refused.
#guard (gsnError { kind := "assurance-case", elements := #[
    { id := "G1", type := "goal", text := "a", undeveloped := some true }] }).endsWith
  "G1 \"a\" (undeveloped)"
#guard (gsnError { kind := "assurance-case", elements := #[
    { id := "Sn1", type := "solution", text := "a", undeveloped := some true }] }).startsWith
  "Sn1: only a goal or a strategy can be undeveloped"
-- Ranks: a chain and a circle.
#guard (match Cert.gsnRanks #[[1], [2], []] with | .ok r => r == #[2, 1, 0] | .error _ => false)
#guard (match Cert.gsnRanks #[[1], [2], [0]] with | .error c => c == [0, 1, 2, 0] | .ok _ => false)
