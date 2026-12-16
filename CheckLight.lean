/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

import Englib.Cert.Driver
import Englib.Cert.Registry.Light

/-!
# `englib-check-light`: the checker without Mathlib

The command-line checker for the kinds whose code imports no Mathlib and no `Lean`
(`Englib.Cert.lightKinds`), with the same driver, options and messages as `englib-check`. It is a
few megabytes instead of a hundred, and starts in milliseconds. It refuses the other kinds
("unknown certificate kind") until they are made light too; then it replaces `englib-check`.
-/

open Englib.Cert

/-- The help text. -/
def usage : String :=
  "usage: englib-check-light [--json | --report] CERT.json [CERT.json ...]\n\n" ++
  "  --json:   one JSON line per certificate\n" ++
  "  --report: the same, plus the SHA-256 of the file, the Englib version and commit, and the\n" ++
  "            Lean function and type (its proofs) the verdict rests on\n\n" ++
  "Checks Englib certificates (exact rationals) of these kinds:\n" ++
  String.join (lightKinds.map (·.help)) ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent.\n" ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

/-- Check the files named on the command line. -/
public def main (args : List String) : IO UInt32 :=
  Driver.run lightKinds (fun _ => none) usage args
