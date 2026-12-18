/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

import Englib.Cert.Check
meta import Englib.Cert.Check

/-!
# The command-line checker

The program `englib-check` (`lake build englib-check`): its code imports no Mathlib and no `Lean`,
so it is a few megabytes and starts in milliseconds. `scripts/englib-check` runs the same file in
Lean's interpreter, from a checkout where `lake build` has been run. All the work is in
`Englib.Cert.Check`.

This file stays a `module` with a `public def main`: the main file of a program that is not a
module starts all of Lean, so Lean's compiler would stay in the program (over 100 MB). The
`meta import` gives the interpreter the compiled form of `Englib.Cert.Check`, which a module
does not load for an ordinary import; the program links the same modules either way.
-/

/-- Check the certificate files named on the command line (see `Englib.Cert.Check.usage`). -/
public def main (args : List String) : IO UInt32 := Englib.Cert.Check.run args
