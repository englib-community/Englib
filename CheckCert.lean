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

/-- **Keeps OpenSSL out of the program.** Lean's runtime can report the version of the OpenSSL
library that it holds, through this one C function. The reference is enough for the linker to take
the library in, and a routine that the library runs at exit then keeps all of it: 4 MB, for a
program that uses none of it. With the name defined here, the linker does not open the library.
Nothing calls this function. -/
@[export OpenSSL_version_num]
public def noOpenSSL (_ : Unit) : UInt64 := 0

/-- **Keeps CaDiCaL out of the program.** Lean's runtime prepares this SAT solver when it starts, so
the linker keeps all of it: 1.4 MB, for a program that never calls it. Two options of the linker in
`lakefile.toml` (`--wrap` and `--defsym`) send that one call here instead, and the solver is
dropped. macOS's linker has no such options: there, the solver stays and this function is unused. -/
@[export englib_no_cadical]
public def noCaDiCaL (_ : Unit) : UInt64 := 0

/-- Check the certificate files named on the command line (see `Englib.Cert.Driver.usage`). -/
public def main (args : List String) : IO UInt32 := Englib.Cert.Check.run args
