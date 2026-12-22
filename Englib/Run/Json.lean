/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Run.Json.Basic
public import Englib.Run.Json.Parser
public import Englib.Run.Json.Printer
public import Englib.Run.Json.FromToJson
public import Englib.Run.Json.Scan

/-!
# JSON for the run-time checker

A copy of Lean's JSON (`Lean.Data.Json`: the value, its parser and printer, and the classes
`FromJson` and `ToJson`) in the namespace `Englib.Run`, importing only `Init` and `Std`. Lean's own
copy is part of the `Lean` package, and a program that uses any of that package starts all of
it, the compiler included: 83 MB instead of 3 MB for a program that reads one JSON value. The
copy behaves the same and gives the same messages, so that a certificate gets the same answer;
`deriving Englib.Run.FromJson` comes from `Englib.Run.Deriving`, imported with `meta import`.
-/
