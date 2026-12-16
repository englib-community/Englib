/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean
import Std.Data.HashMap

/-!
# Axiom audit for Englib

Loads the compiled `Englib` library and finds every axiom that **any** declaration
in an `Englib.*` module depends on, by searching the declaration terms themselves.
Anything outside Lean's three standard axioms fails the audit: in particular
`sorryAx` (a `sorry` anywhere) and the axioms that `native_decide` adds
(`Lean.ofReduceBool`, or the auxiliary `…native_decide.ax…` axioms of recent Lean
versions). On failure, it names every Englib declaration that reaches a bad axiom.

Usage (after `lake build`):

    lake env lean --run scripts/CheckAxioms.lean

Exit status: `0` all declarations use only the standard axioms, `1` otherwise.

## Method

1. One search marks every constant reachable from any Englib declaration (through the type
   and value of definitions, theorems and opaque constants, the type of axioms, constructors
   and recursors, and the type and constructors of inductive types: the cases of
   `Lean.CollectAxioms.collect`). Each constant is visited once, and the result does not depend
   on the order: there are no partial results to cache. The axioms among the marked constants
   decide the audit.
2. If one is not allowed, a backward search along the recorded dependencies names the Englib
   declarations that reach it.
3. Cross-check: for a spread-out sample of declarations, every axiom Lean's own
   `collectAxioms` reports must be among those the search found, so that a mistake in the
   search would show.

Calling `collectAxioms` once per declaration (the previous method) walked the same Mathlib
lemmas again for each of 45,000 declarations: about 40 minutes in CI, against seconds here.
A cache shared across those calls is not a safe shortcut: `collect` breaks cycles (a structure
and its constructor) with a provisional empty result, and a shared cache can keep it, so a
declaration could appear to use fewer axioms than it does.
-/

open Lean

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- How many declarations are also checked against Lean's `collectAxioms`. -/
def sampleSize : Nat := 200

/-- The constants a constant refers to (the cases of `Lean.CollectAxioms.collect`). -/
def depsOf (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v)  => v.type.getUsedConstants
  | some (.defnInfo v)   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v)    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.quotInfo _)   => #[]
  | some (.ctorInfo v)   => v.type.getUsedConstants
  | some (.recInfo v)    => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | none                 => #[]

/-- Whether a constant is an axiom. -/
def isAxiom (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.axiomInfo _) => true
  | _ => false

/-- Every constant reachable from `roots`. -/
def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    for d in depsOf env x do
      unless seen.contains d do stack := stack.push d
  return seen

/-- For each constant of `seen`, the constants of `seen` that refer to it. Built only when the
audit fails, to name the culprits. -/
def referrers (env : Environment) (seen : NameSet) : Std.HashMap Name (Array Name) := Id.run do
  let mut back : Std.HashMap Name (Array Name) := {}
  for x in seen.toList do
    for d in depsOf env x do
      back := if back.contains d then back.modify d (·.push x) else back.insert d #[x]
  return back

/-- The constants that reach `target` (backward search along `back`). -/
def reachers (back : Std.HashMap Name (Array Name)) (target : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[target]
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    for p in back.getD x #[] do
      unless seen.contains p do stack := stack.push p
  return seen

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Englib }] {}
  let env := env.setExporting false
  let modNames := env.header.moduleNames
  let ours : Array Name := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if (`Englib).isPrefixOf (modNames[idx.toNat]!) then acc.push n else acc
    | none => acc
  -- 1. Everything reachable from Englib, once.
  let seen := reach env ours
  let found := (seen.toList.filter (isAxiom env)).toArray.qsort Name.lt
  let bad := found.filter fun a => !allowed.contains a
  -- 3. Cross-check a spread-out sample against Lean's own `collectAxioms`.
  let step := max 1 (ours.size / sampleSize)
  let sample := (List.range (ours.size / step)).map (ours[· * step]!)
  let check : CoreM (Array Name) := do
    let mut missed : Array Name := #[]
    for n in sample do
      unless (← collectAxioms n).all found.contains do missed := missed.push n
    return missed
  let (missed, _) ← check.toIO { fileName := "<axiom audit>", fileMap := default } { env }
  for n in missed do
    IO.eprintln s!"axiom audit: Lean's collectAxioms finds an axiom the search missed in {n}"
  if bad.isEmpty && missed.isEmpty then
    IO.println <| s!"axiom audit: OK ({ours.size} declarations in Englib.*, {seen.size} " ++
      s!"constants reached; axioms: {found.toList}; {sample.length} cross-checked with " ++
      "collectAxioms)"
    return 0
  -- 2. Name the Englib declarations that reach each bad axiom (only on failure).
  let back := referrers env seen
  let oursSet : NameSet := ours.foldl (·.insert ·) {}
  let mut count := 0
  for a in bad do
    let users := (reachers back a).toList.filter oursSet.contains
    count := count + users.length
    for n in users do
      IO.eprintln s!"axiom audit: {n} uses {a}"
  IO.eprintln s!"axiom audit: FAILED ({bad.size} axioms not allowed: {bad.toList}; {count} \
    declaration uses; {missed.size} disagreements in the cross-check)"
  return 1
