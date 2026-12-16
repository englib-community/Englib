/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean
import Std.Data.HashSet.Lemmas

/-!
# Axiom audit for Englib

Checks that every declaration in an `Englib.*` module depends only on Lean's three standard
axioms (`propext`, `Quot.sound`, `Classical.choice`). Anything else fails the audit: in
particular `sorryAx` (a `sorry` anywhere) and the axioms that `native_decide` adds
(`Lean.ofReduceBool`, or the auxiliary `…native_decide.ax…` axioms of recent Lean versions).
On failure it names the declarations concerned.

Usage (after `lake build`):

    lake env lean --run scripts/CheckAxioms.lean

Exit status: `0` all declarations use only the standard axioms, `1` otherwise.

## Two independent answers, which must agree

1. **Lean's own answer.** `collectAxioms` (what `#print axioms` uses) for every declaration.
   It reads the axiom lists that Lean records for each declaration when it writes the build
   files, so the import must load Lean's environment extensions (`loadExts := true`).
2. **A search over the terms.** One search marks every constant reachable from the Englib
   declarations, through the type and value of definitions, theorems and opaque constants, the
   type of axioms, constructors and recursors, and the type and constructors of inductive types
   (`depsOf`, the cases of `Lean.CollectAxioms.collect`). The search is not trusted: its result
   must pass `closedB` (every declaration is marked, and every constant a marked constant refers
   to is marked), and `closedB_hashSet`, proved below, says that a set passing it contains every
   reachable constant, whatever the search did. The axioms among the marked constants are then
   all the axioms any Englib declaration can use.

The audit passes only if the axioms of answer 2 are exactly those that answer 1 reports for some
declaration, and all are allowed.

Neither answer re-checks the proofs: both read the terms stored in the build files, which Lean's
kernel checked when it compiled each file. Re-checking those terms is a separate CI job: Lean's
`leanchecker --fresh Englib` replays every declaration of Englib and its imports through the
kernel.

Until December 2026 the audit called `collectAxioms` without the recorded lists, so each call
walked the same Mathlib lemmas again: about 40 minutes in CI. Both answers now take seconds.
-/

open Lean

/-- The three standard axioms of Lean, the only ones Englib may use. -/
def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-! ### The closure check and its soundness -/

/-- `x` is reachable from `roots` by following `deps`. -/
inductive Reach {α : Type} (deps : α → Array α) (roots : Array α) : α → Prop
  | root {x : α} : x ∈ roots → Reach deps roots x
  | step {x d : α} : Reach deps roots x → d ∈ deps x → Reach deps roots d

/-- Every root is marked, and everything that a listed element refers to is marked. -/
def closedB {α : Type} (deps : α → Array α) (mem : α → Bool) (roots : Array α)
    (xs : List α) : Bool :=
  roots.all mem && xs.all fun x => (deps x).all mem

/-- If every marked element is listed and `closedB` passes, every element reachable from the
roots is marked. -/
theorem closedB_sound {α : Type} (deps : α → Array α) (mem : α → Bool) (roots : Array α)
    (xs : List α) (hxs : ∀ x, mem x = true → x ∈ xs) (h : closedB deps mem roots xs = true) :
    ∀ x, Reach deps roots x → mem x = true := by
  simp only [closedB, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true]
    at h
  intro x hx
  induction hx with
  | root hr => exact h.1 _ hr
  | step _ hd ih => exact h.2 _ (hxs _ ih) _ hd

/-- The same for a hash set of names, the form the audit runs: if the check passes on the
set `s` and its list of elements, `s` holds every constant reachable from the roots. -/
theorem closedB_hashSet (deps : Name → Array Name) (roots : Array Name) (s : Std.HashSet Name)
    (h : closedB deps s.contains roots s.toList = true) :
    ∀ x, Reach deps roots x → s.contains x = true :=
  closedB_sound deps s.contains roots s.toList
    (fun x hx => by simpa [Std.HashSet.mem_toList] using hx) h

/-! ### The search -/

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

/-- The constants reachable from `roots` (untrusted: checked with `closedB`). -/
def reach (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    for d in depsOf env x do
      unless seen.contains d do stack := stack.push d
  return seen

/-- For each constant of `seen`, the constants of `seen` that refer to it. Built only to name
the declarations that reach an axiom Lean's answer does not report. -/
def referrers (env : Environment) (seen : List Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut back : Std.HashMap Name (Array Name) := {}
  for x in seen do
    for d in depsOf env x do
      back := if back.contains d then back.modify d (·.push x) else back.insert d #[x]
  return back

/-- The constants that reach `target` (backward search along `back`). -/
def reachers (back : Std.HashMap Name (Array Name)) (target : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[target]
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    for p in back.getD x #[] do
      unless seen.contains p do stack := stack.push p
  return seen

/-- Sorted, for comparisons. -/
def sorted (s : Array Name) : Array Name := s.qsort Name.lt

/-! ### The audit -/

/-- `unsafe` only because `enableInitializersExecution` is: loading Lean's recorded axiom lists
runs the initializers of the imported modules, as any `lean` run that imports them does. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Englib }] {} (loadExts := true)
  let env := env.setExporting false
  let modNames := env.header.moduleNames
  let ours : Array Name := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if (`Englib).isPrefixOf (modNames[idx.toNat]!) then acc.push n else acc
    | none => acc
  let mut ok := true
  -- 1. Lean's answer, declaration by declaration.
  let lean : CoreM (Array (Name × Array Name)) :=
    ours.mapM fun n => return (n, ← collectAxioms n)
  let (perDecl, _) ← lean.toIO { fileName := "<axiom audit>", fileMap := default } { env }
  let leanAxioms : Std.HashSet Name :=
    perDecl.foldl (fun s (_, axs) => axs.foldl (·.insert ·) s) {}
  for (n, axs) in perDecl do
    for a in axs do
      unless allowed.contains a do
        IO.eprintln s!"axiom audit: {n} uses {a}"
        ok := false
  -- 2. The search, its closure check, and the comparison.
  let seen := reach env ours
  let seenList := seen.toList
  unless closedB (depsOf env) seen.contains ours seenList do
    IO.eprintln "axiom audit: the search result is not closed (a bug in the search)"
    ok := false
  let found := sorted (seenList.filter (isAxiom env)).toArray
  let fromLean := sorted leanAxioms.toArray
  if found != fromLean then
    IO.eprintln s!"axiom audit: the two answers differ: search {found.toList}, \
      collectAxioms {fromLean.toList}"
    ok := false
    let back := referrers env seenList
    for a in found do
      unless leanAxioms.contains a do
        let users := reachers back a
        for n in ours do
          if users.contains n then
            IO.eprintln s!"axiom audit: {n} reaches {a} (found by the search only)"
  for a in found do
    unless allowed.contains a do ok := false
  if ok then
    IO.println <| s!"axiom audit: OK ({ours.size} declarations in Englib.*, {seen.size} " ++
      s!"constants reached; axioms {found.toList}; collectAxioms and the search agree)"
    return 0
  IO.eprintln s!"axiom audit: FAILED ({ours.size} declarations in Englib.*)"
  return 1
