/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.SparseCheck
public import Englib.Cert.Basic

/-!
# Reading sparse system certificates (no Mathlib)

This file reads a `sparse-system` certificate (JSON) into the inputs of
`SparseSolve.solveOk`. It imports no Mathlib, so the native checker `englib-check` can
compile it quickly. What a passing check proves is in `Englib.Cert.Core.Linear.SparseSystem`.

A sparse matrix lists each row as `[column, numerator, column, numerator, …]`, with one
denominator `den` for all entries (columns count from 0). `factor` lists the columns of `L` the
same way, as `[row, numerator, …]`. A vector gives its numerators and one denominator.

## Main definitions

* `Cert.SparseSystemLit`, `Cert.SparseInput`, `Cert.readSparseSystem`, `Cert.decUp`,
  `Cert.decDown`.

## Tags

certificate, JSON, sparse matrix
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Read the field `k` of a JSON object, or `d` when it is missing or `null` (as
`Cert.getOpt`, which this file cannot import: it imports no Mathlib). -/
def getOptR {α : Type} [FromJson α] (j : Json) (k : String) (d : α) : Except String α :=
  match j.getObjVal? k with
  | .ok .null => pure d
  | .ok v => (fromJson? v).mapError (s!"{k}: " ++ ·)
  | .error _ => pure d

/-- A sparse matrix (untrusted): each row as `[index, numerator, …]`. -/
structure SparseMatLit where
  /-- The denominator of every entry (default 1). -/
  den : Nat := 1
  /-- The rows, as flat lists of pairs `index, numerator`. -/
  rows : Array (Array Int) := #[]
  deriving ToJson

instance : FromJson SparseMatLit where
  fromJson? j := do pure { den := ← getOptR j "den" 1, rows := ← getOptR j "rows" #[] }

/-- A sparse factor (untrusted): its columns as `[row, numerator, …]`. -/
structure SparseFactorLit where
  /-- The denominator of every entry (default 1). -/
  den : Nat := 1
  /-- The columns, as flat lists of pairs `row, numerator`. -/
  cols : Array (Array Int) := #[]
  deriving ToJson

instance : FromJson SparseFactorLit where
  fromJson? j := do pure { den := ← getOptR j "den" 1, cols := ← getOptR j "cols" #[] }

/-- A vector (untrusted): numerators with one denominator. -/
structure DenVecLit where
  /-- The denominator (default 1). -/
  den : Nat := 1
  /-- The numerators. -/
  num : Array Int
  deriving ToJson

instance : FromJson DenVecLit where
  fromJson? j := do pure { den := ← getOptR j "den" 1, num := ← j.getObjValAs? _ "num" }

/-- A fraction (untrusted), in any of the three forms of `RatLit`. -/
structure FracLit where
  /-- The numerator. -/
  num : Int
  /-- The denominator. -/
  den : Nat
  deriving ToJson

instance : FromJson FracLit where
  fromJson? j := do let r ← RatLit.fromJson? j; pure ⟨r.num, r.den⟩

/-- Raw (untrusted) certificate. -/
structure SparseSystemLit where
  /-- Must be `"sparse-system"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The matrix `K`, row by row (symmetry is not needed by the proof). -/
  K : SparseMatLit
  /-- The right-hand side `f`. -/
  f : DenVecLit
  /-- The answer `v` of the solver. -/
  v : DenVecLit
  /-- The stiffness `μ > 0` claimed for `K`. -/
  mu : FracLit
  /-- The columns of the rounded factor `L` of `K − μ I`. -/
  factor : SparseFactorLit
  /-- The largest `|uᵢ|` allowed (optional). -/
  limit : Option DenVecLit := none
  deriving FromJson, ToJson

/-- The inputs of the check, read from a certificate. -/
structure SparseInput where
  /-- The rows of `K`, as whole numbers over `dK`. -/
  K : Array SparseSolve.Row
  /-- The denominator of `K`. -/
  dK : Nat
  /-- The scale of `K` in the leftover. -/
  cK : Int
  /-- The scale of `I` in the leftover (`μ = m / (cK dK)`). -/
  m : Int
  /-- The scale of `L Lᵀ` in the leftover. -/
  cL : Int
  /-- The columns of the factor, as whole numbers. -/
  L : List SparseSolve.Row
  /-- The right-hand side. -/
  f : Nat → Rat
  /-- The answer of the solver. -/
  v : Nat → Rat
  /-- The limits. -/
  lim : Nat → Rat
  /-- An upper bound of `|r| / μ` (for the report; the theorem states it squared). -/
  bound : Rat
  /-- The number of entries of `K`. -/
  nnzK : Nat
  /-- The number of entries of the factor. -/
  nnzL : Nat

/-- A rational at least `√q` (for `q ≥ 0`): `(⌊√(a b)⌋ + 1) / b` for `q = a / b`. -/
def sqrtAbove (q : Rat) : Rat := ((Nat.sqrt (q.num.toNat * q.den) + 1 : Nat) : Rat) / q.den

/-- `n / 10^d` as text with `d` decimals. -/
def decText (n : Int) (d : Nat) : String :=
  let s : Nat := 10 ^ d
  let sign := if n < 0 then "-" else ""
  let a := n.natAbs
  let frac := toString (a % s)
  let pad := String.ofList (List.replicate (d - frac.length) '0')
  s!"{sign}{a / s}.{pad}{frac}"

/-- `q` rounded up to `d` decimals, as text (for upper bounds). -/
def decUp (q : Rat) (d : Nat) : String := decText (-((-(q.num * (10 ^ d : Nat))) / q.den)) d

/-- `q` rounded down to `d` decimals, as text (for lower bounds). -/
def decDown (q : Rat) (d : Nat) : String := decText ((q.num * (10 ^ d : Nat)) / q.den) d

/-- Read flat pairs `index, numerator`. -/
def readPairs (what : String) (a : Array Int) : Except String SparseSolve.Row := do
  unless a.size % 2 = 0 do throw s!"{what}: an odd number of values (pairs index, numerator)"
  let mut out : SparseSolve.Row := []
  for k in [0:a.size / 2] do
    let j := a[2 * k]!
    unless 0 ≤ j do throw s!"{what}: index {j} is negative"
    out := (j.toNat, a[2 * k + 1]!) :: out
  pure out.reverse

/-- Read a certificate into the inputs of the check (without checking it). The scales are
chosen so that the leftover is `D (K − μ I − L Lᵀ)` with `D = lcm (dK, dL², den μ)`. -/
def readSparseSystem (c : SparseSystemLit) : Except String SparseInput := do
  unless c.kind = "sparse-system" do
    throw s!"kind: expected \"sparse-system\", got \"{c.kind}\""
  let n := c.K.rows.size
  if n = 0 then throw "K: no row given"
  for (d, what) in [(c.K.den, "K"), (c.factor.den, "factor"), (c.f.den, "f"), (c.v.den, "v"),
      (c.mu.den, "mu")] do
    if d = 0 then throw s!"{what}: the denominator is 0"
  unless c.f.num.size = n do throw s!"f: {c.f.num.size} entries for {n} rows of K"
  unless c.v.num.size = n do throw s!"v: {c.v.num.size} entries for {n} rows of K"
  unless 0 < c.mu.num do throw "mu: must be above 0"
  let mut K : Array SparseSolve.Row := Array.mkEmpty n
  let mut nnzK := 0
  for i in [0:n] do
    let row ← readPairs s!"K, row {i}" c.K.rows[i]!
    for p in row do
      unless p.1 < n do throw s!"K, row {i}: column {p.1} is beyond the last ({n - 1})"
    nnzK := nnzK + row.length
    K := K.push row
  let mut L : Array SparseSolve.Row := #[]
  let mut nnzL := 0
  for k in [0:c.factor.cols.size] do
    let col ← readPairs s!"factor, column {k}" c.factor.cols[k]!
    nnzL := nnzL + col.length
    L := L.push col
  let dK := c.K.den
  let dL2 := c.factor.den * c.factor.den
  let D := Nat.lcm (Nat.lcm dK dL2) c.mu.den
  let cK : Int := (D / dK : Nat)
  let cL : Int := (D / dL2 : Nat)
  let m : Int := c.mu.num * (D / c.mu.den : Nat)
  let fa := c.f.num.map fun a => mkRat a c.f.den
  let va := c.v.num.map fun a => mkRat a c.v.den
  let f : Nat → Rat := fun i => fa.getD i 0
  let v : Nat → Rat := fun i => va.getD i 0
  let μ := SparseSolve.stiffness dK cK m
  let bound := sqrtAbove (SparseSolve.resid2 K dK f v) / μ
  let lim : Nat → Rat ← match c.limit with
    | some l => do
      unless l.num.size = n do throw s!"limit: {l.num.size} entries for {n} rows of K"
      if l.den = 0 then throw "limit: the denominator is 0"
      let la := l.num.map fun a => mkRat a l.den
      pure fun i => la.getD i 0
    | none => pure fun i => SparseSolve.absQ (v i) + bound
  pure { K, dK, cK, m, cL, L := L.toList, f, v, lim, bound, nnzK, nnzL }

/-- Why the check failed, in words (called only when it failed). -/
def sparseFailure (I : SparseInput) : String := Id.run do
  let μ := SparseSolve.stiffness I.dK I.cK I.m
  let E := SparseSolve.eTerms I.K I.cK I.m I.cL I.L
  unless SparseSolve.psdOk E do
    let at_ := match SparseSolve.psdFirstBad E with
      | some i => s!" The check fails first at unknown {i} (counting from 0)."
      | none => ""
    return s!"K is not shown to be at least mu = {decDown μ 9} stiff: the factor sent does \
      not prove it.{at_} Send a smaller mu, or a more accurate factor (more digits). If \
      neither helps, K may not be stiff at all (some way of moving the model may need no \
      force, for example a part that is not held)"
  for i in [0:I.K.size] do
    unless decide (SparseSolve.absQ (I.v i) + I.bound ≤ I.lim i) do
      return s!"unknown {i} may be above its limit: |v| plus the error bound is \
        {decUp (SparseSolve.absQ (I.v i) + I.bound) 9}, but the limit is {decDown (I.lim i) 9}"
  return "the check failed"

end Englib.Cert
