/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Float.Error.Defs
public import Englib.Core.Float.Loop.Defs
public import Englib.Core.Float.Cholesky.Defs
public import Englib.Core.Float.Expr.Defs

/-!
# Floating-point error bound certificates (JSON)

A `float-error-bound` certificate: a format, an algorithm, its inputs (exact fractions) and a
bound `E`. The claim: **every run of the algorithm on these inputs in that format gives a result
within `E` of the exact one**, whatever the order of its sums, with each product rounded or
fused, provided each operation rounds as the certificate declares (by default to nearest, in
the format, keeping subnormal numbers). The checker evaluates the proved a priori
bound of the algorithm on the inputs; it does not run the algorithm and needs no computed
result.

```json
{ "kind": "float-error-bound", "format": "binary64", "algorithm": "horner",
  "coefficients": [1, 1, 0.5, 0.16666666666666666], "x": 0.25, "bound": 1e-15 }
```

The algorithms: `"sum"` (field `terms`: `Σ tᵢ`), `"dot"` (fields `a`, `b`: `Σ aᵢ bᵢ`),
`"horner"` (fields `coefficients`, from `a₀`, and `x`: `a₀ + x (a₁ + x (a₂ + …))`), and
`"lower"` and `"upper"` (fields `matrix`, square and triangular, rows top to bottom, and `rhs`:
the solution of the triangular system by forward or back substitution; the bound is on every
unknown), and `"lu"` (fields `matrix`, square, and `rhs`: the solution of `A x = b` by LU
factorization without pivoting, then forward and back substitution), and `"ldlt"` (the same, `A`
symmetric, by `A = L D Lᵀ`), and `"cholesky"` (the same, `A` symmetric positive definite, by
`A = L Lᵀ` with square roots). `"recurrence"` (fields `matrix` `A`, `inputMatrix` `B`, `initial`
`x₀`, `inputBound` `U`, and `steps` or `stateBound`): every state of `x_{t+1} = A x_t + B u_t`,
for any inputs with `|uⱼ| ≤ U`, up to `steps` steps or at every step; with `contractionSteps` `N`
as well, the loop needs to contract only over `N` steps (`|A^N|`), not in one.

Optional fields: `rounding` (the direction of every operation), `intermediate` (a format in which
every operation rounds first, a result being stored in `format` or not: x87 registers, a wider
accumulator, double rounding) and `subnormals` (`"flush"`: subnormal results may be flushed to
zero).

## Main definitions

* `Cert.FloatErrorBoundLit`, `Cert.FloatAlgo`, `Cert.VerifiedFloatErrorBound`,
  `Cert.verifyFloatErrorBoundJson`.

## Main statements

In `Englib.Cert.Core.Float.Error.Meaning`:

* `Cert.VerifiedFloatErrorBound.sum`, `.dot`, `.horner`, `.lower`, `.upper`, `.lu`, `.ldlt`,
  `.cholesky`, `.recurrence`, `.loop`: **every run of the algorithm in the format is within the
  bound of the exact result.**

## Implementation notes

The bounds are those of `Englib.Core.Float.Error`, on the model of rounding proved for IEEE 754
rounding to nearest (`Float.rounds_roundRaw`), rounded up to keep the numbers short. The inputs
are taken as given: if the program's inputs are themselves rounded (a decimal constant read as
a double), the certificate must give the rounded values.

## Tags

certificate, JSON, floating point, rounding error, IEEE 754, summation, dot product, Horner
-/

@[expose] public section

open Englib.Run
open Englib.Float (Fmt Dir)

namespace Englib.Cert

/-- A raw step of a formula: an operation and the places of its operands. -/
structure FormulaStepLit where
  /-- `"add"`, `"sub"`, `"mul"`, `"div"`, `"fma"`, `"sqrt"` or `"neg"`. -/
  op : String
  /-- The places of the operands: the inputs first (from `0`), then the earlier steps. -/
  args : Array Nat
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure FloatErrorBoundLit where
  /-- Must be `"float-error-bound"`. -/
  kind : String
  /-- The format: `"binary16"`, `"binary32"`, `"binary64"`, `"binary128"`,
  `"binary64Extended"`, `"bfloat16"` or `"e5m2"` (`Float.Binary.ofName`). -/
  format : String
  /-- The rounding direction: `"tiesToEven"` (the default), `"towardPositive"`,
  `"towardNegative"` or `"towardZero"`. -/
  rounding : Option String := none
  /-- A format in which every operation rounds first, its result then stored in `format` or
  kept (a wider register or accumulator, double rounding). -/
  intermediate : Option String := none
  /-- `"flush"` if subnormal results may be flushed to zero; `"keep"` (the default) if not. -/
  subnormals : Option String := none
  /-- The algorithm: `"sum"`, `"dot"`, `"horner"`, `"lower"`, `"upper"`, `"lu"`, `"ldlt"` or
  `"recurrence"`. -/
  algorithm : String
  /-- The terms of a sum (`"sum"`). -/
  terms : Option (Array RatLit) := none
  /-- The first vector of a dot product (`"dot"`). -/
  a : Option (Array RatLit) := none
  /-- The second vector of a dot product (`"dot"`), of the same length. -/
  b : Option (Array RatLit) := none
  /-- The coefficients of a polynomial, from the constant term (`"horner"`). -/
  coefficients : Option (Array RatLit) := none
  /-- The point where the polynomial is evaluated (`"horner"`). -/
  x : Option RatLit := none
  /-- The triangular matrix, rows top to bottom (`"lower"`, `"upper"`). -/
  matrix : Option (Array (Array RatLit)) := none
  /-- The right-hand side (`"lower"`, `"upper"`, `"lu"`, `"ldlt"`). -/
  rhs : Option (Array RatLit) := none
  /-- The matrix `B` of the inputs, `x' = A x + B u` (`"recurrence"`; `matrix` is `A`). -/
  inputMatrix : Option (Array (Array RatLit)) := none
  /-- The initial state `x₀` (`"recurrence"`). -/
  initial : Option (Array RatLit) := none
  /-- The bound `U` on every input, `|uⱼ| ≤ U` (`"recurrence"`). -/
  inputBound : Option RatLit := none
  /-- The number of steps the bound covers (`"recurrence"`); without it, every step. -/
  steps : Option Nat := none
  /-- A bound on every component of the computed state (`"recurrence"` without `steps`). -/
  stateBound : Option RatLit := none
  /-- A number of steps `N` over which the loop contracts (`"recurrence"` with `stateBound`):
  the bound is then from the powers `Aᵖ`, `p ≤ N`, and needs only `|A^N|` to contract. -/
  contractionSteps : Option Nat := none
  /-- The inputs of a formula (`"formula"`). -/
  inputs : Option (Array RatLit) := none
  /-- The steps of a formula (`"formula"`); its result is the last step's. -/
  program : Option (Array FormulaStepLit) := none
  /-- The claimed bound `E` on the error (≥ the checker's bound). -/
  bound : RatLit
  deriving FromJson, ToJson, Repr

/-- An algorithm and its inputs. -/
inductive FloatAlgo where
  /-- The sum of the terms. -/
  | sum (ts : List Rat)
  /-- The dot product of two vectors. -/
  | dot (a b : List Rat)
  /-- The polynomial of coefficients `as` (from `a₀`) at `x`, by Horner's rule. -/
  | horner (as : List Rat) (x : Rat)
  /-- `L x = b` by forward substitution, `L` lower triangular (rows top to bottom). -/
  | lower (L : List (List Rat)) (b : List Rat)
  /-- `U x = b` by back substitution, `U` upper triangular (rows top to bottom). -/
  | upper (U : List (List Rat)) (b : List Rat)
  /-- `A x = b` by LU factorization (Doolittle, no pivoting) and the two substitutions. -/
  | lu (A : List (List Rat)) (b : List Rat)
  /-- `A x = b`, `A` symmetric, by `L D Lᵀ` factorization (no pivoting) and substitution. -/
  | ldlt (A : List (List Rat)) (b : List Rat)
  /-- `A x = b`, `A` symmetric positive definite, by Cholesky's method `L Lᵀ` and substitution. -/
  | cholesky (A : List (List Rat)) (b : List Rat)
  /-- `x_{t+1} = A x_t + B u_t` from `x₀` with `|u| ≤ U`, over `steps` steps or for ever (then
  with a state bound `X` and the claimed error bound `E`). -/
  | recurrence (A B : List (List Rat)) (x0 : List Rat) (U : Rat) (steps : Option Nat)
      (X E : Rat)
  /-- `x_{t+1} = A x_t + B u_t` from `x₀` with `|u| ≤ U`, at every step, with a state bound `X`
  and a number of steps `N` over which the loop contracts. -/
  | loop (A B : List (List Rat)) (x0 : List Rat) (U X : Rat) (N : Nat)
  /-- A formula: steps on the inputs `xs`, its result the last step's. -/
  | formula (xs : List Rat) (prog : List Float.ENode)

/-- The checker's bound on the rounding error of the algorithm in `F`, if its conditions hold;
`ex` tells which results the rounding keeps exactly (used by formulas). -/
def FloatAlgo.errUp (F : Fmt) (ex : Rat → Bool) : FloatAlgo → Option Rat
  | .sum ts => Float.sumErrUp F ts
  | .dot a b => Float.dotErrUp F a b
  | .horner as x => Float.hornerErrUp F x as
  | .lower L b => Float.triErrUp F (Float.lowerRows L b)
  | .upper U b => Float.triErrUp F (Float.upperRows U b)
  | .lu A b => (Float.luErrUp F A b).bind fun r =>
      if Float.luSolves A b r.1 then some r.2 else none
  | .ldlt A b => (Float.ldltErrUp F A b).bind fun r =>
      if Float.luSolves A b r.1 then some r.2 else none
  | .cholesky A b => (Float.cholErrUp F A b).map (·.2)
  | .recurrence A B x0 U steps X E => Float.recErrUp F A B x0 U steps X E
  | .loop A B x0 U X N => Float.loopErrUp F A B x0 U X N
  | .formula xs prog => Float.exprErrUp F ex xs prog

/-- The name of the algorithm. -/
def FloatAlgo.name : FloatAlgo → String
  | .sum _ => "sum"
  | .dot _ _ => "dot product"
  | .horner _ _ => "evaluation by Horner's rule"
  | .lower _ _ => "forward substitution"
  | .upper _ _ => "back substitution"
  | .lu _ _ => "solution by LU factorization"
  | .ldlt _ _ => "solution by L D Lᵀ factorization"
  | .cholesky _ _ => "solution by Cholesky's method"
  | .recurrence _ _ _ _ (some k) _ _ => s!"recurrence over {k} steps"
  | .recurrence _ _ _ _ none _ _ => "recurrence at every step"
  | .loop _ _ _ _ _ N => s!"recurrence at every step, contracting over {N} steps"
  | .formula _ prog => s!"formula of {prog.length} steps"

/-- The extra reason a factorization may get no bound. -/
def FloatAlgo.pivotNote : FloatAlgo → String
  | .lu _ _ | .ldlt _ _ => "; or a pivot may be zero or too near zero"
  | .cholesky _ _ =>
    "; or a computed pivot may not be positive (A may not be positive definite) or too near zero"
  | .recurrence _ _ _ _ none _ _ =>
    "; or one step may not keep the state within stateBound and the error within the bound"
  | .loop _ _ _ _ _ _ =>
    "; or |A^N| may not contract, or the state and its error may not stay within stateBound"
  | .formula _ _ => "; or a divisor may be zero or too near zero, or a square root may be of a \
      number that may be negative"
  | _ => ""

/-- How a direction rounds, in words. -/
def _root_.Englib.Float.Dir.text : Dir → String
  | .tiesToEven => "to nearest (ties to even)"
  | .towardPositive => "toward +∞"
  | .towardNegative => "toward −∞"
  | .towardZero => "toward zero"

/-- A verified `float-error-bound` certificate. -/
structure VerifiedFloatErrorBound where
  /-- The name of the format. -/
  format : String
  /-- The rounding direction. -/
  dir : Dir
  /-- The intermediate format, if any. -/
  intermediate : Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The results that every rounding keeps exactly: the numbers of the format (and of the
  intermediate format), normal or zero if `flush` (`Binary.isExact`). -/
  ex : Rat → Bool
  /-- The error model of one operation: of `format` in the direction `dir`, flushing or not,
  and if there is an intermediate format, of rounding in it then possibly in `format`
  (`Fmt.twice`; `Float.rounds_twice`, `Float.rounds_flush`, `Float.rounds_roundDirRaw`). -/
  F : Fmt
  /-- The algorithm and its inputs. -/
  algo : FloatAlgo
  /-- The claimed bound. -/
  bound : Rat
  /-- The checker's bound. -/
  err : Rat
  /-- **Proof**: the checker's bound, its conditions met. -/
  herr : algo.errUp F ex = some err
  /-- **Proof**: it is at most the claimed bound. -/
  hle : err ≤ bound

/-- A field the algorithm needs, with nonzero denominators. -/
def needVec (name : String) (v : Option (Array RatLit)) : Except String (List Rat) := do
  let some a := v | throw s!"{name}: required by the algorithm"
  checkVector name a a.size
  pure (a.toList.map RatLit.toRat)

/-- The square triangular matrix (lower if `low`) and right-hand side of a raw certificate:
the entries on the other side of the diagonal must be zero, and the diagonal nonzero. -/
def FloatErrorBoundLit.triangle (c : FloatErrorBoundLit) (low : Bool) :
    Except String (List (List Rat) × List Rat) := do
  let some m := c.matrix | throw "matrix: required by the algorithm"
  let b ← needVec "rhs" c.rhs
  let n := m.size
  needSome "matrix" "row" n
  checkMatrix "matrix" m n n
  unless b.length = n do throw s!"rhs: {b.length} entries, the matrix has {n} rows"
  let side := if low then "above" else "below"
  for i in [0:n] do
    unless entry m i i != 0 do throw s!"matrix[{i}][{i}]: the diagonal must not be zero"
    for j in [0:n] do
      if (if low then i < j else j < i) && entry m i j != 0 then
        throw s!"matrix[{i}][{j}]: must be zero {side} the diagonal of a triangular matrix"
  pure ((List.range n).map fun i => (List.range n).map fun j => entry m i j, b)

/-- The square matrix (symmetric if `sym`) and right-hand side of a raw certificate. -/
def FloatErrorBoundLit.square (c : FloatErrorBoundLit) (sym : Bool) :
    Except String (List (List Rat) × List Rat) := do
  let some m := c.matrix | throw "matrix: required by the algorithm"
  let b ← needVec "rhs" c.rhs
  let n := m.size
  needSome "matrix" "row" n
  checkMatrix "matrix" m n n
  unless b.length = n do throw s!"rhs: {b.length} entries, the matrix has {n} rows"
  if sym then
    for i in [0:n] do
      for j in [0:i] do
        unless entry m i j == entry m j i do
          throw s!"matrix[{i}][{j}]: differs from matrix[{j}][{i}]; L D Lᵀ needs a symmetric \
            matrix"
  pure ((List.range n).map fun i => (List.range n).map fun j => entry m i j, b)

/-- The algorithm of a raw certificate, with its inputs. -/
def FloatErrorBoundLit.algo (c : FloatErrorBoundLit) : Except String FloatAlgo := do
  match c.algorithm with
  | "sum" => pure (.sum (← needVec "terms" c.terms))
  | "dot" =>
    let a ← needVec "a" c.a
    let b ← needVec "b" c.b
    unless a.length = b.length do
      throw s!"b: {b.length} entries, a has {a.length}; a dot product needs the same length"
    pure (.dot a b)
  | "horner" =>
    let some x := c.x | throw "x: required by the algorithm"
    checkVector "x" #[x] 1
    pure (.horner (← needVec "coefficients" c.coefficients) x.toRat)
  | "lower" => do
    let (L, b) ← c.triangle true
    pure (.lower L b)
  | "upper" => do
    let (U, b) ← c.triangle false
    pure (.upper U b)
  | "lu" => do
    let (A, b) ← c.square false
    pure (.lu A b)
  | "ldlt" => do
    let (A, b) ← c.square true
    pure (.ldlt A b)
  | "cholesky" => do
    let (A, b) ← c.square true
    pure (.cholesky A b)
  | "formula" => do
    let xs ← needVec "inputs" c.inputs
    let some prog := c.program | throw "program: required by the algorithm"
    unless prog.size > 0 do throw "program: needs at least one step"
    let mut nodes : Array Float.ENode := #[]
    for h : k in [0:prog.size] do
      let s := prog[k]
      let some op := Float.EOp.ofName s.op
        | throw s!"program[{k}].op: expected \"add\", \"sub\", \"mul\", \"div\", \"fma\", \
            \"sqrt\" or \"neg\", got \"{s.op}\""
      unless s.args.size = op.arity do
        throw s!"program[{k}].args: \"{s.op}\" takes {op.arity}, got {s.args.size}"
      for i in s.args do
        unless i < xs.length + k do
          throw s!"program[{k}].args: place {i} is not an input or an earlier step (there are \
            {xs.length} inputs, and steps take the places that follow, in order)"
      nodes := nodes.push ⟨op, s.args.toList⟩
    pure (.formula xs nodes.toList)
  | "recurrence" => do
    let some m := c.matrix | throw "matrix: required by the algorithm"
    let some mb := c.inputMatrix | throw "inputMatrix: required by the algorithm"
    let x0 ← needVec "initial" c.initial
    let n := x0.length
    needSome "initial" "state" n
    checkMatrix "matrix" m n n
    let k := (mb[0]?.map (·.size)).getD 0
    checkMatrix "inputMatrix" mb n k
    let some U := c.inputBound | throw "inputBound: required by the algorithm"
    checkVector "inputBound" #[U] 1
    unless 0 ≤ U.toRat do throw "inputBound: must not be negative"
    let X ← match c.steps, c.stateBound with
      | some _, _ => do
        if c.contractionSteps.isSome then throw "contractionSteps: not with steps"
        pure 0
      | none, some X => do checkVector "stateBound" #[X] 1; pure X.toRat
      | none, none => throw "stateBound: required without steps (the bound at every step)"
    let rows := fun (M : Array (Array RatLit)) (w : Nat) =>
      (List.range n).map fun i => (List.range w).map fun j => entry M i j
    match c.contractionSteps with
    | some N => do
      unless 0 < N do throw "contractionSteps: must be at least 1"
      pure (.loop (rows m n) (rows mb k) x0 U.toRat X N)
    | none => pure (.recurrence (rows m n) (rows mb k) x0 U.toRat c.steps X c.bound.toRat)
  | s => throw s!"algorithm: expected \"sum\", \"dot\", \"horner\", \"lower\", \"upper\", \
      \"lu\", \"ldlt\", \"cholesky\", \"recurrence\" or \"formula\", got \"{s}\""

/-- Validate a raw `float-error-bound` certificate. -/
def verifyFloatErrorBound (c : FloatErrorBoundLit) : Except String VerifiedFloatErrorBound := do
  unless c.kind = "float-error-bound" do
    throw s!"kind: expected \"float-error-bound\", got \"{c.kind}\""
  let formats := "\"binary16\", \"binary32\", \"binary64\", \"binary128\", \"binary64Extended\", \
    \"bfloat16\" or \"e5m2\""
  let some B := Float.Binary.ofName c.format
    | throw s!"format: expected {formats}, got \"{c.format}\""
  let W ← match c.intermediate with
    | none => pure none
    | some w => match Float.Binary.ofName w with
      | some W => pure (some W)
      | none => throw s!"intermediate: expected {formats}, got \"{w}\""
  let flush ← match c.subnormals with
    | none | some "keep" => pure false
    | some "flush" => pure true
    | some x => throw s!"subnormals: expected \"keep\" or \"flush\", got \"{x}\""
  let dir ← match c.rounding with
    | none => pure Dir.tiesToEven
    | some r => match Dir.ofName r with
      | some d => pure d
      | none => throw s!"rounding: expected \"tiesToEven\", \"towardPositive\", \
          \"towardNegative\" or \"towardZero\", got \"{r}\""
  let model := fun (B : Float.Binary) =>
    let G := B.fmt.withDir dir
    if flush then G.flush B.minNormal else G
  let F := match W with
    | none => model B
    | some W => (model W).twice (model B)
  let ex : Rat → Bool := match W with
    | none => B.isExact flush
    | some W => fun x => W.isExact flush x && B.isExact flush x
  let fmtText := c.format ++ (match c.intermediate with
      | some w => s!" through {w}" | none => "") ++
    (if dir = .tiesToEven then "" else s!" rounding {dir.text}") ++
    (if flush then " flushing subnormal numbers to zero" else "")
  let algo ← c.algo
  checkVector "bound" #[c.bound] 1
  let bound := c.bound.toRat
  match h : algo.errUp F ex with
  | none =>
    throw s!"{algo.name}: no bound in {fmtText}: an intermediate result may overflow, there is \
      no term, or there are too many terms for the precision (k u ≥ 1){algo.pivotNote}"
  | some err =>
    if hle : err ≤ bound then
      pure ⟨c.format, dir, c.intermediate, flush, ex, F, algo, bound, err, h, hle⟩
    else
      throw s!"bound: the proved bound on the rounding error of the {algo.name} in \
        {fmtText} is {showShort err}, above the claimed {showShort bound}"

/-- `verifyFloatErrorBound` of a certificate's JSON value. -/
def verifyFloatErrorBoundOfJson (j : Json) : Except String VerifiedFloatErrorBound := do
  let c ← fromJson? (α := FloatErrorBoundLit) j
  verifyFloatErrorBound c

/-- Parse a JSON string and `verifyFloatErrorBound` it. -/
def verifyFloatErrorBoundJson (s : String) : Except String VerifiedFloatErrorBound := do
  let j ← Json.parse s
  verifyFloatErrorBoundOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFloatError

open Englib.Run Englib.Cert

/-- Checks `float-error-bound` certificates. -/
def checkFloatErrorBound : KindCheck := .json fun j => do
  let V ← verifyFloatErrorBoundOfJson j
  pure ("bounded",
    s!"  (every run of the {V.algo.name} in {V.format}, sums in any order, is within \
      {showShort V.bound} of the exact result; proved bound {showShort V.err}; ",
    [s!"the program rounds every operation {V.dir.text} in {V.format}" ++
        (match V.intermediate with
          | some w => s!", first in {w} (then stored in {V.format} or kept)"
          | none => " (no wider or narrower intermediate format)") ++
        (if V.flush then ", subnormal results kept or flushed to zero"
          else ", no flushing of subnormal numbers to zero") ++ ", no approximate operations",
      "the program runs this algorithm on these inputs (the certificate gives the inputs as \
        the program holds them, after any rounding of its own)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "float-error-bound", check := checkFloatErrorBound }]

end Englib.Cert.Kinds.CoreFloatError
