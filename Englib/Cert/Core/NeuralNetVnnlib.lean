/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetProof
public import Englib.Core.NeuralNet.ReluGraph.Defs
public import Englib.Core.NeuralNet.Vnnlib.Defs
public import Std.Data.HashSet.Basic

/-!
# Certificates: VNN-LIB properties of a ReLU network (JSON)

A `vnnlib-proof` certificate holds the text of a VNN-LIB file, a dense ReLU network, and a proof
that the query is `unsat`: no input, with the output that the network gives it, meets all the
assertions.

```json
{ "kind": "vnnlib-proof",
  "property": "(declare-const X_0 Real) ... (assert (<= Y_0 0.5))",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "proofs": [ [ {"split": [0, 1]}, {"leaf": [...]}, {"leaf": [...]} ], ... ] }
```

The checker reads the text itself (`parseVnnlib`): the form of the competition benchmarks,
`declare-const` (or `declare-fun` without arguments) of `X_i` and `Y_j` of type `Real`, and `assert`
with `and`, `or` and comparisons of linear terms. It puts the assertions in disjunctive normal form
and takes the `proofs` in the order of the disjuncts, each a list of nodes as in `relu-proof` with
`anyOf`: the claims of a disjunct, of which each input of its input set must meet at least one, are
its atoms on the outputs, negated, in order (the fact `[5, 0, k]` is that atom `k` holds). An empty
list is enough for a disjunct whose box is empty.

## Main definitions

* `Cert.parseVnnlib`: the reader of the text.
* `Cert.VnnlibProofLit`, `Cert.VerifiedVnnlib`, `Cert.verifyVnnlibJson`.

## Main statements

* `Cert.VerifiedVnnlib.unsat` (in `Englib.Cert.Core.NeuralNetVnnlib.Meaning`): **no input of the
  network meets all the assertions with its output**, in exact arithmetic.

## Tags

certificate, JSON, VNN-LIB, SMT-LIB, neural network, ReLU, proof production
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet Englib.NeuralNet.Farkas Englib.NeuralNet.Vnnlib

/-! ### The text -/

/-- An s-expression, with the line it starts on. -/
inductive Sexp where
  /-- A symbol or a number. -/
  | sym (line : Nat) (s : String)
  /-- A parenthesised list. -/
  | list (line : Nat) (items : List Sexp)
  deriving Inhabited

/-- The line an s-expression starts on. -/
def Sexp.line : Sexp → Nat
  | .sym l _ => l
  | .list l _ => l

/-- The s-expressions of a text; `;` starts a comment. A list in square brackets (a shape or the
indices of version 2.0) is one symbol, without its spaces. -/
def sexps (text : String) : Except String (List Sexp) := do
  let mut line := 1
  let mut stack : List (Nat × Array Sexp) := []
  let mut top : Array Sexp := #[]
  let mut word : String := ""
  let mut start := 1
  let mut comment := false
  let mut quoted := false
  let mut bracket := false
  for c in text.toList do
    if bracket then
      if c == '\n' then line := line + 1
      if c == ']' then
        bracket := false
        top := top.push (.sym start (word.push c))
        word := ""
      else if c.isDigit || c == ',' then word := word.push c
      else unless c.isWhitespace do
        throw s!"property, line {line}: '{c}' within square brackets"
    else if quoted then
      if c == '\n' then line := line + 1
      word := word.push c
      if c == '"' then
        quoted := false
        top := top.push (.sym start word)
        word := ""
    else if comment then
      if c == '\n' then
        comment := false
        line := line + 1
    else if c.isWhitespace || c == '(' || c == ')' || c == ';' || c == '"' ||
        c == '[' then
      unless word.isEmpty do
        top := top.push (.sym start word)
        word := ""
      if c == '\n' then line := line + 1
      else if c == ';' then comment := true
      else if c == '"' then
        quoted := true
        start := line
        word := "\""
      else if c == '[' then
        bracket := true
        start := line
        word := "["
      else if c == '(' then
        stack := (line, top) :: stack
        top := #[]
      else if c == ')' then
        match stack with
        | [] => throw s!"property, line {line}: ')' without '('"
        | (l, outer) :: rest =>
          top := outer.push (.list l top.toList)
          stack := rest
    else
      if word.isEmpty then start := line
      word := word.push c
  if quoted then throw s!"property, line {start}: a string is never closed"
  if bracket then throw s!"property, line {start}: '[' is never closed"
  unless word.isEmpty do top := top.push (.sym start word)
  if let (l, _) :: _ := stack then throw s!"property, line {l}: '(' is never closed"
  return top.toList

/-- The number of a run of decimal digits. -/
def digitsNat (cs : List Char) : Nat := cs.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0

/-- A decimal number, with an optional sign and exponent, as the exact fraction it writes; `none`
if the word is not one. An exponent or a number of decimals above `maxDecimalPlaces` is refused. -/
def readDecimal (w : String) : Option (Except String Rat) :=
  let cs := w.toList
  let (minus, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ip := cs.takeWhile Char.isDigit
  let r := cs.dropWhile Char.isDigit
  let (fp, r) := match r with
    | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    | r => ([], r)
  if ip.isEmpty && fp.isEmpty then none
  else
    let ex : Option (Bool × List Char) := match r with
      | [] => some (false, [])
      | e :: r =>
        if e != 'e' && e != 'E' then none
        else
          let (m, r) := match r with
            | '-' :: r => (true, r)
            | '+' :: r => (false, r)
            | r => (false, r)
          if r.isEmpty || !r.all Char.isDigit then none else some (m, r)
    ex.map fun (em, ed) =>
      let e := digitsNat ed
      if e > maxDecimalPlaces || fp.length > maxDecimalPlaces then
        .error s!"the number has an exponent or decimals above {maxDecimalPlaces}"
      else
        let n : Int := digitsNat (ip ++ fp)
        let n := if minus then -n else n
        let (up, dn) := if em then (0, fp.length + e) else (e, fp.length)
        .ok (mkRat (n * 10 ^ up) (10 ^ dn))

/-- The variable named by a word: `X_i` (`false`) or `Y_j` (`true`), with its number. -/
def readVariable (w : String) : Option (Bool × Nat) :=
  match w.toList with
  | c :: '_' :: ds =>
    if ds.isEmpty || !ds.all Char.isDigit then none
    else if c == 'X' then some (false, digitsNat ds)
    else if c == 'Y' then some (true, digitsNat ds)
    else none
  | _ => none

/-- The names declared. -/
abbrev Declared := Std.HashSet (Bool × Nat)

/-- The variable that a word names, if it is declared. -/
def Declared.var (decl : Declared) (w : String) : Option Term := do
  let v ← readVariable w
  if decl.contains v then return if v.1 then .out v.2 else .inp v.2 else none

/-- A term; `var` gives the declared variable that a word names. -/
partial def readTerm (var : String → Option Term) : Sexp → Except String Term
  | .sym l w => do
    if let some r := readDecimal w then
      match r with
      | .ok q => return .num q
      | .error e => throw s!"property, line {l}: {w.take 40}: {e}"
    if let some t := var w then return t
    throw s!"property, line {l}: a number or a declared variable is expected, not {w.take 40}"
  | .list l (.sym _ op :: a :: args) => do
    let s ← readTerm var a
    let ts ← args.mapM (readTerm var)
    match op, ts with
    | "+", _ => return match (s :: ts).reverse with
      | z :: r => r.foldl (fun acc t => .add t acc) z
      | [] => s
    | "-", [] => return .neg s
    | "-", _ => return .add s (match (ts.map Term.neg).reverse with
      | z :: r => r.foldl (fun acc t => .add t acc) z
      | [] => .num 0)
    | "*", _ => return ts.foldl .mul s
    | "/", _ => return ts.foldl .div s
    | _, _ => throw s!"property, line {l}: the operator {op} is not taken in a term (linear \
        terms only: + - * /)"
  | .list l _ => throw s!"property, line {l}: a term is an operator and its arguments"

/-- A formula. `two`: the comparisons of version 2.0 (`==`, `!=`) in place of `=`. -/
partial def readFormula (var : String → Option Term) (two : Bool) :
    Sexp → Except String Formula
  | .sym _ "true" => return .tru
  | .sym _ "false" => return .fls
  | .sym l w => throw s!"property, line {l}: a formula is expected, not {w.take 40}"
  | .list l (.sym _ op :: args) => do
    if op == "and" then return (← args.mapM (readFormula var two)).foldr .and .tru
    if op == "or" then return (← args.mapM (readFormula var two)).foldr .or .fls
    let cmp : Option (Term → Term → Formula) := match op with
      | "<=" => some .le
      | "<" => some .lt
      | ">=" => some fun s t => .le t s
      | ">" => some fun s t => .lt t s
      | "=" => if two then none else some fun s t => .and (.le s t) (.le t s)
      | "==" => if two then some fun s t => .and (.le s t) (.le t s) else none
      | "!=" => if two then some fun s t => .or (.lt s t) (.lt t s) else none
      | _ => none
    let some r := cmp
      | throw s!"property, line {l}: {op} is not taken (only and, or, true, false and \
          comparisons of linear terms)"
    let ts ← args.mapM (readTerm var)
    if two && ts.length > 2 then
      throw s!"property, line {l}: a comparison of version 2.0 takes two terms"
    match List.zipWith r ts (ts.drop 1) with
    | [] => throw s!"property, line {l}: a comparison needs two terms"
    | [f] => return f
    | fs => return fs.foldr .and .tru
  | .list l _ => throw s!"property, line {l}: a formula is expected"

/-- A property as read: the numbers of inputs and outputs declared, and the assertions with the
line of each. -/
structure VnnlibText where
  /-- Number of inputs. -/
  n : Nat
  /-- Number of outputs. -/
  m : Nat
  /-- The assertions, in order. -/
  asserts : List (Nat × Formula)

/-- **Read a VNN-LIB text**. Anything that is not taken is refused with its line. -/
def parseVnnlib (text : String) : Except String VnnlibText := do
  let mut decl : Declared := {}
  let mut n := 0
  let mut m := 0
  let mut topX := 0
  let mut topY := 0
  let mut fs : Array (Nat × Formula) := #[]
  for e in ← sexps text do
    match e with
    | .list l (.sym _ cmd :: args) =>
      if cmd == "declare-const" || cmd == "declare-fun" then
        let (w, ty) ← match cmd == "declare-const", args with
          | true, [.sym _ w, .sym _ ty] => pure (w, ty)
          | false, [.sym _ w, .list _ [], .sym _ ty] => pure (w, ty)
          | _, _ => throw s!"property, line {l}: (declare-const NAME Real) is expected"
        unless ty == "Real" do throw s!"property, line {l}: only the type Real is taken"
        let some v := readVariable w
          | throw s!"property, line {l}: variables are named X_i (inputs) and Y_j (outputs)"
        if decl.contains v then throw s!"property, line {l}: {w} is declared twice"
        decl := decl.insert v
        if v.1 then
          m := m + 1
          topY := max topY (v.2 + 1)
        else
          n := n + 1
          topX := max topX (v.2 + 1)
      else if cmd == "assert" then
        let [a] := args | throw s!"property, line {l}: assert takes one formula"
        fs := fs.push (l, ← readFormula decl.var false a)
      else if ["set-logic", "set-info", "set-option", "check-sat", "get-model",
          "exit"].contains cmd then pure ()
      else if ["vnnlib-version", "declare-network", "declare-input", "declare-output",
          "declare-hidden"].contains cmd then
        throw s!"property, line {l}: {cmd} is version 2 of VNN-LIB; only the version 1 form is \
          read here ((declare-const X_i Real)); the kind onnx-vnnlib-proof reads both"
      else throw s!"property, line {l}: the command {cmd.take 40} is not taken"
    | _ => throw s!"property, line {e.line}: a command is expected"
  unless topX = n do throw "property: the inputs X_i must be numbered from 0 without gaps"
  unless topY = m do throw "property: the outputs Y_j must be numbered from 0 without gaps"
  return ⟨n, m, fs.toList⟩

/-! ### The certificate -/

/-- Raw (untrusted) `vnnlib-proof` certificate. -/
structure VnnlibProofLit where
  /-- Must be `"vnnlib-proof"`. -/
  kind : String
  /-- The text of the VNN-LIB file. -/
  property : String
  /-- The layers of the network. -/
  layers : Array NetLayerLit
  /-- A proof tree in preorder for each disjunct (empty for a disjunct whose box is empty). -/
  proofs : Array (Array ReluNodeLit)
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `vnnlib-proof` certificate. -/
structure VerifiedVnnlib where
  /-- The network. -/
  net : List Layer
  /-- The number of inputs. -/
  n : Nat
  /-- The number of outputs. -/
  m : Nat
  /-- The assertions. -/
  asserts : List Formula
  /-- The proof of each disjunct. -/
  proofs : List (Option PTree)
  /-- **Proof**: the check passes. -/
  ok : ReluGraph.unsatB net n m asserts proofs = true

/-- The most disjuncts that the normal form may have: a conjunction of `or` multiplies them, so a
short text could ask for more than any memory holds. A limit of the program, not of the method. -/
def vnnlibMaxDisjuncts : Nat := 4096

/-- Why a disjunct fails (for messages). -/
def vnnlibCaseError (net : List Layer) (n m i : Nat) (c : List Atom) (t : Option PTree) : String :=
  match mkCase net n m c with
  | none =>
    let A := c.toArray
    let free (up : Bool) := (List.range n).find? fun j =>
      (boundOf up j (A.getD ((bestAt up n A).getD j A.size) default)).isNone
    match free false, free true with
    | some j, _ => s!"property, disjunct {i}: the input X_{j} has no lower bound (a box on the \
        inputs is required)"
    | _, some j => s!"property, disjunct {i}: the input X_{j} has no upper bound (a box on the \
        inputs is required)"
    | _, _ => s!"property, disjunct {i}: a variable is out of range"
  | some (Q, X) =>
    match t with
    | none => s!"proofs[{i}]: no nodes, but the box of disjunct {i} is not empty"
    | some t =>
      let P := prep Q X
      let bad := ((obls P P.B0 t).zip (reluWhere 1 [] t)).find? fun ow => !oblOk P ow.1
      match bad with
      | some (o, w) => (reluOblError P s!"disjunct {i}, {w}" o).replace
          "breaks every claim of anyOf" "meets every atom of the disjunct"
      | none => s!"disjunct {i}: the check failed"

/-- Validate a raw `vnnlib-proof` certificate. -/
def verifyVnnlib (cert : VnnlibProofLit) : Except String VerifiedVnnlib := do
  unless cert.kind = "vnnlib-proof" do
    throw s!"kind: expected \"vnnlib-proof\", got \"{cert.kind}\""
  let P ← parseVnnlib cert.property
  unless 0 < P.n do throw "property: at least one input X_0"
  unless 0 < cert.layers.size do throw "layers: at least one layer"
  let (net, width) ← reluNet cert.layers P.n
  unless width = P.m do
    throw s!"property: {P.m} outputs Y_j are declared and the network has {width}"
  let fs := P.asserts.map (·.2)
  for (l, f) in P.asserts do
    if f.count ≤ vnnlibMaxDisjuncts && f.dnf.isNone then
      throw s!"property, line {l}: a term is not linear (a product of variables, or a division by \
        a variable or by 0)"
  let count := (conj fs).count
  unless count ≤ vnnlibMaxDisjuncts do
    throw s!"property: up to {count} disjuncts in the normal form, more than {vnnlibMaxDisjuncts}"
  let some D := (conj fs).dnf | throw "property: a term is not linear"
  unless D.length = cert.proofs.size do
    throw s!"proofs: one per disjunct of the property ({D.length}), got {cert.proofs.size}"
  let mut ts : Array (Option PTree) := #[]
  for nodes in cert.proofs, i in [0:cert.proofs.size] do
    if nodes.isEmpty then ts := ts.push none
    else
      let na := ((D.getD i []).filter fun a => !a.onInputs).length
      match reluTree nodes 1 (max na 1) (nodes.size + 1) 0 with
      | .error e => throw s!"proofs[{i}], {e}"
      | .ok (t, k) =>
        unless k = nodes.size do
          throw s!"proofs[{i}], nodes: {nodes.size - k} nodes after the end of the tree"
        ts := ts.push (some t)
  let tl := ts.toList
  if h : ReluGraph.unsatB net P.n P.m fs tl = true then
    return ⟨net, P.n, P.m, fs, tl, h⟩
  else
    for c in D, t in tl, i in [0:D.length] do
      unless caseOk net P.n P.m c t do throw (vnnlibCaseError net P.n P.m i c t)
    throw "the check failed"

/-- `verifyVnnlib` of a certificate's JSON value. -/
def verifyVnnlibOfJson (j : Json) : Except String VerifiedVnnlib := do
  let cert ← fromJson? (α := VnnlibProofLit) j
  verifyVnnlib cert

/-- Parse a JSON string and `verifyVnnlib` it. -/
def verifyVnnlibJson (s : String) : Except String VerifiedVnnlib := do
  let j ← Json.parse s
  verifyVnnlibOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetVnnlib

open Englib.Run Englib.Cert

/-- Checks `vnnlib-proof` certificates. -/
def checkVnnlib : KindCheck := .json fun j => do
  let V ← verifyVnnlibOfJson j
  let leaves := (V.proofs.filterMap fun t => t.map fun t => (reluCount t).1).sum
  pure ("unsat",
    s!"  (no input meets all the {V.asserts.length} assertions with its output; {V.n} inputs, \
      {V.m} outputs, {V.net.length} layers, {V.proofs.length} disjuncts, {leaves} leaves; ",
    ["the assertions describe the counterexamples, as in the competition's benchmarks: a file \
       that asserts the outputs that are wanted gets the opposite answer",
      "the property is the file meant: its text is in the certificate, to compare",
      "the network in exact arithmetic: floating-point inference rounds and needs a margin",
      "the weights are those of the deployed network (the checker trusts them)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vnnlib-proof", check := checkVnnlib }]

end Englib.Cert.Kinds.CoreNeuralNetVnnlib
