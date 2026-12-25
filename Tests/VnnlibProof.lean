/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetVnnlib.Meaning

/-!
# Tests: VNN-LIB properties (`vnnlib-proof`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`. The reader of the text is tested here, not proved.
-/

open Englib

namespace Englib.Tests.VnnlibProof

open NeuralNet NeuralNet.Vnnlib Cert

/-! ### The reader -/

/-- A number as the reader takes it. -/
def dec (w : String) : Option Rat := (readDecimal w).bind (·.toOption)
#guard dec "0.1" == some (1 / 10)
#guard dec "-2.5e-1" == some (-1 / 4)
#guard dec "+3E2" == some 300
#guard dec ".5" == some (1 / 2)
#guard dec "7." == some 7
#guard ["", ".", "-", "1e", "1e+", "1.2.3", "0x10", "1_000", "e5", "1e5x", "--1"].all fun w =>
  (readDecimal w).isNone
-- a short text cannot ask for a huge number
#guard (readDecimal "1e999999999").isSome && dec "1e999999999" == none

/-- Two inputs and two outputs. -/
def decls : String := "(declare-const X_0 Real)\n(declare-const X_1 Real)\n\
  (declare-const Y_0 Real)\n(declare-const Y_1 Real)\n"
/-- Whether the only assertion `f` holds of the input `x` and the output `y`, by the values of its
atoms in the normal form (`none` if the text is refused). -/
def holds (f : String) (x y : List Rat) : Option Bool := do
  let P ← (parseVnnlib (decls ++ "(assert " ++ f ++ ")")).toOption
  let D ← (conj (P.asserts.map (·.2))).dnf
  return D.any fun c => c.all fun a =>
    let v := a.f.eval (env x y)
    if a.strict then decide (0 < v) else decide (0 ≤ v)
#guard holds "(<= X_0 1)" [1, 0] [0, 0] == some true
#guard holds "(< X_0 1)" [1, 0] [0, 0] == some false
#guard holds "(>= X_0 1)" [2, 0] [0, 0] == some true
#guard holds "(> Y_1 Y_0)" [0, 0] [1, 1] == some false
#guard holds "(= X_0 X_1)" [3, 3] [0, 0] == some true
#guard holds "(= X_0 X_1)" [3, 2] [0, 0] == some false
#guard holds "(<= 0 X_0 X_1 1)" [1 / 4, 1 / 2] [0, 0] == some true
#guard holds "(<= 0 X_0 X_1 1)" [1 / 2, 1 / 4] [0, 0] == some false
-- subtraction and division group to the left, a minus with one argument is an opposite
#guard holds "(= (- 10 3 X_0) 5)" [2, 0] [0, 0] == some true
#guard holds "(= (/ 12 3 2) X_0)" [2, 0] [0, 0] == some true
#guard holds "(= (- X_0) -2)" [2, 0] [0, 0] == some true
#guard holds "(= (+ X_0 X_1 Y_0 1) 7)" [1, 2] [3, 0] == some true
#guard holds "(= (* 2 (+ X_0 1) 3) 12)" [1, 0] [0, 0] == some true
#guard holds "(or (and (<= X_0 0) (<= Y_0 0)) (and (>= X_0 1)))" [1, 0] [5, 0] == some true
#guard holds "(and (or (<= X_0 0) (<= X_1 0)) (or (<= Y_0 0) (<= Y_1 0)))" [1, 0] [1, 0] ==
  some true
#guard holds "(and (or (<= X_0 0) (<= X_1 0)) (or (<= Y_0 0) (<= Y_1 0)))" [1, 0] [1, 1] ==
  some false
#guard holds "(or)" [0, 0] [0, 0] == some false
#guard holds "(and)" [0, 0] [0, 0] == some true
#guard holds "(or false (<= 1 2))" [0, 0] [0, 0] == some true
-- a term that loses its variables is decided, and a variable written twice counts twice
#guard holds "(<= (- X_0 X_0) 0)" [5, 0] [0, 0] == some true
#guard holds "(<= (+ X_0 X_0) 3)" [2, 0] [0, 0] == some false

/-- The message of a refusal of the text (empty if it is read). -/
def why (text : String) : String :=
  match parseVnnlib text with | .ok _ => "" | .error e => e
/-- Whether the message `s` holds `part`. -/
def has (s part : String) : Bool := (s.splitOn part).length > 1
#guard why (decls ++ "; a comment with ( and \"\n(assert (<= X_0 1)) ; more\n(check-sat)") == ""
#guard why "(declare-fun X_0 () Real)(declare-const Y_0 Real)(assert\n(<= X_0\n1))" == ""
#guard has (why (decls ++ "(assert (<= X_0 1)")) "line 5: '(' is never closed"
#guard has (why (decls ++ "(assert (<= X_0 1)))")) "line 5: ')' without '('"
#guard has (why (decls ++ "\n\n(assert (not (<= X_0 1)))")) "line 7: not is not taken"
#guard has (why (decls ++ "(assert (<= X_2 1))")) "declared variable is expected, not X_2"
#guard has (why (decls ++ "(assert (<= X_0 1e))")) "not 1e"
#guard has (why (decls ++ "(assert (<= X_0))")) "needs two terms"
#guard has (why (decls ++ "(assert (<= (max X_0 1) 1))")) "operator max is not taken"
#guard has (why (decls ++ "(assert (<= X_0 1) (<= X_0 2))")) "assert takes one formula"
#guard has (why (decls ++ "(declare-const X_0 Real)")) "declared twice"
#guard has (why "(declare-const X_0 Int)") "only the type Real"
#guard has (why "(declare-const Z_0 Real)") "named X_i"
#guard has (why "(declare-const X_1 Real)") "numbered from 0"
#guard has (why "(declare-network N (declare-input X float32 [2]))") "version 2"
#guard has (why "(define-fun f () Real 1)") "define-fun is not taken"
#guard has (why "X_0") "a command is expected"

/-! ### Certificates -/

/- The network max(0, x) − max(0, x − 1) clips x to [0, 1]. On [−1, 2] no input has y ≥ 1/2 and
x < 1/2 (proof of `Tests/ReluProofAnyOf.lean`), nor lies in the second disjunct, whose box is
empty. -/
/-- A certificate with the assertions `fs` and the proofs `ps`. -/
def cert (fs ps : String) : String :=
  "{\"kind\":\"vnnlib-proof\",\"property\":\"(declare-const X_0 Real)(declare-const Y_0 Real)" ++
  fs ++
  "\",\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]},{\"weights\":[[1,-1]],\"bias\":[0]}],\
  \"proofs\":[" ++ ps ++ "]}"
def box : String := "(assert (>= X_0 -1))(assert (<= X_0 2))"
def bad : String := "(assert (or (and (>= Y_0 0.5) (< X_0 (* 1 0.5) )) (>= X_0 3)))"
def mult (f m : String) : String := "{\"fact\":" ++ f ++ ",\"m\":" ++ m ++ "}"
/-- `x ≤ 1/2` bounds the input here, so one claim is left: `y < 1/2`, from `y ≤ x ≤ 1/2`; it is
strict, so the leaf needs the sum of the facts below 0. -/
def tree (m : String) : String := "[{\"split\":[0,0]},{\"leaf\":[" ++ mult "[5,0,0]" m ++ "," ++
  mult "[0,1,0]" "-1" ++ "]},{\"leaf\":[" ++ mult "[5,0,0]" "1" ++ "," ++ mult "[0,1,0]" "-1" ++
  "," ++ mult "[3,0,0]" "-1" ++ "," ++ mult "[0,0,0]" "-1" ++ "]}]"
/-- The message of a refusal of a certificate (empty if it passes). -/
def err (s : String) : String := match verifyVnnlibJson s with | .ok _ => "" | .error e => e
-- as written the property is false at x = 1/2 once the strict bound is taken as not strict
#guard has (err (cert (box ++ bad) (tree "1" ++ ",[]"))) "not proved: disjunct 0, the leaf"
/-- The same with y > 1/2: it holds, by nothing at x = 1/2. -/
def bad' : String := bad.replace ">= Y_0" "> Y_0"
#guard err (cert (box ++ bad') (tree "1" ++ ",[]")) == ""
-- the proofs are those of the disjuncts, in order, and none may be missing
#guard has (err (cert (box ++ bad') ("[]," ++ tree "1"))) "the box of disjunct 0 is not empty"
#guard has (err (cert (box ++ bad') (tree "1"))) "one per disjunct of the property (2), got 1"
#guard has (err (cert (box ++ bad') (tree "-1" ++ ",[]"))) "multiplier 0"
-- the same proof of another property: the second disjunct is possible, or the box is wider
#guard has (err (cert (box ++ bad'.replace "X_0 3" "X_0 1") (tree "1" ++ ",[]")))
  "the box of disjunct 1 is not empty"
#guard has (err (cert ((box ++ bad').replace "(* 1 0.5)" "0.75") (tree "1" ++ ",[]"))) "not proved"
-- an input needs both bounds; products of variables and too many disjuncts are refused
#guard has (err (cert ("(assert (>= X_0 -1))(assert (>= Y_0 2))") (tree "1")))
  "X_0 has no upper bound"
#guard has (err (cert (box ++ "(assert (<= (* X_0 X_0) 1))") (tree "1"))) "is not linear"
#guard has (err (cert (box ++ String.join (List.replicate 13 "(assert (or (<= Y_0 0) (<= Y_0 1)))"))
  (tree "1"))) "8192 disjuncts"
#guard has (err ((cert (box ++ bad') (tree "1" ++ ",[]")).replace "Y_0 Real)" "Y_0 Real)\
  (declare-const Y_1 Real)")) "2 outputs Y_j are declared and the network has 1"
-- no disjunct at all: nothing meets `false`
#guard err (cert "(assert false)" "") == ""

/- The meaning: no input meets all the assertions with its output. -/
example (V : VerifiedVnnlib) (x : List ℚ) (hx : x.length = V.n) :
    ¬ ∀ f ∈ V.asserts, f.Holds x (eval V.net x) :=
  V.unsat hx

/-- The meaning of an assertion is the comparison it writes: `X_0 + Y_0 ≤ 1`. -/
example (x y : List ℚ) : (Formula.le (.add (.inp 0) (.out 0)) (.num 1)).Holds x y ↔
    x.getD 0 0 + y.getD 0 0 ≤ 1 := Iff.rfl

end Englib.Tests.VnnlibProof
