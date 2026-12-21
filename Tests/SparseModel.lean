/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Sparse models from data

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

/-- An integer as a JSON rational. -/
def sjr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- The points `x = 1, 2, 3` with measured values `ys`, the library `1, x`, the model `2 x`
within `eps`, one excluded set `terms` with weights `w` (point, weight), and a claim. -/
def line (ys : List Int) (eps : Int) (terms : List Nat) (w : List (Nat × Int))
    (claim : String) : String :=
  "{\"kind\":\"sparse-model\",\"variables\":[\"x\"],\"terms\":[" ++
  "{\"name\":\"1\",\"powers\":[0]},{\"name\":\"x\",\"powers\":[1]}],\"data\":[" ++
  ",".intercalate ([1, 2, 3].map fun x => "[" ++ sjr x ++ "]") ++ "],\"measured\":[" ++
  ",".intercalate (ys.map sjr) ++ "],\"tolerance\":" ++ sjr eps ++
  ",\"coefficients\":[" ++ sjr 0 ++ "," ++ sjr 2 ++ "],\"excluded\":[" ++
  (if terms.isEmpty && w.isEmpty then "" else
    "{\"terms\":" ++ toString terms ++ ",\"weights\":[" ++ ",".intercalate (w.map fun (j, l) =>
      "{\"point\":" ++ toString j ++ ",\"weight\":" ++ sjr l ++ "}") ++ "]}") ++
  "],\"claim\":\"" ++ claim ++ "\"}"

/-- The weights `-1, +1` on the first two points: orthogonal to the constant term. -/
def noConstant : List (Nat × Int) := [(0, -1), (1, 1)]

/- Accepted: `2 x` fits exactly, and no constant model fits (so none with fewer terms). -/
#guard match Cert.verifySparseModelJson (line [2, 4, 6] 0 [0] noConstant "sparsest") with
  | .ok V => V.level == 2 && V.formula == "2 x"
  | .error _ => false

/- Accepted as irreducible, and as a fit without any excluded set. -/
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 0 [0] noConstant "irreducible")).toBool
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 0 [] [] "fits")).toBool

/- Refused: the measured value 7 at `x = 3` is off by 1, above the tolerance 0. -/
#guard (Cert.verifySparseModelJson (line [2, 4, 7] 0 [0] noConstant "fits")).toBool == false

/- Refused: sparsest with no excluded set. -/
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 0 [] [] "sparsest")).toBool == false

/- Refused: weights not orthogonal to the constant term. -/
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 0 [0] [(0, 1)] "sparsest")).toBool == false

/- Refused: the same weights do not exclude the model's own term `x`. -/
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 0 [0, 1] noConstant "sparsest")).toBool ==
  false

/- Refused: with the tolerance 1, `∑ w y = 2` is not above `1 × ∑ |w| = 2` (a constant 3 is
within 1 of 2 and 4, so the weights prove nothing). -/
#guard (Cert.verifySparseModelJson (line [2, 4, 6] 1 [0] noConstant "sparsest")).toBool == false

/- The number of sets of at most `k` of `n` terms. -/
#guard Cert.setsUpTo 10 1 == 11
#guard Cert.setsUpTo 5 2 == 16
#guard Cert.setsUpTo 4 4 == 16

/-- With the claim `sparsest`, every model that fits has at least as many terms. -/
example (V : Cert.VerifiedSparseModel) (hl : V.level = 2) {ξ : Fin V.p → ℚ}
    (hf : V.problem.Fits ξ) :
    (Finset.univ.filter fun i => V.coef i ≠ 0).card ≤
      (Finset.univ.filter fun i => ξ i ≠ 0).card :=
  V.sparsest' hl hf
