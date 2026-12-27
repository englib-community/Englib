/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Experiment.Optimal.Meaning

/-!
# Tests: `optimal-design`

Plans known to be the best: the two ends for a line, the ends and the middle in equal shares for a
parabola, the corners for main effects. The plan of nine points for two factors. Boxes that need
cells; candidates; claims just above what is true; the test of polynomials; malformed certificates.
Checked when `Tests` is built.
-/

open Englib Optimal

namespace Englib.Tests.OptimalDesign

/-! ### Polynomials on a box -/

/- `x (1 - x) ≥ 0` on `[0, 1]`, not on `[0, 1.01]`; `(x - 1/2)² ≥ 0` needs a cut at 1/2. -/
#guard nonnegOn [(0, 1)] [(1, [1]), (-1, [2])] && !nonnegOn [(0, 101 / 100)] [(1, [1]), (-1, [2])]
def sq : MvPoly := [(1, [2]), (-1, [1]), (1 / 4, [])]
#guard !nonnegOn [(0, 1)] sq && (Cells.cut 0 (1 / 2) .leaf .leaf).ok sq [(0, 1)]
#guard !(Cells.cut 0 (1 / 3) .leaf .leaf).ok sq [(0, 1)]
/- An interval of one point, exponents beyond the box, no variables. -/
#guard nonnegOn [(2, 2)] [(1, [1]), (-2, [])] && !nonnegOn [(2, 2)] [(1, [1]), (-3, [])]
#guard !nonnegOn [(0, 1)] [(1, [0, 1])] && nonnegOn [] [(1, [])] && !nonnegOn [] [(-1, [])]
/- The rows: `x² = Σ s_j t^j u^(3-j)` on `[1, 3]` is `(u + 3t)² (u + t)`. -/
#guard powRow 3 1 3 2 == [1, 7, 15, 9]
#guard sqRange (-2, 1) == (0, 4) && sqRange (-3, -2) == (4, 9) && sqRange (2, 3) == (4, 9)
/- A value at any point of the box is never negative when the test passes (random points). -/
#guard (List.range 200).all fun s =>
  let c (i : Nat) : Rat := ((s * 7919 + i * 104729) % 23 : Nat) - 8
  let p : MvPoly := [(c 1, []), (c 2, [1]), (c 3, [0, 1]), (c 4, [2, 1]), (c 5, [1, 2]), (c 6, [3])]
  let v (x y : Rat) : Rat :=
    c 1 + c 2 * x + c 3 * y + c 4 * x * x * y + c 5 * x * y * y + c 6 * x * x * x
  let small := (List.range 9).all fun i => (List.range 9).all fun j =>
    0 ≤ v (-1 + (i : Rat) * 3 / 8) ((j : Rat) / 8)
  small || !nonnegOn [(-1, 2), (0, 1)] p

/-! ### Certificates -/

/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyOptimalJson s with | .ok _ => "" | .error e => e
def passes (s : String) : Bool := why s == ""
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
/-- One factor `x` from `low` to `high`. -/
def one (low high model tests rest : String) : String :=
  "{\"kind\":\"optimal-design\",\"factors\":[{\"name\":\"x\",\"low\":" ++ low ++ ",\"high\":" ++
  high ++ "}],\"model\":" ++ model ++ ",\"tests\":[" ++ tests ++ "]," ++ rest ++ "}"
def pt (x n : String) : String := "{\"at\":[" ++ x ++ "],\"times\":" ++ n ++ "}"
def eff (e : String) : String := "\"efficiency\":" ++ e
def line : String := "[[],[\"x\"]]"
def para : String := "[[],[\"x\"],[\"x\",\"x\"]]"
def three (n : String) : String := pt "-1" "1" ++ "," ++ pt "0" n ++ "," ++ pt "1" "1"

/- A line: the two ends, half the tests each. -/
#guard passes (one "-1" "1" line (pt "-1" "1" ++ "," ++ pt "1" "1") (eff "1"))
#guard passes (one "3" "7" line (pt "3" "5" ++ "," ++ pt "7" "5") (eff "1"))
/- Three points for a line: `f(x)ᵀ M⁻¹ f(x)` is 5/2 at the ends, so at least 4/5. -/
#guard passes (one "-1" "1" line (three "1") (eff "0.8"))
#guard mentions (one "-1" "1" line (three "1") (eff "0.81")) "the claim is too high"
/- A parabola: the ends and the middle, a third each; more tests in the middle are worse. -/
#guard passes (one "-1" "1" para (three "1") (eff "1"))
#guard passes (one "-1" "1" para (three "2") (eff "0.75")) &&
  !passes (one "-1" "1" para (three "2") (eff "0.76"))
/- The same plan on [2, 4]: the squares do not help there, and cells are needed below 1. -/
def shifted : String := pt "2" "1" ++ "," ++ pt "3" "1" ++ "," ++ pt "4" "1"
#guard mentions (one "2" "4" para shifted (eff "0.99")) "x from 2 to 4: cut it"
#guard Cert.refusalOutcome (why (one "2" "4" para shifted (eff "0.99"))) == "not-proved"
#guard passes (one "2" "4" para shifted (eff "0.6" ++ ",\"cells\":[[0,3],0,0]"))
/- Three points only: a cubic cannot be fitted. -/
#guard mentions (one "-1" "1" "[[],[\"x\"],[\"x\",\"x\"],[\"x\",\"x\",\"x\"]]" (three "1")
  (eff "0.1")) "cannot fit the model"
/- The candidates: only the listed points count. -/
def cands (l : String) : String := ",\"candidates\":[" ++ l ++ "]"
#guard passes (one "0" "0" line (three "1") (eff "0.8" ++ cands "[-1],[0],[1]"))
#guard passes (one "0" "0" line (pt "-1" "1" ++ "," ++ pt "1" "1") (eff "1" ++ cands "[-1],[1]"))
#guard mentions (one "0" "0" line (three "1") (eff "0.8" ++ cands "[-1],[0],[1],[2]"))
  "at the candidate [2], f(x)ᵀ M⁻¹ f(x) is 7: this shows an efficiency of 28.57%"
#guard mentions (one "0" "0" line (three "1") (eff "0.8" ++ cands "[-1],[1]")) "not one of"
/- Malformed. -/
#guard mentions (one "-1" "1" line (three "0") (eff "0.8")) "above 0"
#guard mentions (one "-1" "1" line (three "1") (eff "1.1")) "at most 1"
#guard mentions (one "-1" "0.5" line (three "1") (eff "0.5")) "outside the domain"
#guard mentions (one "1" "-1" line (three "1") (eff "0.5")) "high is below low"
#guard mentions (one "-1" "1" line (three "1") (eff "0.8" ++ ",\"cells\":[[0,0],0]")) "two parts"
#guard mentions (one "-1" "1" line (three "1") (eff "0.8" ++ ",\"cells\":[[1,0],0,0]")) "factor 1"
#guard mentions (one "-1" "1" line (three "1") (eff "0.8" ++ ",\"cells\":[0,0]")) "one tree"

/-- Two factors from -1 to 1. -/
def two (model tests rest : String) : String :=
  "{\"kind\":\"optimal-design\",\"factors\":[{\"name\":\"x\",\"low\":-1,\"high\":1}," ++
  "{\"name\":\"y\",\"low\":-1,\"high\":1}],\"model\":" ++ model ++ ",\"tests\":[" ++ tests ++
  "]," ++ rest ++ "}"
def grid (l : List String) (n : String → String → String) : String :=
  ",".intercalate (l.flatMap fun a => l.map fun b => pt (a ++ "," ++ b) (n a b))
def quad : String := "[[],[\"x\"],[\"y\"],[\"x\",\"y\"],[\"x\",\"x\"],[\"y\",\"y\"]]"
/- The four corners are the best plan for main effects and the interaction. -/
#guard passes (two "[[],[\"x\"],[\"y\"],[\"x\",\"y\"]]" (grid ["-1", "1"] fun _ _ => "1") (eff "1"))
/- The nine points of the square in equal shares: at least 24/29 for the quadratic model. -/
#guard passes (two quad (grid ["-1", "0", "1"] fun _ _ => "1") (eff "\"24/29\""))
#guard !passes (two quad (grid ["-1", "0", "1"] fun _ _ => "1") (eff "\"24001/29000\""))
/- With better shares, very near the best. -/
def share (a b : String) : String :=
  match a == "0", b == "0" with | true, true => "481" | false, false => "729" | _, _ => "401"
#guard passes (two quad (grid ["-1", "0", "1"] share) (eff "0.9999"))
#guard !passes (two quad (grid ["-1", "0", "1"] share) (eff "1"))

/-! ### The theorem -/

/-- The best plan for a line, for any other plan on `[-1, 1]`: its determinant is at most that of
the plan with the two ends. -/
def ends : Problem where
  k := 1
  model := #[[0], [1]]
  tests := #[[-1], [1]]
  weights := #[1 / 2, 1 / 2]
  inv := #[#[1, 0], #[0, 1]]
  eff := 1
  domain := .box [(-1, 1)] .leaf
#guard ends.check
example (h : ends.check = true) {T : Fin 5 → ℕ → ℝ} (hT : ∀ i, T i ∈ ends.set) :
    (infoR T (fun _ => (1 / 5 : ℝ)) ends.f).det ≤ ends.M.det := by
  have := Problem.det_le h hT (w := fun _ => 1 / 5) (fun _ => by norm_num) (by norm_num)
  simpa [ends] using this

end Englib.Tests.OptimalDesign
