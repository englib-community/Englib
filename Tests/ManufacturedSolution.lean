/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Verification.Manufactured.Defs
import Englib.Cert.Core.Verification.Manufactured

/-!
# Tests: manufactured solutions

Derivatives of polynomials against values computed by hand, operators applied to solutions,
restrictions to faces, then `manufactured-solution` certificates: accepted ones, each refusal,
and the example files.
-/

open Englib Englib.MvPoly Englib.Verification.Manufactured Englib.Cert

-- derivatives: ∂²/∂x² (x³y) = 6xy; ∂/∂y (x³y) = x³; ∂³/∂x∂y² (x³y) = 0
#guard eqv (pdIter 0 2 [(1, [3, 1])]) [(6, [1, 1])]
#guard eqv (pdMulti [0, 1] [(1, [3, 1])]) [(1, [3])]
#guard eqv (pdMulti [1, 2] [(1, [3, 1])]) []
#guard eqv (pdMulti [] [(1, [3, 1])]) [(1, [3, 1])]
-- a derivative in a variable the polynomial does not have is zero
#guard isZero (pdMulti [0, 0, 1] [(1, [3, 1])])
#guard !isZero [(1, [3, 1]), (-1, [3, 1]), (2, [])]
#guard isZero [(1, [3, 1]), (-1, [3, 1, 0])]

-- the Laplacian of x²y² is 2y² + 2x²; of the harmonic x² − y² it is 0
/-- The operator `−∂²/∂x² − ∂²/∂y²`. -/
def negLaplace : Operator := [([(-1, [])], [2, 0]), ([(-1, [])], [0, 2])]
#guard eqv (apply negLaplace [(1, [2, 2])]) [(-2, [0, 2]), (-2, [2])]
#guard isZero (apply negLaplace [(1, [2]), (-1, [0, 2])])
#guard decide (Solves negLaplace [(1, [2, 2])] [(-2, [0, 2]), (-2, [2])])
#guard !decide (Solves negLaplace [(1, [2, 2])] [(2, [0, 2]), (2, [2])])
-- a variable coefficient: (1 + x) u' with u = x² gives 2x + 2x²
#guard eqv (apply [([(1, []), (1, [1])], [1])] [(1, [2])]) [(2, [1]), (2, [2])]
-- terms that vanish on the solution: a linear u does not exercise the second derivatives
#guard idleTerms negLaplace [(1, [1, 1])] == [0, 1]
#guard idleTerms negLaplace [(1, [2, 1])] == [1]
#guard idleTerms negLaplace [(1, [2, 2])] == []

-- restriction to a plane: x²y + y at x = 3 is 10y; at y = 1/2 it is x²/2 + 1/2
#guard eqv (restrict 0 3 [(1, [2, 1]), (1, [0, 1])]) [(10, [0, 1])]
#guard eqv (restrict 1 (1 / 2) [(1, [2, 1]), (1, [0, 1])]) [(1 / 2, [2]), (1 / 2, [])]
#guard eqv (var 2) [(1, [0, 0, 1])]

-- boundary conditions of u = x² + x y on the face x = 1: u = 1 + y; outward slope 2 + y;
-- on the face x = 0 the outward slope is −y
#guard decide (Face.Holds ⟨0, 1, 1, 1, 0, [(1, []), (1, [0, 1])]⟩ [(1, [2]), (1, [1, 1])])
#guard decide (Face.Holds ⟨0, 1, 1, 0, 1, [(2, []), (1, [0, 1])]⟩ [(1, [2]), (1, [1, 1])])
#guard decide (Face.Holds ⟨0, 0, -1, 0, 1, [(-1, [0, 1])]⟩ [(1, [2]), (1, [1, 1])])
#guard !decide (Face.Holds ⟨0, 0, -1, 0, 1, [(1, [0, 1])]⟩ [(1, [2]), (1, [1, 1])])
-- Robin: 2u + 3 ∂u/∂n at x = 1 is 2(1 + y) + 3(2 + y) = 8 + 5y
#guard decide (Face.Holds ⟨0, 1, 1, 2, 3, [(8, []), (5, [0, 1])]⟩ [(1, [2]), (1, [1, 1])])
-- data given on the whole space are compared on the face only
#guard decide (Face.Holds ⟨0, 1, 1, 1, 0, [(1, [2]), (1, [1, 1])]⟩ [(1, [2]), (1, [1, 1])])

/-! ### `manufactured-solution` -/

/-- The heat problem of the kind's page, `u_t − u_xx / 2 = f` with `u = x³ + x t²`, with the
source `src` and the fields `rest` (starting with a comma, or empty). -/
def heatJson (src rest : String) : String :=
  "{\"kind\":\"manufactured-solution\",\"variables\":[\"x\",\"t\"]," ++
  "\"operator\":[{\"coefficient\":[{\"c\":1,\"e\":[]}],\"derivative\":[0,1]}," ++
  "{\"coefficient\":[{\"c\":-0.5,\"e\":[]}],\"derivative\":[2,0]}]," ++
  "\"solution\":[{\"c\":1,\"e\":[3]},{\"c\":1,\"e\":[1,2]}]," ++
  "\"source\":" ++ src ++ rest ++ "}"

/-- The right source, `2xt − 3x`. -/
def heatSrc : String := "[{\"c\":-3,\"e\":[1]},{\"c\":2,\"e\":[1,1]}]"

/-- Is the certificate accepted? -/
def mmsOk (s : String) : Bool := (verifyManufacturedSolutionJson s).toOption.isSome

/-- The message of a refusal (empty when accepted). -/
def mmsError (s : String) : String :=
  match verifyManufacturedSolutionJson s with
  | .ok _ => ""
  | .error e => e

/-- Does `s` contain `part`? -/
def hasPart (s part : String) : Bool := (s.splitOn part).length > 1

#guard mmsOk (heatJson heatSrc "")
-- the source written in another order, with a split term and trailing zero exponents
#guard mmsOk (heatJson
  "[{\"c\":1,\"e\":[1,1]},{\"c\":-3,\"e\":[1,0]},{\"c\":1,\"e\":[1,1]},{\"c\":0,\"e\":[5]}]" "")
-- the sign error of the diffusion term: 2xt + 3x
#guard !mmsOk (heatJson "[{\"c\":3,\"e\":[1]},{\"c\":2,\"e\":[1,1]}]" "")
#guard hasPart (mmsError (heatJson "[{\"c\":3,\"e\":[1]},{\"c\":2,\"e\":[1,1]}]" ""))
  "the coefficient of x is -3 in L u"
-- a missing term, a term too many
#guard !mmsOk (heatJson "[{\"c\":2,\"e\":[1,1]}]" "")
#guard hasPart (mmsError (heatJson
  "[{\"c\":-3,\"e\":[1]},{\"c\":2,\"e\":[1,1]},{\"c\":1,\"e\":[0,2]}]" ""))
  "the coefficient of t^2 is 0 in L u"
-- more exponents than variables; a zero denominator
#guard hasPart (mmsError (heatJson "[{\"c\":-3,\"e\":[1,0,0]},{\"c\":2,\"e\":[1,1]}]" ""))
  "source[0].e: 3 exponents for 2 variables"
#guard !mmsOk (heatJson "[{\"c\":\"-3/0\",\"e\":[1]},{\"c\":2,\"e\":[1,1]}]" "")

-- boundary conditions: u = 0 at x = 0, u = 1 + t² at x = 1, u = x³ at t = 0 (initial)
/-- The box of the heat problem. -/
def heatBox : String := ",\"box\":{\"lower\":[0,0],\"upper\":[1,1]}"
#guard mmsOk (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[]}," ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"dirichlet\"," ++
  "\"value\":[{\"c\":1,\"e\":[]},{\"c\":1,\"e\":[0,2]}]}," ++
  "{\"axis\":1,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[{\"c\":1,\"e\":[3]}]}]"))
#guard ((verifyManufacturedSolutionJson (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[]}]"))).toOption.map
  (·.faces.length)) == some 1
-- a wrong value at x = 1
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"dirichlet\"," ++
  "\"value\":[{\"c\":1,\"e\":[]},{\"c\":1,\"e\":[0,1]}]}]")))
  "on the face x = 1, u differs"
-- the slope at x = 1 is 3 + t² outward; at x = 0 it is −t² outward, not t²
#guard mmsOk (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"neumann\"," ++
  "\"value\":[{\"c\":3,\"e\":[]},{\"c\":1,\"e\":[0,2]}]}," ++
  "{\"axis\":0,\"side\":\"lower\",\"condition\":\"neumann\",\"value\":[{\"c\":-1,\"e\":[0,2]}]}]"))
#guard !mmsOk (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"lower\",\"condition\":\"neumann\",\"value\":[{\"c\":1,\"e\":[0,2]}]}]"))
-- Robin at x = 1: u + 2 ∂u/∂n = 1 + t² + 2 (3 + t²) = 7 + 3t²
#guard mmsOk (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"robin\",\"alpha\":1,\"beta\":2," ++
  "\"value\":[{\"c\":7,\"e\":[]},{\"c\":3,\"e\":[0,2]}]}]"))
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"robin\",\"value\":[]}]")))
  "needs alpha and beta"
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"upper\",\"condition\":\"robin\",\"alpha\":0,\"beta\":0,\"value\":[]}]")))
  "both 0"
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++ ",\"boundary\":[" ++
  "{\"axis\":0,\"side\":\"lower\",\"condition\":\"dirichlet\",\"alpha\":1,\"value\":[]}]")))
  "\"robin\" condition only"
-- malformed faces: no box, an axis that is not a variable, unknown side or condition
#guard hasPart (mmsError (heatJson heatSrc
  ",\"boundary\":[{\"axis\":0,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[]}]"))
  "box: needed"
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++
  ",\"boundary\":[{\"axis\":2,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[]}]")))
  "axis: 2 is not a variable"
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++
  ",\"boundary\":[{\"axis\":0,\"side\":\"left\",\"condition\":\"dirichlet\",\"value\":[]}]")))
  "side: \"left\" is unknown"
#guard hasPart (mmsError (heatJson heatSrc (heatBox ++
  ",\"boundary\":[{\"axis\":0,\"side\":\"lower\",\"condition\":\"periodic\",\"value\":[]}]")))
  "condition: \"periodic\" is unknown"
#guard hasPart (mmsError (heatJson heatSrc (",\"box\":{\"lower\":[0,1],\"upper\":[1,1]}" ++
  ",\"boundary\":[{\"axis\":0,\"side\":\"lower\",\"condition\":\"dirichlet\",\"value\":[]}]")))
  "lower[1] must be below upper[1]"
#guard hasPart (mmsError (heatJson heatSrc ",\"box\":{\"lower\":[0],\"upper\":[1,1]}"))
  "box.lower: expected 2 entries"
-- a box is checked also when no boundary condition uses it
#guard hasPart (mmsError (heatJson heatSrc ",\"box\":{\"lower\":[2,0],\"upper\":[1,1]}"))
  "lower[0] must be below upper[0]"
#guard mmsOk (heatJson heatSrc heatBox)

-- mesh studies: errors 4 times smaller on a mesh twice finer show order 2, not order 1
/-- A study with the formal order `p` and errors falling by 4. -/
def study (p : String) : String :=
  "{\"formalOrder\":" ++ p ++ ",\"tolerance\":0.1,\"levels\":[" ++
  "{\"spacing\":0.25,\"error\":0.016},{\"spacing\":0.125,\"error\":0.004}]}"
#guard mmsOk (heatJson heatSrc (",\"convergence\":[" ++ study "2" ++ "]"))
#guard ((verifyManufacturedSolutionJson (heatJson heatSrc
  (",\"convergence\":[" ++ study "2" ++ "," ++ study "2" ++ "]"))).toOption.map
  (·.studies.length)) == some 2
#guard hasPart (mmsError (heatJson heatSrc
  (",\"convergence\":[" ++ study "2" ++ "," ++ study "1" ++ "]")))
  "convergence[1]: observed order on the two finest meshes ≈ 2.000"
#guard hasPart (mmsError (heatJson heatSrc
  ",\"convergence\":[{\"formalOrder\":2,\"tolerance\":0.1,\"levels\":[]}]"))
  "convergence[0]: levels: at least two meshes"
-- a study does not rescue a wrong source
#guard !mmsOk (heatJson "[{\"c\":3,\"e\":[1]},{\"c\":2,\"e\":[1,1]}]"
  (",\"convergence\":[" ++ study "2" ++ "]"))

-- malformed certificates
#guard hasPart (mmsError "{\"kind\":\"order-of-accuracy\",\"variables\":[\"x\"],\"operator\":[],\
  \"solution\":[],\"source\":[]}") "kind: expected"
#guard hasPart (mmsError "{\"kind\":\"manufactured-solution\",\"variables\":[],\"operator\":[],\
  \"solution\":[],\"source\":[]}") "at least one variable"
#guard hasPart (mmsError "{\"kind\":\"manufactured-solution\",\"variables\":[\"x\",\"x\"],\
  \"operator\":[],\"solution\":[],\"source\":[]}") "named twice"
#guard hasPart (mmsError "{\"kind\":\"manufactured-solution\",\"variables\":[\"x\"],\
  \"operator\":[],\"solution\":[],\"source\":[]}") "operator: at least one term"
#guard hasPart (mmsError "{\"kind\":\"manufactured-solution\",\"variables\":[\"x\"],\
  \"operator\":[{\"coefficient\":[{\"c\":1,\"e\":[]}],\"derivative\":[0,1]}],\
  \"solution\":[],\"source\":[]}") "operator[0].derivative: 2 orders for 1 variables"

-- three space variables and time: u_t − Δu with u = x²yz + t z³ gives z³ − 2yz − 6tz
#guard mmsOk ("{\"kind\":\"manufactured-solution\",\"variables\":[\"x\",\"y\",\"z\",\"t\"]," ++
  "\"operator\":[{\"coefficient\":[{\"c\":1,\"e\":[]}],\"derivative\":[0,0,0,1]}," ++
  "{\"coefficient\":[{\"c\":-1,\"e\":[]}],\"derivative\":[2]}," ++
  "{\"coefficient\":[{\"c\":-1,\"e\":[]}],\"derivative\":[0,2]}," ++
  "{\"coefficient\":[{\"c\":-1,\"e\":[]}],\"derivative\":[0,0,2]}]," ++
  "\"solution\":[{\"c\":1,\"e\":[2,1,1]},{\"c\":1,\"e\":[0,0,3,1]}]," ++
  "\"source\":[{\"c\":1,\"e\":[0,0,3]},{\"c\":-2,\"e\":[0,1,1]},{\"c\":-6,\"e\":[0,0,1,1]}]}")

-- refused at once, not computed: an exponent or an order of derivative beyond the limit
#guard hasPart (mmsError (heatJson "[{\"c\":1,\"e\":[1000000000]}]" "")) "the largest taken"
#guard hasPart (mmsError ((heatJson heatSrc "").replace "\"derivative\":["
  "\"derivative\":[1000000000,")) "derivative"

-- the example certificates
#eval show IO Unit from do
  let dir := "examples/certificates/"
  for f in ["poisson", "convection_diffusion", "heat", "upwind"] do
    match verifyManufacturedSolutionJson
      (← IO.FS.readFile (dir ++ "valid_manufactured_solution_" ++ f ++ ".json")) with
    | .ok V =>
      unless V.studies.length = 1 ∧ !V.faces.isEmpty do
        throw (IO.userError s!"valid example {f}: a study and boundary conditions expected")
    | .error e => throw (IO.userError s!"valid example {f} refused: {e}")
  for (f, part) in [("sign_error", "source: it is not L u"),
      ("inward_slope", "the outward normal derivative of u differs"),
      ("upwind_second_order", "convergence[0]: observed order")] do
    let e := mmsError (← IO.FS.readFile (dir ++ "invalid_manufactured_solution_" ++ f ++ ".json"))
    unless hasPart e part do
      throw (IO.userError s!"invalid example {f}: expected a refusal with \"{part}\", got \"{e}\"")
