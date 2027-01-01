/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.TetError
public import Englib.Core.FiniteElement.TetTime.Defs

/-!
# TetHeatError: a proved bound, at every time, on a temperature that changes

A solver has computed how the temperature of a solid part changes, for the model
`m ∂u/∂t − div (a ∇u) + c u = f` on a mesh of tetrahedra, at a list of times. The checker proves that
at **every** time after 0, listed or not, the error in stored heat `Σ ∫ m (u − u_h)²` is at most
`tol²` (`Englib.Core.FiniteElement.TetTime`). It can also prove that an average temperature stays in
a range at a given time, or during a whole period (`goals`).

```json
{
  "kind": "tet-heat-error",
  "nodes": [[0, 0, 0], ...],
  "tetrahedra": [[0, 1, 3, 7], ...],
  "m": 2, "a": 1, "f": 0,
  "fixed": [{ "faces": [[0, 3], ...], "value": 100 }],
  "inflow": [], "insulated": [[1, 2], ...], "exchange": [],
  "initial": 20,
  "times": [0, "1/10", ...],
  "factor": [0, 1, ...],
  "u": [[20, 20, ...], [21, ...], ...],
  "flow": [[[1, 0, "-1/2", "-1/2"], ...], ...],
  "flowEnd": [[[1, 0, "-1/2", "-1/2"], ...], ...],
  "tol": "1/100",
  "goals": [{ "weight": [0, 2, ...], "first": 3, "last": 5, "lo": 20, "hi": 25 }]
}
```

The mesh, the materials and the surface are as in `tet-error`. `m` (or `mCells`, per tetrahedron) is
the heat needed to warm a unit of volume by one degree: density times specific heat. `u` has one list
of node values per time; between two times `u_h` is on a straight line. `flow` has, per step and
tetrahedron, the flows of the balanced flux at the start of the step, and `flowEnd` those at its end
(the same if left out). `factor`, one number per time, multiplies `f` and `inflow` (1 if left out),
with straight lines in between: a heater that is switched on slowly, for example. The true state at
time 0 is `initial` everywhere, or `initialNodes` (node values).

This says nothing about a real part: the model, its constants and the shape of the mesh are assumed.

## Main definitions

* `Cert.TetHeatLit`, `Cert.VerifiedTetHeat`, `Cert.verifyTetHeat`.

## Main statements

* `Cert.VerifiedTetHeat.err_le`: **at every time the error in stored heat is at most `tol²`**.
* `Cert.VerifiedTetHeat.goal_within`: **a weighted average stays in `[lo, hi]`** during a period.

## Tags

certificate, JSON, finite elements, tetrahedra, heat equation, transient, error bound, a posteriori
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A quantity of interest over time and its claimed range (untrusted): `Σ ∫ weight · u` over the
tetrahedra, at every time from `times[first]` to `times[last]`. -/
structure TetHeatGoalLit where
  /-- The weight, per tetrahedron. -/
  weight : Array RatLit
  /-- Where the period starts, as an index into `times`. -/
  first : Nat
  /-- Where the period ends, as an index into `times` (equal to `first` for one time). -/
  last : Nat
  /-- Claimed lower end. -/
  lo : RatLit
  /-- Claimed upper end. -/
  hi : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure TetHeatLit where
  /-- Must be `"tet-heat-error"`. -/
  kind : String
  /-- The corner points, `[x, y, z]`. -/
  nodes : Array (Array RatLit)
  /-- The tetrahedra: four indices into `nodes`. -/
  tetrahedra : Array (Array Nat)
  /-- Coefficient of `∂u/∂t`: density times specific heat. -/
  m : RatLit
  /-- Coefficient `a` of `−div (a ∇u)`. -/
  a : RatLit
  /-- The load. -/
  f : RatLit
  /-- Coefficient of `u` (0 if left out). -/
  c : Option RatLit := none
  /-- `m` per tetrahedron (replaces `m`). -/
  mCells : Option (Array RatLit) := none
  /-- `a` per tetrahedron (replaces `a`). -/
  aCells : Option (Array RatLit) := none
  /-- `c` per tetrahedron (replaces `c`). -/
  cCells : Option (Array RatLit) := none
  /-- The load per tetrahedron (replaces `f`). -/
  fCells : Option (Array RatLit) := none
  /-- The faces with a fixed value. -/
  fixed : Array TetFixedLit
  /-- The faces with a given inflow. -/
  inflow : Option (Array TetFaceLit) := none
  /-- The insulated faces, as `[tetrahedron, face]`. -/
  insulated : Option (Array (Array Nat)) := none
  /-- The faces that exchange with their surroundings. -/
  exchange : Option (Array TetExchangeLit) := none
  /-- The true state at time 0, the same everywhere. -/
  initial : Option RatLit := none
  /-- The true state at time 0, one value per node (instead of `initial`). -/
  initialNodes : Option (Array RatLit) := none
  /-- The times, from 0 on. -/
  times : Array RatLit
  /-- What `f` and `inflow` are multiplied by, per time (1 if left out). -/
  factor : Option (Array RatLit) := none
  /-- The approximate solution: per time, one value per node. -/
  u : Array (Array RatLit)
  /-- Per step and tetrahedron, the flows of the balanced flux at the start of the step. -/
  flow : Array (Array (Array RatLit))
  /-- The same at the end of each step (as at the start if left out). -/
  flowEnd : Option (Array (Array (Array RatLit))) := none
  /-- The claimed bound: `Σ ∫ m (u − u_h)² ≤ tol²` at every time. -/
  tol : RatLit
  /-- Quantities of interest and their claimed ranges (optional). -/
  goals : Option (Array TetHeatGoalLit) := none
  deriving FromJson, ToJson

/-- The model without time of a certificate, with the state and the flows at the start: what
`tet-error` would hold. -/
def TetHeatLit.static (c : TetHeatLit) : TetErrorLit :=
  { kind := "tet-error", nodes := c.nodes, tetrahedra := c.tetrahedra, a := c.a, f := c.f,
    u := c.u.getD 0 #[], flow := c.flow.getD 0 #[], c := c.c, aCells := c.aCells,
    cCells := c.cCells, fCells := c.fCells, fixed := c.fixed, inflow := c.inflow,
    insulated := c.insulated, exchange := c.exchange, tol := c.tol }

/-- The result over time described by a certificate. -/
def tetEvoOf (c : TetHeatLit) : HyperTet.Evo :=
  let M := tetMeshOf c.static
  let T := c.tetrahedra
  let n := T.size
  let ts := c.times.map RatLit.toRat
  let tm := fun i => ts.getD i 0
  let mm := tetCells n c.mCells c.m
  let L := tetCells n c.fCells c.f
  let fac := tetCells ts.size c.factor ⟨1, 1⟩
  let nums (A : Array (Array (Array RatLit))) := A.map fun B => B.map fun r => r.map RatLit.toRat
  let W0 := nums c.flow
  let W1 := match c.flowEnd with
    | some A => nums A
    | none => W0
  let V := c.u.map fun u => tetValues T u
  let interp (v : Array (Array Rat)) : Array HyperTet.Poly :=
    (Par.map Par.chunkSize (fun k => tetInterp (M.p k) fun i => (v.getD k #[]).getD i 0)
      (List.range n)).toArray
  let U := V.map interp
  let I := interp <| match c.initialNodes with
    | some u => tetValues T u
    | none => Array.replicate n (Array.replicate 4 (c.initial.getD ⟨0, 1⟩).toRat)
  -- The flux with the given flows whose divergence is `c u − f + m ∂u_h/∂t`, with `u` at time `x`.
  let field (W : Array (Array (Array Rat))) (i x k : Nat) :
      HyperTet.Poly × HyperTet.Poly × HyperTet.Poly :=
    let w := (W.getD i #[]).getD k #[]
    let at_ (y j : Nat) := ((V.getD y #[]).getD k #[]).getD j 0
    let r := mm.getD k 0 / (tm (i + 1) - tm i)
    let v := Array.ofFn fun j : Fin 4 => M.c k * at_ x j + r * (at_ (i + 1) j - at_ i j)
    let P := Array.ofFn fun j : Fin 4 => M.p k j
    tetField (fun j => P.getD j (0, 0, 0)) (fun j => v.getD j 0) fun j => w.getD j 0
  { M := M, m := fun k => mm.getD k 0, N := ts.size - 1, tm := tm,
    U := fun i k => (U.getD i #[]).getD k [],
    f := fun i k => [[[fac.getD i 0 * L.getD k 0]]],
    inflow := fun i k j => if M.kind k j = 3 then M.inflow k j else fac.getD i 0 * M.inflow k j,
    s0 := fun i k => field W0 i i k, s1 := fun i k => field W1 i (i + 1) k,
    u0 := fun k => I.getD k [] }

/-- A checked certificate. -/
structure VerifiedTetHeat where
  /-- The result over time. -/
  E : HyperTet.Evo
  /-- The claimed bound. -/
  tol : Rat
  /-- The bounds found: `e[i+1]` holds during step `i`. -/
  e : Array Rat
  /-- **Proof**: the checks of the start and of every step. -/
  ok : E.Ok
  /-- **Proof**: the first bound is at least the error at time 0. -/
  start : E.startUp ≤ e.getD 0 0
  /-- **Proof**: each bound is at least the one before plus what the step adds. -/
  step : ∀ i < E.N, e.getD i 0 + E.stepUp i ≤ e.getD (i + 1) 0
  /-- **Proof**: every bound is at most `tol²`. -/
  bound : ∀ i < E.N, e.getD (i + 1) 0 ≤ tol ^ 2
  /-- **Proof**: no two tetrahedra overlap, and there is no hidden crack. -/
  cover : E.M.coverOk = true

/-- What is known after the first `n` steps: the bounds, with their proofs. -/
def TetHeatRun (E : HyperTet.Evo) (n : Nat) : Type :=
  { e : Array Rat // e.size = n + 1 ∧ E.startUp ≤ e.getD 0 0 ∧
    ∀ i < n, E.stepOk i = true ∧ e.getD i 0 + E.stepUp i ≤ e.getD (i + 1) 0 }

/-- One more step, with its bound `y`. -/
def TetHeatRun.push {E : HyperTet.Evo} {n : Nat} (R : TetHeatRun E n) (y : Rat)
    (hs : E.stepOk n = true) (hy : R.1.getD n 0 + E.stepUp n ≤ y) : TetHeatRun E (n + 1) :=
  ⟨R.1.push y, by
    obtain ⟨e, h1, h2, h3⟩ := R
    simp only at hy ⊢
    have old : ∀ i, i < n + 1 → (e.push y).getD i 0 = e.getD i 0 := by
      intro i hi
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h1, Nat.ne_of_lt hi]
    have new : (e.push y).getD (n + 1) 0 = y := by
      rw [← h1]; simp [Array.getD_eq_getD_getElem?]
    refine ⟨by simp [h1], by rw [old 0 (by omega)]; exact h2, fun i hi => ?_⟩
    by_cases hn : i = n
    · subst hn
      rw [old i (by omega), new]
      exact ⟨hs, hy⟩
    · rw [old i (by omega), old (i + 1) (by omega)]
      exact h3 i (by omega)⟩

/-- Check the first `n` steps one after the other, and add up the bound. -/
def tetHeatRun (E : HyperTet.Evo) : (n : Nat) → Except String (TetHeatRun E n)
  | 0 =>
    let s := E.startUp
    .ok ⟨#[s], rfl, Rat.le_refl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => do
    let R ← tetHeatRun E n
    let s := E.step n
    if hs : s.1 = true then
      let x := R.1.getD n 0 + s.2
      let y := HyperTri.Mesh.upBits x
      if hy : x ≤ y then return R.push y hs hy else throw "the check failed"
    else
      unless decide (E.tm n < E.tm (n + 1)) do
        throw s!"times: times[{n + 1}] must be after times[{n}]"
      tetCellErrors s!"start of step {n}: " (E.at_ n 0)
      tetCellErrors s!"end of step {n}: " (E.at_ n 1)
      throw "the check failed"

/-- Check the shape of a raw certificate. -/
def checkTetHeatLit (c : TetHeatLit) : Except String Unit := do
  let n := c.tetrahedra.size
  let T := c.times.size
  checkVector "times" c.times T
  if T < 2 then throw "times: need at least two times"
  unless c.u.size = T do throw s!"u: need {T} rows (one per time), got {c.u.size}"
  for r in c.u, i in [0:T] do checkVector s!"u[{i}]" r c.nodes.size
  for (nm, A) in [("flow", c.flow), ("flowEnd", c.flowEnd.getD c.flow)] do
    unless A.size = T - 1 do throw s!"{nm}: need {T - 1} entries (one per step), got {A.size}"
    for B in A, i in [0:T] do
      unless B.size = n do
        throw s!"{nm}[{i}]: need {n} rows (one per tetrahedron), got {B.size}"
      checkRows s!"{nm}[{i}]" B 4
  checkTetLit c.static
  checkVector "m" #[c.m] 1
  if let some A := c.mCells then checkVector "mCells" A n
  if let some A := c.factor then checkVector "factor" A T
  match c.initial, c.initialNodes with
  | some x, none => checkVector "initial" #[x] 1
  | none, some A => checkVector "initialNodes" A c.nodes.size
  | _, _ => throw "initial: give either initial or initialNodes"

/-- Validate a raw `tet-heat-error` certificate. -/
def verifyTetHeat (c : TetHeatLit) : Except String VerifiedTetHeat := do
  unless c.kind = "tet-heat-error" do
    throw s!"kind: expected \"tet-heat-error\", got \"{c.kind}\""
  checkTetHeatLit c
  let E := tetEvoOf c
  let tol := c.tol.toRat
  unless decide (0 < tol) do throw "tol: must be above 0"
  unless decide (E.tm 0 = 0) do throw "times: the first must be 0"
  if hb : E.baseOk = true then
    if hc : E.M.coverOk = true then
      let R ← tetHeatRun E E.N
      if ht : (List.range E.N).all (fun i => decide (R.1.getD (i + 1) 0 ≤ tol ^ 2)) = true then
        return ⟨E, tol, R.1, ⟨hb, fun i hi => (R.2.2.2 i hi).1⟩, R.2.2.1,
          fun i hi => (R.2.2.2 i hi).2, fun i hi => by
            simpa using List.all_eq_true.1 ht i (List.mem_range.2 hi), hc⟩
      else
        throw s!"the error may exceed tol: the smallest tol that can be proved is about \
          {showDecUp (plateSqrtUp (R.1.getD E.N 0)) 9}"
    else
      tetCoverErrors E.M
      throw "the check failed"
  else
    throw "m: must be above 0"

/-- A checked quantity of interest over time. -/
structure VerifiedTetHeatGoal (V : VerifiedTetHeat) where
  /-- The weight, per tetrahedron. -/
  w : Nat → Rat
  /-- Where the period starts. -/
  first : Nat
  /-- Where the period ends. -/
  last : Nat
  /-- Lower end. -/
  lo : Rat
  /-- Upper end. -/
  hi : Rat
  /-- **Proof**: the period starts after time 0 if it is one time only, and it ends in time. -/
  mem : first ≤ last ∧ 0 < last ∧ last ≤ V.E.N
  /-- **Proof**: at both ends of each step of the period, the range has room for the error. -/
  steps : ∀ i, first ≤ i → i < last →
    HyperTet.Evo.goalOk (V.E.gain w) (V.e.getD (i + 1) 0) (V.E.quant w i) lo hi = true ∧
    HyperTet.Evo.goalOk (V.E.gain w) (V.e.getD (i + 1) 0) (V.E.quant w (i + 1)) lo hi = true
  /-- **Proof**: the same at the last time. -/
  stop : HyperTet.Evo.goalOk (V.E.gain w) (V.e.getD last 0) (V.E.quant w last) lo hi = true

/-- Validate one of the `goals` of a raw certificate. -/
def verifyTetHeatGoal (V : VerifiedTetHeat) (nm : String) (g : TetHeatGoalLit) :
    Except String (VerifiedTetHeatGoal V) := do
  checkVector s!"{nm}.weight" g.weight V.E.M.n
  checkVector s!"{nm}: lo, hi" #[g.lo, g.hi] 2
  let W := g.weight.map RatLit.toRat
  let w := fun k => W.getD k 0
  let lo := g.lo.toRat
  let hi := g.hi.toRat
  let a := g.first
  let b := g.last
  if hm : a ≤ b ∧ 0 < b ∧ b ≤ V.E.N then
    let gain := V.E.gain w
    let q := Par.tab (b + 1) (V.E.quant w)
    let good (i x : Nat) := HyperTet.Evo.goalOk gain (V.e.getD i 0) (V.E.quant w x) lo hi
    if h : (∀ i < b, a ≤ i → good (i + 1) i = true ∧ good (i + 1) (i + 1) = true) ∧
        good b b = true then
      return ⟨w, a, b, lo, hi, hm, fun i h1 h2 => h.1 i h2 h1, h.2⟩
    else
      -- The smallest range, for the message.
      let mut low := q.get b
      let mut up := low
      for i in [min a (b - 1):b] do
        let r := plateSqrtUp (gain * V.e.getD (i + 1) 0)
        for x in if a = b then [b] else [i, i + 1] do
          low := min low (q.get x - r)
          up := max up (q.get x + r)
      throw s!"{nm}: the range may be too narrow: the smallest that can be proved is about \
        [{showDec low 9}, {showDecUp up 9}]"
  else
    throw s!"{nm}: need first ≤ last, with last from 1 to {V.E.N} (the last index of times)"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreTetHeatError

open Englib.Run Englib.Cert

/-- Checks `tet-heat-error` certificates. -/
def checkTetHeatError : KindCheck := .json fun j => do
  let lit ← (fromJson? (α := TetHeatLit) j)
  let V ← verifyTetHeat lit
  let gs := lit.goals.getD #[]
  let mut goal := ""
  for g in gs, i in [0:gs.size] do
    let G ← verifyTetHeatGoal V s!"goals[{i}]" g
    let t0 := showDec (V.E.tm G.first) 9
    let t1 := showDec (V.E.tm G.last) 9
    let period := if G.first = G.last then s!"at time {t1}" else
      s!"at every time from {t0} to {t1}"
    goal := goal ++ s!"; {period}, quantity {i} lies in [{showDec G.lo 9}, {showDecUp G.hi 9}]"
  pure ("error-bounded",
    s!"  (at every time after 0 up to {showDec (V.E.tm V.E.N) 9}, the error of every solution in \
      stored heat, Σ ∫ m (u − u_h)², is at most {showDecUp V.tol 9}², on {V.E.M.n} tetrahedra and \
      with {V.E.N} time steps{goal}; ",
    ["the equation m ∂u/∂t − div (a ∇u) + c u = f, its constants, its load, its fixed values, its \
        inflows, its exchange with the surroundings and its state at time 0 are the right model",
      "the solid made of the tetrahedra has the right shape (the checker proves that they do \
        not overlap and that no two surface faces lie on each other, but not that they match the \
        drawing of the part)",
      "the true solution has a slope of finite energy, solves the model in the weak sense, and \
        is continuous in time and space after time 0, with its rate of change inside each step",
      "the bound is on an integral over the solid, not on the error at each point; a goal is a \
        weighted average, never the value at one point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tet-heat-error", check := checkTetHeatError }]

end Englib.Cert.Kinds.CoreTetHeatError
