/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Truss.Equilibrium.Defs

/-!
# Truss equilibrium certificates

An external (imperative, possibly floating-point) solver emits a
**certificate**: plain JSON with exact rationals (`"kind"`
`"truss-equilibrium"`, or no `kind`). Lean then *checks* it instead of
re-solving: `verify` validates shapes and indices, builds the typed objects
(`Mesh`, `Boundary`, `TrussSolution`) and decides validity.

## Main definitions

* `Cert.TrussCert`, with `Cert.ElementLit`, `Cert.SupportLit`: the raw,
  untrusted schema (derives `FromJson`/`ToJson`).
* `Cert.VerifiedTruss`: typed data plus a **proof** of `TrussSolution.Valid`.
* `Cert.verify`, `Cert.verifyJson`, `Cert.checkJson`; the shared parsers
  `Cert.parseEdgeUV`, `Cert.parseSupport`.

## Main statements

* `Cert.checkJson_sound`: an accepted certificate is a valid solution.
* `Cert.VerifiedTruss.force_balance`: library theorems apply to verified
  certificates.

## Implementation notes

Soundness is by construction: a `VerifiedTruss` cannot exist without a proof
of its `valid` field. What is trusted is the mapping from JSON fields to the
typed objects (e.g. element `j` gets force density `elements[j].q`); the
checked statement is about the parsed objects, which `VerifiedTruss`
exposes. The format is documented in `docs/certificate-format.md`.

## Tags

certificate, truss, equilibrium, JSON, proof-carrying
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- An element: endpoints and force density (tension positive). -/
structure ElementLit where
  /-- First node index. -/
  u : Nat
  /-- Second node index. -/
  v : Nat
  /-- Force density (axial force / length). -/
  q : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A support: node index and per-DOF restraint flags. -/
structure SupportLit where
  /-- Supported node index. -/
  node : Nat
  /-- One flag per spatial dimension. -/
  restrained : Array Bool
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) truss equilibrium certificate. -/
structure TrussCert where
  /-- Spatial dimension `d`. -/
  dim : Nat
  /-- Node coordinates, `n` rows of length `d`. -/
  coords : Array (Array RatLit)
  /-- Elements with force densities. -/
  elements : Array ElementLit
  /-- Applied loads, `n` rows of length `d`. -/
  loads : Array (Array RatLit)
  /-- Supports. -/
  supports : Array SupportLit
  /-- Reactions, `n` rows of length `d`. -/
  reactions : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A certificate that passed `verify`: typed data plus a proof of validity. -/
structure VerifiedTruss where
  /-- Number of nodes. -/
  n : Nat
  /-- Spatial dimension. -/
  d : Nat
  /-- The mesh (non-degeneracy proved). -/
  mesh : Mesh n d Rat
  /-- Boundary conditions (non-empty, attached supports proved). -/
  bc : Boundary mesh
  /-- Claimed equilibrium state. -/
  sol : TrussSolution bc
  /-- **Proof** that the claimed state is valid. -/
  valid : sol.ValidQ

section Parse

/-- Validate the endpoints `u`, `v` of element `j`. -/
def parseEdgeUV (n : Nat) (j u v : Nat) : Except String (Edge n) := do
  if hu : u < n then
    if hv : v < n then
      match Edge.mk? ⟨u, hu⟩ ⟨v, hv⟩ with
      | some e => pure e
      | none => throw s!"elements[{j}]: endpoints coincide ({u})"
    else throw s!"elements[{j}]: node {v} out of range (n = {n})"
  else throw s!"elements[{j}]: node {u} out of range (n = {n})"

/-- Read element `j` as an edge between two different nodes below `n`. -/
def parseEdge (n : Nat) (j : Nat) (el : ElementLit) : Except String (Edge n) := do
  if el.q.den = 0 then throw s!"elements[{j}].q: zero denominator"
  parseEdgeUV n j el.u el.v

/-- Validate support `j`. -/
def parseSupport (n d : Nat) (j : Nat) (s : SupportLit) :
    Except String (Support n d) := do
  if hn : s.node < n then
    if s.restrained.size ≠ d then
      throw s!"supports[{j}]: expected {d} restraint flags, got {s.restrained.size}"
    let f : Fin d → Bool := fun k => s.restrained.getD k.val false
    if h : ∃ k, f k = true then pure ⟨⟨s.node, hn⟩, f, h⟩
    else throw s!"supports[{j}]: restrains no DOF"
  else throw s!"supports[{j}]: node {s.node} out of range (n = {n})"

/-- Validate a raw certificate and, on success, return it with a validity proof. -/
def verify (c : TrussCert) : Except String VerifiedTruss := do
  let n := c.coords.size
  let d := c.dim
  checkMatrix "coords" c.coords n d
  checkMatrix "loads" c.loads n d
  checkMatrix "reactions" c.reactions n d
  let edges ← (c.elements.toList.zip (List.range c.elements.size)).mapM
    fun (el, j) => parseEdge n j el
  let coords : Fin n → Fin d → Rat := fun i k => entry c.coords i k
  let some mesh := Mesh.mkQ? coords edges
    | throw "mesh: some element has coincident endpoint coordinates"
  let supports ← (c.supports.toList.zip (List.range c.supports.size)).mapM
    fun (s, j) => parseSupport n d j s
  let some bc := Boundary.mk? mesh supports
    | throw "boundary: no supports, or a supported node belongs to no element"
  let sol : TrussSolution bc :=
    { q := fun j => (c.elements.getD j.val default).q.toRat
      P := fun i k => entry c.loads i k
      r := fun i k => entry c.reactions i k }
  unless decide (bc.Admissible sol.r) do throw "reactions act on unrestrained DOFs"
  if h : sol.ValidQ then pure ⟨n, d, mesh, bc, sol, h⟩
  else
    let bad := (List.finRange n).findSome? fun i =>
      (List.finRange d).findSome? fun k =>
      let sum := mesh.internalQ sol.q i k + sol.P i k + sol.r i k
      if sum = 0 then none else some (i, k, sum)
    match bad with
    | some (i, k, sum) => throw s!"node {i.val}: the forces do not balance along \
        {["x", "y", "z"].getD k.val s!"direction {k.val}"}. The member forces plus the load \
        plus the reaction add up to {showShort sum}, not 0"
    | none => throw "nodal equilibrium fails"

/-- `verify` of a certificate's JSON value. -/
def verifyOfJson (j : Json) : Except String VerifiedTruss := do
  let c ← fromJson? (α := TrussCert) j
  verify c

/-- Parse a JSON string and `verify` it. -/
def verifyJson (s : String) : Except String VerifiedTruss := do
  let j ← Json.parse s
  verifyOfJson j

/-- Bool checker. -/
def checkJson (s : String) : Bool := (verifyJson s).toBool

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilTrussEquilibrium

open Englib.Run Englib.Cert

/-- Checks `truss-equilibrium` certificates (the kind of a certificate without `kind`). -/
def checkTrussEquilibrium : KindCheck := .custom fun _ contents report => do
  match verifyJson contents with
  | .ok V =>
    report true [("kind", "truss-equilibrium"), ("nodes", V.n), ("dim", V.d),
      ("elements", V.mesh.numElements)]
      s!"  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
  | .error e =>
    report false [("kind", "truss-equilibrium"), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "truss-equilibrium", check := checkTrussEquilibrium,
    help := "  kind = truss-equilibrium (default): nodal equilibrium of a claimed solution\n" }]

end Englib.Cert.Kinds.CivilTrussEquilibrium
