/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.HInfinity
public import Englib.Control.HInfinity.Continuous.Defs

/-!
# Continuous-time bounded-real certificates (JSON)

A `ctlti-bounded-real` certificate claims that the energy gain from `w` to `z` of
`ẋ = A x + B w`, `z = C x + D w` is at most `γ`, with the witness of
`Englib.Control.HInfinity.Continuous`. The JSON fields are those of `dlti-bounded-real`
(`Cert.BoundedRealLit`), with `M` the continuous bounded-real matrix
`[[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]`.

## Main definitions

* `Cert.VerifiedCTBoundedReal`, `Cert.verifyCTBoundedReal`, `Cert.verifyCTBoundedRealJson`.

## Main statements

* `Cert.VerifiedCTBoundedReal.gain_le`: over `ℝ`, from rest and for a continuous disturbance,
  `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²`.

## Tags

certificate, H-infinity, bounded-real lemma, energy gain, continuous time, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A verified continuous-time bounded-real certificate: system, witness, validity proof. -/
structure VerifiedCTBoundedReal where
  /-- Number of states. -/
  n : Nat
  /-- Number of disturbance inputs. -/
  m : Nat
  /-- Number of performance outputs. -/
  p : Nat
  /-- The system. -/
  G : DLTIQ n m p
  /-- The witness. -/
  cert : BoundedRealCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.CTValid G

section Parse

/-- Validate a raw continuous-time bounded-real certificate. -/
def verifyCTBoundedReal (c : BoundedRealLit) : Except String VerifiedCTBoundedReal := do
  unless c.kind = "ctlti-bounded-real" do
    throw s!"kind: expected \"ctlti-bounded-real\", got \"{c.kind}\""
  let n := c.A.size
  needSome "A" "state" n
  let m := (c.B.getD 0 #[]).size
  let p := c.C.size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C p n
  checkMatrix "D" c.D p m
  checkMatrix "P" c.P n n
  checkMatrix "L0" c.L0 n n
  checkVector "D0" c.D0 n
  checkMatrix "LM" c.LM (n + m) (n + m)
  checkVector "DM" c.DM (n + m)
  if c.gamma2.den = 0 then throw "gamma2: zero denominator"
  let mat {r s : Nat} (a : Array (Array RatLit)) : Fin r → Fin s → Rat :=
    fun i j => entry a i j
  -- the bounded-real matrix lists the states first, then the inputs
  let idx : Fin n ⊕ Fin m → Nat := Sum.elim (·.val) (n + ·.val)
  let G : DLTIQ n m p := ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩
  let cert : BoundedRealCertQ n m :=
    { P := mat c.P, gamma2 := c.gamma2.toRat, L₀ := mat c.L0,
      D₀ := fun i => vecEntry c.D0 i, L := fun i j => entry c.LM (idx i) (idx j),
      D := fun i => vecEntry c.DM (idx i) }
  -- specific diagnostics first
  unless decide (0 ≤ cert.gamma2) do throw "gamma2 must be ≥ 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₀ i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.range (n + m)).find? (fun i => decide ((vecEntry c.DM i) < 0)) then
    throw s!"DM[{i}] is negative"
  unless decide (MatQ.Same cert.P (MatQ.ldl cert.L₀ cert.D₀)) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  unless decide (MatQ.Same (BoundedRealCertQ.ctBrMatrix G cert.P cert.gamma2)
      (MatQ.ldl cert.L cert.D)) do
    throw "the continuous bounded-real matrix of P and gamma2 ≠ LM·diag(DM)·LMᵀ (P does \
      not prove this gain for this system)"
  if h : cert.CTValid G then pure ⟨n, m, p, G, cert, h⟩
  else throw "certificate invalid"

/-- `verifyCTBoundedReal` of a certificate's JSON value. -/
def verifyCTBoundedRealOfJson (j : Json) : Except String VerifiedCTBoundedReal := do
  let c ← fromJson? (α := BoundedRealLit) j
  verifyCTBoundedReal c

/-- Parse a JSON string and `verifyCTBoundedReal` it. -/
def verifyCTBoundedRealJson (s : String) : Except String VerifiedCTBoundedReal := do
  let j ← Json.parse s
  verifyCTBoundedRealOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlHInfinityContinuous

open Englib.Run Englib.Cert

/-- Checks `ctlti-bounded-real` certificates. -/
def checkCtltiBoundedReal : KindCheck := .custom fun kind contents report => do
  match verifyCTBoundedRealJson contents with
  | .ok V =>
    let g2 := V.cert.gamma2
    let gamma := Float.sqrt (Float.ofInt g2.num / Float.ofNat g2.den)
    report true [("kind", kind), ("verdict", "gain-bounded"), ("states", V.n),
      ("inputs", V.m), ("outputs", V.p), ("gamma2", toString g2),
      ("gammaApprox", toJson gamma)]
      (s!"  (energy gain from w to z at most gamma, gamma^2 = {g2} (gamma ≈ {gamma}): " ++
        s!"from rest, integral of |z|^2 ≤ gamma^2 integral of |w|^2 for every " ++
        s!"continuous disturbance; states = {V.n}, inputs = {V.m}, outputs = {V.p})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ctlti-bounded-real", check := checkCtltiBoundedReal,
    help :=
      "  kind = ctlti-bounded-real: energy gain (H-infinity) of dx/dt = A x + B w,\n" ++
      "                          z = C x + D w is at most gamma (bounded-real lemma)\n" }]

end Englib.Cert.Kinds.ControlHInfinityContinuous
