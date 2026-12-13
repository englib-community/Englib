/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Stability: ranking function

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Stability: ranking function -/

/-- Countdown reaches 0 within `x` steps. -/
example (x : ℕ) : ∃ k ≤ x, (fun y : ℕ => y - 1)^[k] x ∈ ({0} : Set ℕ) :=
  reaches_of_rank id {0} (fun y hy => by simp at hy; simp; omega) x

/-! ## Civil: a 3-bar triangular truss

```
        2 (1,1)
       / \
      /   \
 0 (0,0)───1 (2,0)
  pinned    roller (y)
```
Load `(0, -4)` at node 2. Exact solution: `q = (-2, -2, 1)`, reactions
`(0, 2)` at nodes 0 and 1. Integers keep `decide` fast in the kernel.
-/

/-- The truss geometry. -/
def triMesh : Mesh 3 2 ℤ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]]
    [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩]

/-- Pinned at node 0, vertical roller at node 1. -/
def triBC : Boundary triMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- The claimed equilibrium state. -/
def triSol : TrussSolution triBC where
  q := ![-2, -2, 1]
  P := ![0, 0, ![0, -4]]
  r := ![![0, 2], ![0, 2], 0]

/-- Kernel-checked validity. -/
theorem triSol_valid : triSol.Valid := by decide +kernel

/-- Hence global force balance (from the general theorem). -/
example : ∑ i, (triSol.P i + triSol.r i) = 0 := triSol_valid.1.force_balance

/-- Maxwell count: `m + r = 3 + 3 ≥ 2·3`. -/
example : triBC.MaxwellCount := by decide +kernel

/-- A wrong solution is rejected. -/
example : ¬ ({ triSol with q := ![-2, -2, 2] } : TrussSolution triBC).Valid := by decide +kernel

/-! ## Equilibrium matrix, virtual work, Maxwell's rule -/

/-- The validated solution solves the linear system `[A | E] (q, r) = −P`. -/
example : (triBC.staticsMatrix).mulVec (Sum.elim triSol.q (triBC.restrict triSol.r)) =
    fun p => -triSol.P p.1 p.2 :=
  triSol_valid.staticsMatrix_mulVec

/-- External work equals internal work for every virtual displacement `u`. -/
example (u : Fin 3 → Fin 2 → ℤ) :
    ∑ i, ∑ k, (triSol.P i k + triSol.r i k) * u i k =
      ∑ j, triSol.q j * triMesh.elongation u (triMesh.elem j) :=
  triSol_valid.1.external_work u

/-- A unit square of four bars (no diagonal), over `ℚ`. -/
def sqMesh : Mesh 4 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    [⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 3, by decide⟩, ⟨3, 0, by decide⟩]
    (by decide +kernel)

/-- Pinned at node 0, vertical roller at node 1: `r = 3`. -/
def sqBC : Boundary sqMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- `m + r = 4 + 3 < 2 · 4`, so by Maxwell's rule (proved necessary) some load
cannot be carried: the square is a mechanism. -/
example : ∃ P, ∀ q r, ¬ (sqMesh.Equilibrium q P r ∧ sqBC.Admissible r) :=
  sqBC.exists_unbalanced_load (by decide +kernel)

/-! ## Certificates (JSON, exact rationals) -/

/-- Same truss, unscaled load `(0, -2)`, so `q₃ = 1/2`. -/
def goodCert : String := "{
  \"dim\": 2,
  \"coords\": [[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
               [{\"num\":2,\"den\":1},{\"num\":0,\"den\":1}],
               [{\"num\":1,\"den\":1},{\"num\":1,\"den\":1}]],
  \"elements\": [{\"u\":0,\"v\":2,\"q\":{\"num\":-1,\"den\":1}},
                 {\"u\":1,\"v\":2,\"q\":{\"num\":-1,\"den\":1}},
                 {\"u\":0,\"v\":1,\"q\":{\"num\":1,\"den\":2}}],
  \"loads\": [[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
              [{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
              [{\"num\":0,\"den\":1},{\"num\":-2,\"den\":1}]],
  \"supports\": [{\"node\":0,\"restrained\":[true,true]},
                 {\"node\":1,\"restrained\":[false,true]}],
  \"reactions\": [[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],
                  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],
                  [{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]]
}"

#guard Cert.checkJson goodCert

/-- Wrong force density on the bottom chord. -/
def badCert : String := goodCert.replace "\"num\":1,\"den\":2" "\"num\":1,\"den\":3"

#guard !Cert.checkJson badCert
-- The refusal names the node and the direction that do not balance.
#guard match Cert.verifyJson badCert with
  | .error e => e.startsWith "node " && (e.splitOn "do not balance along").length == 2
  | .ok _ => false

-- A reaction on an unrestrained DOF (horizontal at the roller) is rejected.
#guard !Cert.checkJson (goodCert.replace
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\n                  [{\"num\":0,\"den\":1}"
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\n                  [{\"num\":5,\"den\":1}")

/-! ## Stability and mechanism certificates -/

/-- The four-bar square pinned at both bottom nodes: `m + r = 8 = 2 n`, so
Maxwell's count holds, yet the top can sway. -/
def sq2BC : Boundary sqMesh where
  supports := [Support.pinned 0 (by decide), Support.pinned 1 (by decide)]
  nonempty := by simp
  attached := by decide

example : sq2BC.MaxwellCount := by decide +kernel

/-- The sway mode, kernel-checked to be a mechanism. -/
def sway : Fin 4 → Fin 2 → ℚ := ![0, 0, ![1, 0], ![1, 0]]

theorem sway_isMechanism : sq2BC.IsMechanism sway := by decide +kernel

/-- Hence the square cannot carry every load, although the count holds. -/
example : ¬ sq2BC.LoadCarrying :=
  sq2BC.not_loadCarrying_of_mechanism sway_isMechanism (by decide +kernel)

/-- Stability certificate for the triangle (right inverse, from Python). -/
def triStability : String :=
  "{\"kind\":\"truss-stability\",\"dim\":2,\"coords\":[[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":1" ++
  "},{\"num\":0,\"den\":1}],[{\"num\":1,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]],\"elements\":[{\"u\":0,\"v\":2},{\"u\":1,\"v\":2" ++
  "},{\"u\":0,\"v\":1}],\"supports\":[{\"node\":0,\"restrained\":[true,true]" ++
  "},{\"node\":1,\"restrained\":[false,true]}],\"rightInverse\":[[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":-1,\"den\":2},{\"num\":-1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":2},{\"num\":-1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":-1,\"den\":2},{\"num\":0,\"den\":1" ++
  "},{\"num\":-1,\"den\":4},{\"num\":1,\"den\":4}],[{\"num\":1,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":2},{\"num\":1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1" ++
  "},{\"num\":-1,\"den\":2},{\"num\":1,\"den\":2}]]}"

#guard (Cert.verifyStabilityJson triStability matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- A perturbed inverse is rejected.
#guard (Cert.verifyStabilityJson (triStability.replace "[[{\"num\":0" "[[{\"num\":1")
  matches .error _)

-- Both or neither certificate field: rejected.
#guard (Cert.verifyStabilityJson (triStability.replace "\"rightInverse\"" "\"other\"")
  matches .error _)

/-! ## Assembly sequences (Henneberg construction from the ground) -/

/-- The square with a diagonal `0–2`: `m + r = 5 + 3 = 2 · 4`. -/
def sqdMesh : Mesh 4 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    [⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 3, by decide⟩, ⟨3, 0, by decide⟩,
      ⟨0, 2, by decide⟩]
    (by decide +kernel)

def sqdBC : Boundary sqdMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- Node 0 by its pin, node 1 by the roller and the bottom bar, node 2 by the
right bar and the diagonal, node 3 by the top and left bars. -/
def sqdAssembly : sqdMesh.Assembly where
  rank := ![0, 1, 2, 3]
  cons := ![![.inr 0, .inr 1], ![.inr 1, .inl ⟨0, by decide⟩],
    ![.inl ⟨1, by decide⟩, .inl ⟨4, by decide⟩], ![.inl ⟨2, by decide⟩, .inl ⟨3, by decide⟩]]
  inv := ![1, !![0, 1; 1, 0], !![-1, 1; 1, 0], !![-1, 0; 0, -1]]

theorem sqdAssembly_valid : sqdAssembly.Valid sqdBC.Restrained := by decide +kernel

/-- Kernel-checked: the braced square is statically determinate. -/
example : sqdBC.Determinate :=
  sqdBC.determinate_of_loadCarrying_of_count (Boundary.loadCarrying_of_assembly sqdAssembly_valid)
    (by decide +kernel)

/-- The triangle without its right inverse. -/
def triBare : String := (triStability.splitOn ",\"rightInverse\"").head!

/-- An assembly sequence for the triangle (one step per node). -/
def triSteps : String :=
  ",\"assembly\":[{\"node\":0,\"constraints\":[{\"direction\":0},{\"direction\":1}]}," ++
    "{\"node\":1,\"constraints\":[{\"direction\":1},{\"element\":2}]}," ++
    "{\"node\":2,\"constraints\":[{\"element\":0},{\"element\":1}]}]"

/-- The same truss certified by an assembly sequence instead of a right inverse. -/
def triAssembly : String := triBare ++ triSteps ++ "}"

#guard (Cert.verifyStabilityJson triAssembly matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- Placing the apex before node 1 uses a member to a later node: rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "{\"node\":1," "{\"node\":9,"
  |>.replace "{\"node\":2," "{\"node\":1," |>.replace "{\"node\":9," "{\"node\":2,")
  matches .error _)

-- Node 1 has no horizontal restraint: rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "[{\"direction\":1},{\"element\":2}]"
  "[{\"direction\":0},{\"element\":2}]") matches .error _)

-- Dependent constraints (the bottom bar is horizontal, like direction 0): rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "[{\"direction\":0},{\"direction\":1}]"
  "[{\"direction\":0},{\"element\":2}]") matches .error _)

/-- The same sequence relative to a rigid base: the base directions (node 0
both ways, node 1 vertically) play the role of the supports during assembly;
the supports must then stop the three rigid motions. -/
def triRigid : String :=
  triBare ++ triSteps ++
    ",\"base\":[{\"node\":0,\"direction\":0},{\"node\":0,\"direction\":1}," ++
    "{\"node\":1,\"direction\":1}]}"

#guard (Cert.verifyStabilityJson triRigid matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- Horizontal instead of vertical roller at node 1: the truss can rotate about
-- the pin, the supports do not stop every rigid motion, rejected.
#guard (Cert.verifyStabilityJson (triRigid.replace "\"restrained\":[false,true]"
  "\"restrained\":[true,false]") matches .error _)

-- Too few base directions: rejected.
#guard (Cert.verifyStabilityJson (triRigid.replace ",{\"node\":1,\"direction\":1}" "")
  matches .error _)

-- Unknown kinds are not confused with equilibrium certificates.
#guard Cert.certKind triStability == .ok "truss-stability"
#guard Cert.certKind goodCert == .ok "truss-equilibrium"

/-! ## Truss design: member strength and Euler buckling -/

/-- The triangle over `ℚ`, load `(0, −2)` at the apex. -/
def triMeshQ : Mesh 3 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]]
    [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩]

def triBCQ : Boundary triMeshQ where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

def triSolQ : TrussSolution triBCQ where
  q := ![-1, -1, 1/2]
  P := ![0, 0, ![0, -2]]
  r := ![![0, 1], ![0, 1], 0]

/-- Every member: `A = 1`, `σ_allow = σ_y = 10`, `E = 100`, `I = 1`. -/
def triProps : Fin triMeshQ.numElements → MemberProps ℚ := fun _ => ⟨1, 10, 10, 100, 1⟩

theorem triSolQ_valid : triSolQ.Valid := by decide +kernel

/-- Kernel-checked design check with buckling factor `γ = 2`. -/
theorem triDesign_ok : triSolQ.DesignOK .eulerV1 triProps ⟨2, 1, 9869 / 1000⟩ := by
  decide +kernel

/-- The same design under Johnson's parabola. -/
example : triSolQ.DesignOK .johnsonV1 triProps ⟨2, 1, 9869 / 1000⟩ := by decide +kernel

/-- `9.869` is a certified lower bound of `π²`; `9.87` is not. -/
example : (9869 / 1000 : ℚ) ≤ piSqCertified := by decide +kernel
example : ¬ (9870 / 1000 : ℚ) ≤ piSqCertified := by decide +kernel

/-- Member 0 of the triangle (the left rafter, in compression). -/
def rafter : Fin triMeshQ.numElements := ⟨0, by decide⟩

/-- Hence, over `ℝ`, the compressed member 0 (`N = −√2`) is below its Euler
load divided by `γ`. -/
example : |((triSolQ.q rafter : ℚ) : ℝ) * Real.sqrt (triMeshQ.sqLength (triMeshQ.elem rafter))| ≤
    BucklingLaw.eulerV1.capacity (triProps rafter) ⟨2, 1, 9869 / 1000⟩
      (triMeshQ.sqLength (triMeshQ.elem rafter)) :=
  triDesign_ok.buckling (piSqCertified_le (by decide +kernel)) rafter (by decide)

/-- The same design as a JSON certificate. -/
def triDesignJson : String :=
  (goodCert.replace "{\n  \"dim\"" "{\"kind\":\"truss-design\",\n  \"dim\"").replace
    "\n}" (",\"members\":[" ++ triMember ++ "," ++ triMember ++ "," ++ triMember ++ "]," ++
      "\"strengthLaw\":{\"name\":\"allowable-stress\",\"version\":1}," ++
      "\"bucklingLaw\":{\"name\":\"euler\",\"version\":1}," ++
      "\"effectiveLengthFactor\":{\"num\":1,\"den\":1}," ++
      "\"piSqLower\":{\"num\":9869,\"den\":1000}," ++
      "\"bucklingFactor\":{\"num\":2,\"den\":1}}")
where
  triMember : String :=
    "{\"area\":{\"num\":1,\"den\":1},\"allowableStress\":{\"num\":10,\"den\":1}," ++
    "\"yieldStress\":{\"num\":10,\"den\":1}," ++
    "\"youngModulus\":{\"num\":100,\"den\":1},\"secondMoment\":{\"num\":1,\"den\":1}}"

#guard (Cert.verifyDesignJson triDesignJson).toBool
#guard Cert.certKind triDesignJson == .ok "truss-design"
-- Allowable stress 1/10: the members are overstressed.
#guard (Cert.verifyDesignJson (triDesignJson.replace
  "\"allowableStress\":{\"num\":10,\"den\":1}" "\"allowableStress\":{\"num\":1,\"den\":10}")
  matches .error "members[0]: strength check fails (axial force exceeds area × allowableStress)")
-- A buckling factor of 10000 makes the compressed members fail.
#guard (Cert.verifyDesignJson (triDesignJson.replace "\"bucklingFactor\":{\"num\":2,"
  "\"bucklingFactor\":{\"num\":10000,") matches .error "members[0]: buckling check \
    fails (law euler version 1: above its capacity or outside its range)")
-- A law must be named with a known version; `π²` must be bounded from below.
#guard !(Cert.verifyDesignJson (triDesignJson.replace "\"euler\",\"version\":1"
  "\"euler\",\"version\":2")).toBool
#guard (Cert.verifyDesignJson (triDesignJson.replace "\"euler\"" "\"johnson-parabola\"")).toBool
#guard (Cert.verifyDesignJson (triDesignJson.replace "9869,\"den\":1000" "987,\"den\":100")
  matches .error "piSqLower is not a certified lower bound of π²")

end Englib.Tests
