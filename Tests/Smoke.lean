/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Smoke / regression tests

Everything here is checked when `Tests` is built (`lake build Tests` or
`lake test`): `decide +kernel` goals are checked by the kernel, and `#guard` fails
the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Units -/

/-- Hooke's law with exact integers: 2 N/m × 3 m = 6 N. -/
example : (hooke (⟨2⟩ : Stiffness Int) (⟨3⟩ : Length Int)).val = 6 := rfl

example : Dim.force ≠ Dim.length := by decide

/-- Adding a length to a force is rejected by the elaborator. -/
example : True := by
  fail_if_success
    have := (⟨1⟩ : Length Int) + (⟨1⟩ : Force Int)
  trivial

/-! ## Graph connectivity (Bool checker → Prop via soundness) -/

/-- A triangle on 3 vertices. -/
def tri : FinGraph 3 :=
  ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩

example : tri.Connected :=
  tri.connected_of_connectedFrom (tri.connectedFromB_sound 0 (by decide))

/-- Two disjoint vertices are *not* reported connected. -/
example : (⟨[]⟩ : FinGraph 2).connectedFromB 0 = false := by decide

/-- Connectivity is decidable, in both directions. -/
example : tri.Connected := by decide +kernel
example : ¬ (⟨[]⟩ : FinGraph 2).Connected := by decide +kernel
example : (⟨[]⟩ : FinGraph 0).Connected := by decide +kernel

/-! ## Control: discrete LTI -/

/-- Discretised double integrator (unit step) over `ℤ`. -/
def dblInt : DLTI ℤ 2 1 1 where
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := !![1, 0]
  D := 0

/-- Unforced: from `(0, 1)` the position grows by 1 per step. -/
example : dblInt.traj ![0, 1] 0 3 = ![3, 1] := by decide +kernel

/-- The closed form `A^k x₀` matches the simulated free response. -/
example : dblInt.traj ![0, 1] 0 3 = (dblInt.A ^ 3).mulVec ![0, 1] :=
  dblInt.traj_zero_input _ _

/-- Series connection: types force the inner dimension to match (1 = 1 here). -/
example : StateSpace ℤ (Fin 2 ⊕ Fin 2) (Fin 1) (Fin 1) := StateSpace.series dblInt dblInt

/-- Output feedback `u = -y + v` around the double integrator. -/
example : (dblInt.outputFeedback !![-1]).A = !![1, 1; -1, 1] := by decide +kernel

/-- A plant whose output also reads the input directly: `y = x₀ + u` (`D = 1`). -/
def dblIntD : DLTI ℤ 2 1 1 := { dblInt with D := !![1] }

/-- With `u = 2 y + v`, the loop equation `y = x₀ + 2 y + v` gives `y = -x₀ - v`: the inverse
of `1 - D K = -1` is `M = -1`. -/
example : (1 - dblIntD.D * !![2]) * !![-1] = 1 := by decide +kernel

/-- The closed loop: output `y = -x₀ - v`, and the plant gets `u = -2 x₀ - v`. -/
example : let L := dblIntD.outputFeedbackWith !![2] !![-1]
    L.A = !![1, 1; -2, 1] ∧ L.B = !![0; -1] ∧ L.C = !![-1, 0] ∧ L.D = !![-1] := by
  decide +kernel

open Matrix in
/-- The closed loop solves the loop equation (by `outputFeedbackWith_output`). -/
example (x : Fin 2 → ℤ) (v : Fin 1 → ℤ) :
    (dblIntD.outputFeedbackWith !![2] !![-1]).output x v =
      dblIntD.output x (!![2] *ᵥ (dblIntD.outputFeedbackWith !![2] !![-1]).output x v + v) :=
  StateSpace.outputFeedbackWith_output _ _ _ (by decide +kernel) x v

/-- A controller with a running sum `z` that also passes its input through, times 2:
`z ← z + y`, output `z + 2 y` (`D = 2`). -/
def sumCtl : DLTI ℤ 1 1 1 := { A := !![1], B := !![1], C := !![1], D := !![2] }

/-- The cart `dblIntD` and `sumCtl` in a loop, `u = (controller output) + v`: the loop equation
`u = z + 2 (p + u) + v` gives `u = -2 p - z - v`, since `1 - D₂ D₁ = -1` has inverse `N = -1`.
So the cart's output is `-p - z - v`, its speed gains `-2 p - z - v`, and `z` becomes `-p - v`. -/
example : (1 - sumCtl.D * dblIntD.D) * !![-1] = 1 := by decide +kernel

example : let L := StateSpace.feedback dblIntD sumCtl !![-1]
    L.A = Matrix.fromBlocks !![1, 1; -2, 1] !![0; -1] !![-1, 0] !![0] ∧
      L.B = Matrix.fromRows !![0; -1] !![-1] ∧ L.C = Matrix.fromCols !![-1, 0] !![-1] ∧
      L.D = !![-1] := by
  decide +kernel

/-- The loop input solves the loop equation (by `feedback_loop`). -/
example (p : Fin 2 → ℤ) (z v : Fin 1 → ℤ) :
    StateSpace.feedbackInput dblIntD sumCtl !![-1] p z v =
      sumCtl.output z (dblIntD.output p (StateSpace.feedbackInput dblIntD sumCtl !![-1] p z v))
        + v :=
  StateSpace.feedback_loop _ _ _ (by decide +kernel) p z v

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


/-! ## Lyapunov certificates (discrete-time LTI) -/

open StateSpace in
/-- Closed loop of the sampled double integrator with `K = (1/4, 7/8)`. -/
def diA : Matrix (Fin 2) (Fin 2) ℚ := !![(7/8 : ℚ), (9/16 : ℚ); (-1/4 : ℚ), (1/8 : ℚ)]

open StateSpace in
/-- Its Lyapunov certificate (produced by `examples/python/lyapunov.py`). -/
def diCert : LyapunovCert (Fin 2) ℚ where
  P := !![(281/108 : ℚ), (85/72 : ℚ); (85/72 : ℚ), (97/48 : ℚ)]
  eps := (1/2 : ℚ)
  rho := (1781/1997 : ℚ)
  L₁ := !![(1 : ℚ), (0 : ℚ); (255/454 : ℚ), (1 : ℚ)]
  D₁ := ![(227/108 : ℚ), (4673/5448 : ℚ)]
  L₂ := !![(1 : ℚ), (0 : ℚ); (-51/287 : ℚ), (1 : ℚ)]
  D₂ := ![(1435/1997 : ℚ), (869717/1146278 : ℚ)]

/-- Kernel-checked validity. -/
theorem diCert_valid : diCert.Valid diA := by decide +kernel

/-- Hence every state of the closed loop converges to zero. -/
example (x : Fin 2 → ℚ) (i : Fin 2) :
    Filter.Tendsto (fun k => ((diA ^ k).mulVec x) i) Filter.atTop (nhds 0) :=
  diCert_valid.tendsto_zero x i

/-- `P⁻¹` for `diCert`: its diagonal gives one bound per state. -/
def diPinv : Matrix (Fin 2) (Fin 2) ℚ := !![(2619/5008 : ℚ), -765/2504; -765/2504, 843/1252]

/-- Kernel check that `diPinv` is the inverse of `P`. -/
theorem diPinv_spec : diCert.P * diPinv = 1 := by decide +kernel

/-- Per-state bound: the position obeys `x² ≤ 0.52 ρᵏ V(x₀)`, tighter than the common
`x² ≤ 2 ρᵏ V(x₀)` from `ε = 1/2`. -/
example (x : Fin 2 → ℚ) (k : ℕ) :
    ((diA ^ k).mulVec x) 0 ^ 2 ≤ 2619/5008 * (diCert.rho ^ k * quadForm diCert.P x) :=
  diCert_valid.sq_le_inv diPinv_spec x k 0

/-- A certificate for a stable system does not certify an unstable one. -/
example : ¬ diCert.Valid !![(11/10 : ℚ), 1/10; 0, 9/10] := by decide +kernel

/-! ## Lyapunov certificates (continuous-time LTI) -/

open StateSpace in
/-- Mass-spring-damper `x'' + x'/2 + x = 0`, state `(x, x')`. -/
def msdA : Matrix (Fin 2) (Fin 2) ℚ := !![(0 : ℚ), 1; -1, -1/2]

open StateSpace in
/-- Its certificate (produced by `examples/python/lyapunov_continuous.py`). -/
def msdCert : CTLyapunovCert (Fin 2) ℚ where
  P := !![(9/4 : ℚ), 1/2; 1/2, 2]
  eps := 1/2
  alpha := 1/17
  L₁ := !![(1 : ℚ), 0; 2/7, 1]
  D₁ := ![7/4, 19/14]
  L₂ := !![(1 : ℚ), 0; -2/25, 1]
  D₂ := ![25/34, 19/25]

/-- Kernel-checked validity over `ℚ`. -/
theorem msdCert_valid : msdCert.Valid msdA := by decide +kernel

/-- Hence every real solution of `ẋ = A x` converges to zero. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x ((msdA.map (Rat.cast : ℚ → ℝ)).mulVec (x t)) t) (i : Fin 2) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  msdCert_valid.map_rat.tendsto_zero hx i

/-- That motion exists from every starting state (it is `exp(t A) x₀`), so the
mass-spring-damper returns to rest from anywhere. -/
example (x₀ : Fin 2 → ℝ) (i : Fin 2) :
    Filter.Tendsto (fun t => ContLTI.freeResponse (msdA.map (Rat.cast : ℚ → ℝ)) x₀ t i)
      Filter.atTop (nhds 0) :=
  msdCert_valid.map_rat.freeResponse_tendsto_zero x₀ i

/-- With `A = 0` nothing moves: the free response stays at its starting state. -/
example (x₀ : Fin 2 → ℝ) (t : ℝ) : ContLTI.freeResponse 0 x₀ t = x₀ := by
  simp [ContLTI.freeResponse]

/-- Per-state bound for the mass-spring-damper: with `P⁻¹ = [[8, −2], [−2, 9]] / 17`, the
position obeys `x(t)² ≤ (8/17) e^{−2αt} V(x(0))`, tighter than `2 e^{−2αt} V(x(0))` from
`ε = 1/2`. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x ((msdA.map (Rat.cast : ℚ → ℝ)).mulVec (x t)) t) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 ^ 2 ≤ (8 / 17 : ℝ) * (Real.exp (-(2 * (msdCert.alpha : ℝ)) * t) *
      quadForm (msdCert.P.map (Rat.cast : ℚ → ℝ)) (x 0)) := by
  have hG : msdCert.P * !![(8/17 : ℚ), -2/17; -2/17, 9/17] = 1 := by decide +kernel
  have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) hG
  simp only [RingHom.map_mul, map_one] at e
  have h := msdCert_valid.map_rat.sq_le_inv e hx ht 0
  convert h using 2
  simp

/-- The certificate does not certify the undamped oscillator. -/
example : ¬ msdCert.Valid !![(0 : ℚ), 1; -1, 0] := by decide +kernel

/-- The JSON checker accepts the same certificate. -/
def msdJson : String :=
  "{\"kind\":\"ctlti-lyapunov\",\"A\":[[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]," ++
  "[{\"num\":-1,\"den\":1},{\"num\":-1,\"den\":2}]],\"P\":[[{\"num\":9,\"den\":4}," ++
  "{\"num\":1,\"den\":2}],[{\"num\":1,\"den\":2},{\"num\":2,\"den\":1}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":2},\"alpha\":{\"num\":1,\"den\":17}," ++
  "\"L1\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":7}," ++
  "{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":7,\"den\":4},{\"num\":19,\"den\":14}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":25}," ++
  "{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":25,\"den\":34},{\"num\":19,\"den\":25}]}"

#guard (Cert.verifyCTLyapunovJson msdJson).toBool
#guard Cert.certKind msdJson == .ok "ctlti-lyapunov"
-- A zero decay rate is rejected.
#guard (Cert.verifyCTLyapunovJson (msdJson.replace "\"alpha\":{\"num\":1,\"den\":17}"
  "\"alpha\":{\"num\":0,\"den\":1}") matches .error "alpha must be > 0")

/-! ## Water distribution networks -/

/-- Reservoir 0 (head 10) feeding junctions 1 and 2 in series. -/
def chainNet : PipeNetwork 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩]⟩
  resistance := ![100, 200]
  resistance_pos := by decide
  reservoir := ![true, false, false]
  reservoirHead := ![10, 0, 0]
  demand := ![0, 1/10, 1/10]

/-- Flows `1/5`, `1/10`; heads `10, 6, 4` (`10 − 100·(1/5)² = 6`). -/
def chainState : chainNet.State := ⟨![1/5, 1/10], ![10, 6, 4]⟩

/-- Kernel-checked: an exact steady state (tolerance `0`). -/
theorem chainState_valid : chainState.Valid 0 := by decide +kernel

/-- Hence the reservoir supplies exactly the total demand. -/
example : ∑ i, chainState.supply i = ∑ i, chainNet.demand i := chainState_valid.total_supply

/-- And the pipes dissipate energy. -/
example : 0 ≤ ∑ i, chainState.head i * (chainState.supply i - chainNet.demand i) :=
  chainState_valid.power_nonneg

/-- The same network as a JSON certificate. -/
def chainJson : String :=
  "{\"kind\":\"pipe-network\",\"pipes\":[{\"u\":0,\"v\":1,\"resistance\":{\"num\":100," ++
  "\"den\":1}},{\"u\":1,\"v\":2,\"resistance\":{\"num\":200,\"den\":1}}]," ++
  "\"reservoirs\":[{\"node\":0,\"head\":{\"num\":10,\"den\":1}}]," ++
  "\"demands\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":10},{\"num\":1,\"den\":10}]," ++
  "\"flows\":[{\"num\":1,\"den\":5},{\"num\":1,\"den\":10}]," ++
  "\"heads\":[{\"num\":10,\"den\":1},{\"num\":6,\"den\":1},{\"num\":4,\"den\":1}]," ++
  "\"tolerance\":{\"num\":0,\"den\":1}}"

#guard (Cert.verifyPipeNetworkJson chainJson).toBool
#guard Cert.certKind chainJson == .ok "pipe-network"
-- A wrong head at junction 2 violates the energy equation of pipe 1.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":4,\"den\":1}"
  "{\"num\":5,\"den\":1}")).toBool
-- A flow that breaks continuity at junction 1 is rejected.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":1,\"den\":5}"
  "{\"num\":1,\"den\":4}")).toBool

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

/-! ## DC power flow -/

/-- Three buses in a triangle, `b = 10` p.u. on every line, limit `1`; slack
bus 0, a load of `1` at bus 1 and a generator of `1/2` at bus 2. -/
def triGrid : DCGrid 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩
  susceptance := ![10, 10, 10]
  susceptance_pos := by decide
  limit := ![1, 1, 1]
  slack := 0
  injection := ![0, -1, 1/2]

/-- Angles `0, −1/20, 0`: flows `1/2, −1/2, 0`. -/
def triFlow : triGrid.State := ⟨![0, -1/20, 0]⟩

theorem triFlow_valid : triFlow.Valid := by decide +kernel
theorem triFlow_secure : triFlow.WithinLimits := by decide +kernel

/-- The slack generator supplies the missing `1/2`. -/
example : triFlow.slackInjection = -∑ i ∈ Finset.univ.erase triGrid.slack, triGrid.injection i :=
  triFlow_valid.slack_balance

/-- Post-contingency angles for the outage of each line. -/
def triPost : Fin triGrid.graph.numEdges → triGrid.State :=
  fun k => ⟨[![0, -3/20, -1/20], ![0, -1/10, 1/20], ![0, -1/20, 0]].getD k.val ![0, 0, 0]⟩

/-- Kernel-checked N−1 security with emergency limits `2`. -/
theorem triGrid_n1 : triGrid.N1Secure triFlow triPost (fun _ => 2) := by decide +kernel

/-- Hence after losing line 0 the other lines carry at most `2`. -/
example : |(triPost ⟨0, by decide⟩).flow ⟨1, by decide⟩| ≤ 2 :=
  triGrid_n1.post_within_limits _ _ (by decide)

/-- Two generators of `1/2` p.u. at buses 0 and 2, equal participation, capacity `2`. -/
def triGens : Fin 2 → DCGrid.Generator 3 ℚ := ![⟨0, 1/2, 1, 2⟩, ⟨2, 1/2, 1, 2⟩]

/-- Angles after the outage of each generator (with redispatch). -/
def triGenPost : Fin 2 → triGrid.State := ![⟨![0, -1/30, 1/30]⟩, ⟨![0, -1/15, -1/30]⟩]

/-- Kernel-checked: every single generator outage is survived. -/
theorem triGrid_genSecure : triGrid.GenSecure triGens triGenPost (fun _ => 2) := by
  decide +kernel

/-- The lost output is exactly replaced. -/
example : ∑ i, DCGrid.redispatch triGens triGrid 0 i = ∑ i, triGrid.injection i :=
  DCGrid.sum_redispatch triGens triGrid 0 (by decide +kernel)

/-- The same flow as a JSON certificate. -/
def triFlowBody : String :=
  "{\"kind\":\"dc-power-flow\",\"lines\":[" ++
  "{\"u\":0,\"v\":1,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":1,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":0,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}]," ++
  "\"slack\":0,\"injections\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":1}," ++
  "{\"num\":1,\"den\":2}],\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20}," ++
  "{\"num\":0,\"den\":1}]"

/-- Closed JSON object. -/
def triFlowJson : String := triFlowBody ++ "}"

#guard (Cert.verifyDCPowerFlowJson triFlowJson).toBool
#guard Cert.certKind triFlowJson == .ok "dc-power-flow"
/-- With all three post-contingency states: N−1 secure. -/
def triFlowN1Json : String :=
  triFlowBody ++
  ",\"emergencyLimits\":[{\"num\":2,\"den\":1},{\"num\":2,\"den\":1},{\"num\":2,\"den\":1}]," ++
  "\"contingencies\":[" ++
  "{\"line\":0,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-3,\"den\":20" ++
  "},{\"num\":-1,\"den\":20}]}," ++
  "{\"line\":1,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":10" ++
  "},{\"num\":1,\"den\":20}]}," ++
  "{\"line\":2,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20},{\"num\":0,\"den\":1}]}]}"

#guard (match Cert.verifyDCPowerFlowJson triFlowN1Json with | .ok V => V.n1 | .error _ => false)
-- Emergency limits of 1/2 are exceeded after the outage of line 0.
#guard (Cert.verifyDCPowerFlowJson (triFlowN1Json.replace
  "\"emergencyLimits\":[{\"num\":2,\"den\":1}" "\"emergencyLimits\":[{\"num\":1,\"den\":2}")
  matches .error _)
-- A limit of 1/4 on line 0 is exceeded by its flow 1/2.
#guard (Cert.verifyDCPowerFlowJson (triFlowJson.replace
  "\"limit\":{\"num\":1,\"den\":1}}," "\"limit\":{\"num\":1,\"den\":4}},")
  matches .error "lines[0]: flow 0.5 exceeds the limit 0.25 (100% too high)")

/-! ## Linear vibrations: natural-frequency certificates -/

/-- Two unit masses, springs `1–1–1` (ground–mass–mass–ground): `K = !![2, −1; −1, 2]`,
natural `ω² = 1` and `3`. -/
def twoMass : LinearVibration (Fin 2) ℚ := ⟨1, 0, !![2, -1; -1, 2]⟩

/-- Certificate `λ = 1/2`: `K − λ M = L diag(3/2, 5/6) Lᵀ`, `M − I/2 = diag(1/2, 1/2)`. -/
def twoMassCert : LinearVibration.FreqCert (Fin 2) ℚ :=
  ⟨1/2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩

theorem twoMassCert_valid : twoMassCert.Valid twoMass := by decide +kernel

/-- Hence the in-phase mode `φ = (1, 1)`, `ω² = 1`, satisfies `ω² ≥ 1/2`. -/
example : twoMassCert.lam ≤ 1 :=
  twoMassCert_valid.le_of_mode (φ := ![1, 1]) (by decide) (by decide +kernel)

/-- `λ = 2` exceeds the first `ω² = 1`: no valid factorisation exists. -/
example : ¬ (⟨2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩ :
    LinearVibration.FreqCert (Fin 2) ℚ).Valid twoMass := by decide +kernel

/-- The same certificate as JSON. -/
def twoMassJson : String :=
  "{\"kind\":\"vibration-frequency\"," ++
  "\"M\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"K\":[[{\"num\":2,\"den\":1},{\"num\":-1,\"den\":1}],[{\"num\":-1,\"den\":1" ++
  "},{\"num\":2,\"den\":1}]]," ++
  "\"lambda\":{\"num\":1,\"den\":2},\"epsilon\":{\"num\":1,\"den\":2}," ++
  "\"L0\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D0\":[{\"num\":1,\"den\":2},{\"num\":1,\"den\":2}]," ++
  "\"L\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":3" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D\":[{\"num\":3,\"den\":2},{\"num\":5,\"den\":6}]}"

#guard (Cert.verifyFrequencyJson twoMassJson).toBool
#guard Cert.certKind twoMassJson == .ok "vibration-frequency"
#guard (Cert.verifyFrequencyJson (twoMassJson.replace "\"lambda\":{\"num\":1,\"den\":2}"
  "\"lambda\":{\"num\":2,\"den\":1}") matches .error "K - lambda·M ≠ L·diag(D)·Lᵀ")

/-! ## Forced vibration: steady-state response -/

/-- One degree of freedom: `ẍ + ẋ + 2 x = cos t`. -/
def oneDof : LinearVibration (Fin 1) ℚ := ⟨1, 1, 2⟩

/-- Steady state `x(t) = ½ cos t + ½ sin t`, amplitude `√2/2 ≤ 3/4`. -/
def oneDofCert : LinearVibration.HarmonicCert (Fin 1) ℚ := ⟨![1], 1, ![1/2], ![1/2], ![3/4]⟩

theorem oneDofCert_valid : oneDofCert.Valid oneDof := by decide +kernel

/-- Hence, at every real time, `|x(t)| ≤ 3/4`. -/
example (t : ℝ) :
    |LinearVibration.harmonic (fun i => ((oneDofCert.a i : ℚ) : ℝ))
      (fun i => ((oneDofCert.b i : ℚ) : ℝ)) (oneDofCert.Ω : ℝ) t 0| ≤ ((oneDofCert.A 0 : ℚ) : ℝ) :=
  oneDofCert_valid.map_rat.abs_le t 0

/-- An amplitude limit of `1/2` is too strict (`√2/2 > 1/2`). -/
example : ¬ (⟨![1], 1, ![1/2], ![1/2], ![1/2]⟩ :
    LinearVibration.HarmonicCert (Fin 1) ℚ).Valid oneDof := by decide +kernel

/-! ## Decay of free vibrations -/

/-- `ẍ + 3 ẋ + 2 x = 0` (poles `−1`, `−2`). -/
def dampedOsc : LinearVibration (Fin 1) ℚ := ⟨1, 3, 2⟩

/-- Its decay certificate (`α = 817/2000`), from `vibration_decay_certificate`. -/
def dampedCert : StateSpace.CTLyapunovCert (Fin 1 ⊕ Fin 1) ℚ where
  P := Matrix.fromBlocks !![13/6] !![1/2] !![1/2] !![1/3]
  eps := 17/180
  alpha := 817/2000
  L₁ := Matrix.fromBlocks 1 0 !![90/373] 1
  D₁ := Sum.elim ![373/180] ![7939/67140]
  L₂ := Matrix.fromBlocks 1 0 !![-2451/1379] 1
  D₂ := Sum.elim ![1379/6000] ![13313/8274000]

theorem dampedCert_valid : dampedCert.Valid (LinearVibration.firstOrder 1 dampedOsc) := by
  decide +kernel

/-- Hence every free vibration of the oscillator decays like `e^{−0.4085 t}`. -/
example {x v : ℝ → Fin 1 → ℝ}
    (h : (⟨dampedOsc.M.map (Rat.cast : ℚ → ℝ), dampedOsc.C.map Rat.cast,
      dampedOsc.K.map Rat.cast⟩ : LinearVibration (Fin 1) ℝ).IsSolution x v) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 ^ 2 ≤ Real.exp (-(2 * (dampedCert.alpha : ℝ)) * t) *
      quadForm (dampedCert.P.map Rat.cast) (LinearVibration.state x v 0) /
        (dampedCert.eps : ℝ) := by
  have hc := dampedCert_valid.map_rat
  rw [LinearVibration.firstOrder_map] at hc
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℚ).map (Rat.cast : ℚ → ℝ) * dampedOsc.M.map Rat.cast =
      1 := by
    ext i j; fin_cases i; fin_cases j; simp [dampedOsc]
  exact LinearVibration.decay_sq_le hM hc h ht 0

/-! ## Static equilibrium of wrenches -/

/-- A column under a horizontal and a vertical load at its top (3 units high)
and its base reaction (force and moment). -/
def columnWrenches : Fin 2 → Wrench ℚ :=
  ![⟨![0, 0, 3], ![1, 0, -5], 0⟩, ⟨0, ![-1, 0, 5], ![0, -3, 0]⟩]

theorem column_balanced : Balanced 0 0 columnWrenches := by decide +kernel

/-- Hence the moment about the top of the column (or any point) vanishes. -/
example : momentAbout ![0, 0, 3] columnWrenches = 0 := column_balanced.momentAbout_eq_zero _

/-! ## Discounted cash flow -/

/-- Invest 100, receive 60 twice: IRR ≈ 13.07 %. -/
def smallProject : Fin 3 → ℚ := ![-100, 60, 60]

example : Conventional smallProject := by decide +kernel
example : 0 < npv (1/10 : ℚ) smallProject ∧ npv (3/20 : ℚ) smallProject < 0 := by decide +kernel

/-- Hence an IRR lies between 10 % and 15 % (over `ℝ`); it is unique by
`Conventional.irr_unique`. -/
example : ∃ r ∈ Set.Ioo (1/10 : ℝ) (3/20), npv r (fun t => (smallProject t : ℝ)) = 0 := by
  refine exists_irr _ (by norm_num) (by norm_num) ?_ ?_
  · have := npv_cast (1/10) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : (0 : ℚ) < npv (1/10) smallProject)
  · have := npv_cast (3/20) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : npv (3/20 : ℚ) smallProject < 0)

/-- The JSON checker agrees. -/
def smallProjectJson : String :=
  "{\"kind\":\"cash-flow\",\"cashflows\":[{\"num\":-100,\"den\":1},{\"num\":60,\"den\":1}," ++
  "{\"num\":60,\"den\":1}],\"discountRate\":{\"num\":1,\"den\":25}," ++
  "\"irrBracket\":[{\"num\":1,\"den\":10},{\"num\":3,\"den\":20}]}"

#guard (match Cert.verifyCashFlowJson smallProjectJson with
  | .ok V => V.conventional && V.bracket.isSome | .error _ => false)
-- A bracket above the IRR is rejected.
#guard (Cert.verifyCashFlowJson (smallProjectJson.replace "{\"num\":1,\"den\":10}"
  "{\"num\":7,\"den\":50}") matches .error _)

/-! ## Two-sided frequency bound -/

/-- The trial vector `(1, 1)` of `twoMass` has Rayleigh quotient `1 = ω₁²`. -/
example : twoMassCert.lam ≤ LinearVibration.rayleigh twoMass ![1, 1] :=
  twoMassCert_valid.lam_le_rayleigh (by decide +kernel)

/-! ## Potentials, walks and bounded disturbances -/

/-- A countdown `x ↦ x − 3` that runs while `x > 0` from `10`: the ranking
bound gives `(n − 1) · 3 < 10` for any `n` iterations. -/
example (n : ℕ) (hn : 1 ≤ n) (h : ∀ k < n, 0 < (fun x : ℤ => x - 3)^[k] 10) :
    ((n - 1 : ℕ) : ℤ) * 3 < 10 :=
  Potential.ranking_bound (fun x : ℤ => x - 3) (fun x => 0 < x) id 3 (fun _ _ => le_rfl)
    (fun _ hx => hx) 10 n hn h

/-- Edge `0 → 1` of `tri`. -/
def triE0 : Fin tri.numEdges := ⟨0, by decide⟩

/-- Edge `1 → 2` of `tri`. -/
def triE1 : Fin tri.numEdges := ⟨1, by decide⟩

/-- The edges `0 → 1 → 2` of `tri` form a walk from `0` to `2`. -/
example : tri.IsWalk 0 2 [triE0, triE1] := by decide

/-- Taken in the other order they do not. -/
example : ¬ tri.IsWalk 0 2 [triE1, triE0] := by decide

/-- Weak duality: unit edge costs are at most the drops of `π = (2, 1, 0)`, so
the walk `0 → 1 → 2` costs at most `π 0 − π 2 = 2`. -/
example : ([triE0, triE1].map fun _ => (1 : ℤ)).sum ≤ 2 - 0 :=
  FinGraph.IsWalk.cost_le (a := 0) (b := 2) (by decide) (fun _ => 1) ![2, 1, 0] (by decide)

/-! ## Delays of several samples -/

/-- An integrator `x[k+1] = x[k] + u[k]` with `u = −x/4` arriving two samples late: the loop
matrix takes the command from slot `0`, moves slot `1` to slot `0` and puts the new command
in slot `1`. -/
def intDelay2 : Matrix (Fin 1 ⊕ Fin 2 × Fin 1) (Fin 1 ⊕ Fin 2 × Fin 1) ℚ :=
  StateSpace.inputDelayLoop !![(1 : ℚ)] !![1] !![-1/4] 2

example : intDelay2 (.inl 0) (.inr (0, 0)) = 1 := by decide
example : intDelay2 (.inl 0) (.inr (1, 0)) = 0 := by decide
example : intDelay2 (.inr (0, 0)) (.inr (1, 0)) = 1 := by decide
example : intDelay2 (.inr (1, 0)) (.inl 0) = -1/4 := by decide +kernel

open Matrix in
/-- Any certificate for that matrix bounds the delayed integrator. -/
example {c : StateSpace.LyapunovCert (Fin 1 ⊕ Fin 2 × Fin 1) ℚ} (h : c.Valid intDelay2)
    {x : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 2 + 1) = !![(1 : ℚ)] *ᵥ x (k + 2) + !![(1 : ℚ)] *ᵥ (!![-1/4] *ᵥ x k))
    (k : ℕ) :
    x (k + 2) 0 ^ 2 ≤
      c.rho ^ k * quadForm c.P (StateSpace.delayState !![(-1/4 : ℚ)] 2 x 0) / c.eps :=
  h.inputDelay_sq_le hx k 0

/-! ## Switched systems and jitter -/

/-- Two modes, `x ← x/2` and `x ← −x/2`, switched at will: `V(x) = x²` shrinks by `1/4` at
every step, whatever the mode. -/
def halfModes : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ := ![!![1/2], !![-1/2]]

/-- The common certificate: `P = 1`, `ε = 1`, `ρ = 1/4`. -/
def halfSwitched : StateSpace.SwitchedLyapunovCert (Fin 2) (Fin 1) ℚ where
  P := 1
  eps := 1
  rho := 1/4
  L₁ := 1
  D₁ := ![0]
  L₂ := fun _ => 1
  D₂ := fun _ => ![0]

/-- Kernel-checked validity for both modes. -/
theorem halfSwitched_valid : halfSwitched.Valid halfModes := by decide +kernel

open Matrix in
/-- Hence every trajectory goes to zero, for every switching sequence. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} (hx : ∀ k, x (k + 1) = halfModes (s k) *ᵥ x k) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  halfSwitched_valid.tendsto_zero hx 0

/-- With a faster claimed rate, `ρ = 1/8`, it is refused. -/
example : ¬ ({ halfSwitched with rho := 1/8, D₂ := fun _ => ![-1/8] } :
    StateSpace.SwitchedLyapunovCert (Fin 2) (Fin 1) ℚ).Valid halfModes := by decide +kernel

open Matrix in
/-- Bounded uncertain parameters: the same certificate covers `x[k+1] = a[k] x[k]` for any gain
`a[k]` between `−1/2` and `1/2`, changing at every step (each is in the hull of the modes). -/
example {a : ℕ → ℚ} (ha : ∀ k, a k ∈ Set.Icc (-1/2 : ℚ) (1/2)) {x : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = !![a k] *ᵥ x k) (k : ℕ) :
    x k 0 ^ 2 ≤ (1/4) ^ k * quadForm 1 (x 0) / 1 := by
  refine halfSwitched_valid.sq_le_of_mem_convexHull (fun k => ?_) hx k 0
  have hseg : segment ℚ (halfModes 1) (halfModes 0) ⊆ convexHull ℚ (Set.range halfModes) :=
    segment_subset_convexHull ⟨1, rfl⟩ ⟨0, rfl⟩
  apply hseg
  obtain ⟨h1, h2⟩ := ha k
  refine ⟨1/2 - a k, 1/2 + a k, by linarith, by linarith, by ring, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [halfModes]
  ring

/-! ## Sector nonlinearities (circle criterion) -/

/-- `x[k+1] = x/2 + φ/4`, `y = x`, with `φ` anywhere in the sector `[0, 1]`. -/
def halfLure : Lure ℚ (Fin 1) (Fin 1) := ⟨!![1/2], !![1/4], !![1]⟩

/-- `P = 1`, `ε = 1/2`, `ρ = 3/4`, `τ = 1/2`; the sector matrix
`[[1/2, −3/8], [−3/8, 7/16]] = L diag(1/2, 5/32) Lᵀ` with `L = [[1, 0], [−3/4, 1]]`. -/
def halfSector : Lure.SectorCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  rho := 3/4
  tau := ![1/2]
  a := ![0]
  b := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := Matrix.fromBlocks !![1] 0 !![-3/4] !![1]
  D₂ := Sum.elim ![1/2] ![5/32]

/-- Kernel-checked validity. -/
theorem halfSector_valid : halfSector.Valid halfLure := by decide +kernel

open Matrix in
/-- Hence every motion goes to zero, for every nonlinearity in the sector. -/
example {x : ℕ → Fin 1 → ℚ} {φ : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = halfLure.step (x k) (φ k))
    (hφ : ∀ k i, InSector (halfSector.a i) (halfSector.b i) ((halfLure.C *ᵥ x k) i) (φ k i)) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  halfSector_valid.tendsto_zero hx hφ 0

/-- A faster claimed decay, `ρ = 1/2`, is refused. -/
example : ¬ ({ halfSector with rho := 1/2 } : Lure.SectorCert (Fin 1) (Fin 1) ℚ).Valid halfLure :=
  by decide +kernel

/-- In continuous time: `ẋ = −x − φ`, `y = x`, with `φ` anywhere in the sector `[0, 1]`. -/
def decayLure : Lure ℚ (Fin 1) (Fin 1) := ⟨!![-1], !![-1], !![1]⟩

/-- `P = 1`, `ε = 1/2`, `α = 1/2`, `τ = 2`: the continuous sector matrix is
`[[2 − 2α, 1 − τ/2], [·, τ]] = diag(1, 2)`. -/
def decaySector : Lure.CTSectorCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  alpha := 1/2
  tau := ![2]
  a := ![0]
  b := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := 1
  D₂ := Sum.elim ![1] ![2]

/-- Kernel-checked validity. -/
theorem decaySector_valid : decaySector.Valid decayLure := by decide +kernel

open Matrix in
/-- Hence every real motion goes to zero, for every nonlinearity in the sector. -/
example {x : ℝ → Fin 1 → ℝ} {φ : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x (decayLure.castRat.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (decaySector.castRat.a i) (decaySector.castRat.b i)
      ((decayLure.castRat.C *ᵥ x t) i) (φ t i)) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  decaySector_valid.map_rat.tendsto_zero hx hφ 0

/-- A faster claimed decay, `α = 3/2`, is refused. -/
example : ¬ ({ decaySector with alpha := 3/2 } : Lure.CTSectorCert (Fin 1) (Fin 1) ℚ).Valid
    decayLure := by decide +kernel

/-- The Popov criterion for the same loop, `ẋ = −x − f(x)` with a fixed continuous `f` in
`[0, 1]`: `P = 1`, `η = 1/2`, `τ = 3`, `α = 1/3`. Then `Q = 3/2` and the Popov matrix is
`[[2 − 2αQ, 1 + η − τ/2], [·, τ + 2η]] = diag(1, 4)`. -/
def decayPopov : Lure.PopovCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  alpha := 1/3
  eta := ![1/2]
  tau := ![3]
  k := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := 1
  D₂ := Sum.elim ![1] ![4]

/-- Kernel-checked validity. -/
theorem decayPopov_valid : decayPopov.Valid decayLure := by decide +kernel

open Matrix in
/-- Hence every real motion goes to zero, for every continuous `f` in the sector. -/
example {f : Fin 1 → ℝ → ℝ} (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (decayPopov.castRat.k i) s (f i s)) {x : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x
      (decayLure.castRat.step (x t) (fun i => f i ((decayLure.castRat.C *ᵥ x t) i))) t) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  decayPopov_valid.map_rat.tendsto_zero hfc hf hx 0

/-- A faster claimed decay, `α = 1`, is refused. -/
example : ¬ ({ decayPopov with alpha := 1 } : Lure.PopovCert (Fin 1) (Fin 1) ℚ).Valid
    decayLure := by decide +kernel

/-! ## Polynomial Lyapunov functions (sums of squares) -/

/-- `ẋ = −x − x³`. -/
def cubicField : Fin 1 → MvPoly := ![[(-1, [1]), (-1, [3])]]

/-- `V = x²`, `ε = 1`, `α = 1`: `V − x² = 0` (Gram form with `D₁ = 0`), and
`−V̇ − 2V = 2x² + 2x⁴ − 2x² = 2x⁴`, the Gram form of `z₂ = [x²]` with `Q₂ = 2`. -/
def cubicSOS : SOSLyapunovCert 1 1 1 where
  V := [(1, [2])]
  eps := 1
  alpha := 1
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[2]]
  L₂ := 1
  D₂ := ![2]

/-- Kernel-checked validity. -/
theorem cubicSOS_valid : cubicSOS.Valid cubicField := by decide +kernel

/-- Hence every motion goes to zero. -/
example {x : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => MvPoly.ev (cubicField j) (MvPoly.env (x t))) t) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  cubicSOS_valid.tendsto_zero (by decide) hx 0

/-- A faster claimed decay, `α = 2`, is refused. -/
example : ¬ ({ cubicSOS with alpha := 2 } : SOSLyapunovCert 1 1 1).Valid cubicField := by
  decide +kernel

/-- `ẋ = −x + x³`: stable only for `|x| < 1`. -/
def unstableCubic : Fin 1 → MvPoly := ![[(-1, [1]), (1, [3])]]

/-- Region of attraction `x² < 1/4`: `V = x²`, multiplier `s = 2x²`, `α = 1/2`:
`−V̇ − V − 2x²(1/4 − x²) = 2x² − 2x⁴ − x² − x²/2 + 2x⁴ = x²/2`. -/
def roaCert : SOSRegionCert 1 1 1 1 where
  V := [(1, [2])]
  eps := 1
  alpha := 1 / 2
  level := 1 / 4
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[1]]
  L₂ := 1
  D₂ := ![1 / 2]
  z₃ := ![[1]]
  L₃ := 1
  D₃ := ![2]

/-- Kernel-checked validity. -/
theorem roaCert_valid : roaCert.Valid unstableCubic := by decide +kernel

/-- The same witness does not cover the level `1` (the edge of the true region). -/
example : ¬ ({ roaCert with level := 1 } : SOSRegionCert 1 1 1 1).Valid unstableCubic := by
  decide +kernel

/-- `x[k+1] = x[k]²`: `V = x²`, `ρ = 1/4`, region `x² ≤ 1/4`, multiplier `s = x²`. -/
def squareMap : Fin 1 → MvPoly := ![[(1, [2])]]

/-- The discrete certificate. -/
def squareCert : DTSOSCert 1 1 1 1 where
  V := [(1, [2])]
  eps := 1
  rho := 1 / 4
  level := 1 / 4
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[1]]
  L₂ := 1
  D₂ := ![0]
  z₃ := ![[1]]
  L₃ := 1
  D₃ := ![1]

/-- Kernel-checked validity. -/
theorem squareCert_valid : squareCert.Valid squareMap := by decide +kernel

/-- Hence every motion that starts with `x[0]² ≤ 1/4` goes to `0`. -/
example {x : ℕ → Fin 1 → ℝ} (hx : ∀ k, x (k + 1) = MvPoly.stepMap squareMap (x k))
    (h0 : MvPoly.ev squareCert.V (MvPoly.env (x 0)) ≤ squareCert.level) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  squareCert_valid.tendsto_zero (by decide +kernel) hx (Or.inl h0) 0

/-- A larger level is refused. -/
example : ¬ ({ squareCert with level := 1 } : DTSOSCert 1 1 1 1).Valid squareMap := by
  decide +kernel

/-- Jitter of 1 or 2 samples on the integrator: mode `0` applies the newest command (slot `0`),
mode `1` the older one (slot `1`); the new command always enters slot `0`. -/
def intJitter : Fin 2 → Matrix (Fin 1 ⊕ Fin 2 × Fin 1) (Fin 1 ⊕ Fin 2 × Fin 1) ℚ :=
  StateSpace.jitterLoop !![(1 : ℚ)] !![1] !![-1/4] 2

example : intJitter 0 (.inl 0) (.inr (0, 0)) = 1 := by decide
example : intJitter 1 (.inl 0) (.inr (0, 0)) = 0 := by decide
example : intJitter 1 (.inl 0) (.inr (1, 0)) = 1 := by decide
example : intJitter 0 (.inr (1, 0)) (.inr (0, 0)) = 1 := by decide

/-! ## Energy gain (bounded-real lemma) -/

/-- `x[k+1] = x[k]/2 + w[k]`, `z[k] = x[k]`: its energy gain is `2` (the peak of
`1/(z − 1/2)` on the unit circle, at `z = 1`). -/
def halfPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![1/2], !![1], !![1], !![0]⟩

/-- A certificate for `γ² = 5`: `P = 2`, and the bounded-real matrix
`[[1/2, −1], [−1, 3]] = L diag(1/2, 1) Lᵀ` with `L = [[1, 0], [−2, 1]]`. -/
def halfBR : StateSpace.BoundedRealCert (Fin 1) (Fin 1) ℚ where
  P := !![2]
  gamma2 := 5
  L₀ := !![1]
  D₀ := ![2]
  L := Matrix.fromBlocks !![1] !![0] !![-2] !![1]
  D := Sum.elim ![1/2] ![1]

/-- Kernel-checked validity. -/
theorem halfBR_valid : halfBR.Valid halfPlant := by decide +kernel

/-- Hence, from rest, `Σ z² ≤ 5 Σ w²` for every disturbance and every horizon. -/
example (w : ℕ → Fin 1 → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, halfPlant.outputs 0 w k ⬝ᵥ halfPlant.outputs 0 w k ≤
      5 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  halfBR_valid.gain_le w N

/-- The same `P` does not prove a gain below the true one, `γ² = 3`. -/
example : ¬ ({ halfBR with gamma2 := 3 } : StateSpace.BoundedRealCert (Fin 1) (Fin 1) ℚ).Valid
    halfPlant := by decide +kernel

/-! ## Feedback linearization -/

/-- `ẋ = x² + u` with `u = −x² + v`: in `z = x`, `ż = v` exactly. -/
def squareLin : LinearizingFeedback 1 1 1 where
  f := fun _ => [(1, [2])]
  g := fun _ _ => [(1, [])]
  α := fun _ => [(-1, [2])]
  β := fun _ _ => [(1, [])]
  T := fun _ => [(1, [1])]
  A := 0
  B := 1

/-- Kernel-checked validity. -/
theorem squareLin_valid : squareLin.Valid := by decide +kernel

/-- Without the cancelling term, the identity fails. -/
example : ¬ ({ squareLin with α := fun _ => [] } : LinearizingFeedback 1 1 1).Valid := by
  decide +kernel

/-! ## Sliding mode -/

/-- `F = 2`, `η = 1/2`, `k = 5/2`, `φ = 1/10`, `λ = 20`, `s0 = 1`, `e0 = 1/20`: reaching by
`9/5`, peak `1/20`. -/
def stageDesign : SlidingMode.Design := ⟨2, 1/2, 5/2, 1/10, 20, 1, 1/20, 9/5, 1/20⟩

/-- Kernel-checked validity. -/
theorem stageDesign_valid : stageDesign.Valid := by decide +kernel

/-- A gain below `F + η` is refused. -/
example : ¬ ({ stageDesign with k := 12/5 } : SlidingMode.Design).Valid := by decide +kernel

/-- A reaching time below `(s0 − φ)/η` is refused. -/
example : ¬ ({ stageDesign with reach := 1 } : SlidingMode.Design).Valid := by decide +kernel

/-! ## Adaptive control -/

/-- The adaptive bound applies to any error and estimates that satisfy the two equations. -/
example {e : ℝ → ℝ} {θ φ : ℝ → Fin 2 → ℝ} {θs : Fin 2 → ℝ}
    (he : ∀ t, HasDerivAt e (-3 * e t + 2 * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-5 * e t * φ t i) t) {t : ℝ} (ht : 0 ≤ t) :
    |e t| ≤ Real.sqrt (Adaptive.lyapunov e θ θs 2 5 0) :=
  Adaptive.abs_error_le (by norm_num) (by norm_num) (by norm_num) he hθ ht

/-! ## Small-gain theorem -/

/-- A static gain `z = w/3`, without states. -/
def thirdGain : StateSpace ℚ (Fin 0) (Fin 1) (Fin 1) := ⟨0, 0, 0, !![1/3]⟩

/-- Its energy gain is `1/3`: `γ² = 1/9`, the bounded-real matrix is `1/9 − 1/9 = 0`. -/
def thirdBR : StateSpace.BoundedRealCert (Fin 0) (Fin 1) ℚ where
  P := 0
  gamma2 := 1/9
  L₀ := 0
  D₀ := 0
  L := 1
  D := 0

/-- Kernel-checked validity. -/
theorem thirdBR_valid : thirdBR.Valid thirdGain := by decide +kernel

/-- `halfPlant` in a loop with `thirdGain` (`5 · 1/9 < 1`): from rest, without outside inputs,
`(4/9) Σ z₁² ≤ 0`, so the outputs stay zero. -/
example {w₁ w₂ : ℕ → Fin 1 → ℚ} (h₁ : ∀ k, w₁ k = thirdGain.outputs 0 w₂ k)
    (h₂ : ∀ k, w₂ k = halfPlant.outputs 0 w₁ k) (N : ℕ) :
    (1 - 5 * (1/9)) * ∑ k ∈ Finset.range N, halfPlant.outputs 0 w₁ k ⬝ᵥ
      halfPlant.outputs 0 w₁ k ≤ 0 := by
  have := StateSpace.small_gain_free halfBR_valid thirdBR_valid (by decide) 0 0 h₁ h₂ N
  simpa [halfBR, thirdBR, quadForm] using this

/-- `ẋ = −x + w`, `z = x`: its energy gain is `1` (the peak of `1/(s + 1)`, at `s = 0`). -/
def lagPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![-1], !![1], !![1], !![0]⟩

/-- A continuous certificate for `γ² = 2`: `P = 1`, and the bounded-real matrix
`[[1, −1], [−1, 2]] = L diag(1, 1) Lᵀ` with `L = [[1, 0], [−1, 1]]`. -/
def lagBR : StateSpace.CTBoundedRealCert (Fin 1) (Fin 1) ℚ where
  P := !![1]
  gamma2 := 2
  L₀ := !![1]
  D₀ := ![1]
  L := Matrix.fromBlocks !![1] !![0] !![-1] !![1]
  D := Sum.elim ![1] ![1]

/-- Kernel-checked validity. -/
theorem lagBR_valid : lagBR.Valid lagPlant := by decide +kernel

/-- The same `P` does not prove a gain below the true one, `γ² = 1/2`. -/
example : ¬ ({ lagBR with gamma2 := 1/2 } :
    StateSpace.CTBoundedRealCert (Fin 1) (Fin 1) ℚ).Valid lagPlant := by decide +kernel

/-! ## `H₂` norm -/

/-- An `H₂` certificate for `x[k+1] = x[k]/2 + w[k]`, `z = x`: the impulse response is
`0, 1, 1/2, 1/4, …`, of energy `1 + 1/4 + 1/16 + … = 4/3`, met exactly by `P = 4/3`
(`P − P/4 − 1 = 0`). -/
def halfH2 : StateSpace.H2Cert (Fin 1) ℚ where
  P := !![4/3]
  nu := 4/3
  L₀ := !![1]
  D₀ := ![4/3]
  L := !![1]
  D := ![0]

/-- Kernel-checked validity. -/
theorem halfH2_valid : halfH2.Valid halfPlant := by decide +kernel

/-- A bound below the true squared norm `4/3` is refused. -/
example : ¬ ({ halfH2 with nu := 1 } : StateSpace.H2Cert (Fin 1) ℚ).Valid halfPlant := by
  decide +kernel

/-! ## Optimal control (LQR) -/

/-- `x[k+1] = x[k] + u[k]`, no outputs. -/
def walkPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 0) := ⟨!![1], !![1], 0, 0⟩

/-- For the cost `Σ x² + u²` the best cost is `φ x₀²` (`φ` the golden ratio, irrational) with
the gain `−1/φ`. The gain `−3/5` costs `34/21 x₀²` (closed loop `2/5`); `Pl = 8/5 < φ` is a
lower bound, so the gain is within `1 + 1/84` of the best. -/
def walkLQR : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ where
  F := !![-3/5]
  P := !![34/21]
  Pl := !![8/5]
  gap := 1/84
  L₀ := !![1]
  D₀ := ![34/21]
  LU := !![1]
  DU := ![0]
  LL := Matrix.fromBlocks !![1] 0 !![8/5] !![1]
  DL := Sum.elim ![1] ![1/25]
  LG := !![1]
  DG := ![0]

/-- Kernel-checked validity. -/
theorem walkLQR_valid : walkLQR.Valid walkPlant !![1] !![1] := by decide +kernel

/-- A smaller gap is refused. -/
example : ¬ ({ walkLQR with gap := 1/85 } : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ).Valid
    walkPlant !![1] !![1] := by decide +kernel

/-- A lower bound above the best cost (`5/3 > φ`) is refused. -/
example : ¬ ({ walkLQR with Pl := !![5/3] } : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ).Valid
    walkPlant !![1] !![1] := by decide +kernel

/-! ## Position control (servo) -/

/-- States, then commands, then loads, as `0, 1, 2`. -/
def servoIdx : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

/-- The servo `x⁺ = x + u + d` with `u = u_ff + δ − (x − r)/2`: the error follows
`e⁺ = e/2 + δ + d`. With `V = e²`, `λ = 1/2`, `κ = 4` and `μ = 1/8`, the ellipsoid `e² ≤ 1` is
invariant and gives the following error `|e| ≤ 1`. -/
def halfServo : StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 4
  mu := 1/8
  L := fun i j => !![1, 0, 0; -2, 1, 0; -2, -1, 1] (servoIdx i) (servoIdx j)
  D := fun i => ![1/4, 2, 0] (servoIdx i)
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks (fun _ _ => 1) 0 (fun _ _ => 1) !![1]
  Db := fun _ => Sum.elim (fun _ => 1) (fun _ => 0)

/-- Kernel-checked validity for the error system. -/
theorem halfServo_valid :
    halfServo.Valid (StateSpace.servoError !![1] !![1] !![-1/2] (Matrix.fromCols !![1] !![1])) :=
  by decide +kernel

/-- Larger loads (`μ = 1/4`) are refused. -/
example : ¬ ({ halfServo with mu := 1/4 } :
    StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1) ℚ).Valid
    (StateSpace.servoError !![1] !![1] !![-1/2] (Matrix.fromCols !![1] !![1])) := by
  decide +kernel

/-- An `H₂` certificate for `ẋ = −x + w`, `z = x`: the impulse response `e^{−t}` has energy
`1/2`, met by `P = 1/2` (`2P − 1 = 0`). -/
def lagH2 : StateSpace.CTH2Cert (Fin 1) ℚ where
  P := !![1/2]
  nu := 1/2
  L₀ := !![1]
  D₀ := ![1/2]
  L := !![1]
  D := ![0]

/-- Kernel-checked validity. -/
theorem lagH2_valid : lagH2.Valid lagPlant := by decide +kernel

/-! ## Passivity -/

/-- A passivity certificate for `ẋ = −x + w`, `z = x` with output excess `ρ = 2`: `P = 1`
makes the passivity matrix `[[2 − ρ, 1 − P], [1 − P, 0]]` exactly zero. -/
def lagPas : StateSpace.CTPassivityCert (Fin 1) (Fin 1) ℚ where
  P := !![1]
  nu := 0
  rho := 2
  L₀ := !![1]
  D₀ := ![1]
  L := 1
  D := 0

/-- Kernel-checked validity. -/
theorem lagPas_valid : lagPas.Valid lagPlant := by decide +kernel

/-- An output excess larger than the true one, `ρ = 3`, is refused. -/
example : ¬ ({ lagPas with rho := 3 } :
    StateSpace.CTPassivityCert (Fin 1) (Fin 1) ℚ).Valid lagPlant := by decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]`, `z[k] = x[k]/4 + w[k]`: a digital filter with a direct term. -/
def filterPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![1/2], !![1], !![1/4], !![1]⟩

/-- A passivity certificate with input excess `ν = 1`: `P = 1/2` makes the passivity matrix
`[[3P/4, 1/4 − P/2], [1/4 − P/2, 1 − P]] = diag(3/8, 1/2)`. -/
def filterPas : StateSpace.PassivityCert (Fin 1) (Fin 1) ℚ where
  P := !![1/2]
  nu := 1
  rho := 0
  L₀ := !![1]
  D₀ := ![1/2]
  L := 1
  D := Sum.elim ![3/8] ![1/2]

/-- Kernel-checked validity. -/
theorem filterPas_valid : filterPas.Valid filterPlant := by decide +kernel

/-- Hence, from rest, `Σ w² ≤ 2 Σ w z` for every input and every horizon. -/
example (w : ℕ → Fin 1 → ℚ) (N : ℕ) :
    1 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k +
        0 * ∑ k ∈ Finset.range N, filterPlant.outputs 0 w k ⬝ᵥ filterPlant.outputs 0 w k ≤
      2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ filterPlant.outputs 0 w k :=
  filterPas_valid.passive w N

/-- An input excess above the true limit `5/3`, `ν = 2`, is refused. -/
example : ¬ ({ filterPas with nu := 2 } :
    StateSpace.PassivityCert (Fin 1) (Fin 1) ℚ).Valid filterPlant := by decide +kernel

/-! ## Dwell time -/

/-- Two modes `x[k+1] = x[k]/2` with the Lyapunov weights `P₀ = 1`, `P₁ = 2`: each step
shrinks `V` by `λ = 1/4`, a switch costs at most `jump = 2`, and `2 · (1/4)¹ < 1`, so a dwell
time of one step suffices. -/
def dwellCert : StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ where
  P := ![!![1], !![2]]
  eps := 1
  lam := 1/4
  jump := 2
  dwell := 1
  L₁ := fun _ => 1
  D₁ := ![![0], ![1]]
  L₂ := fun _ => 1
  D₂ := fun _ => ![0]
  L₃ := fun _ _ => 1
  D₃ := fun a _ => if a = 0 then ![0] else ![3]

/-- The modes of `dwellCert`. -/
def dwellModes : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ := fun _ => !![1/2]

/-- Kernel-checked validity. -/
theorem dwellCert_valid : dwellCert.Valid dwellModes := by decide +kernel

open Matrix in
/-- Hence `V(x[k]) ≤ 2 · (1/2)ᵏ V(x[0])` for every switching sequence. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} (hx : ∀ k, x (k + 1) = dwellModes (s k) *ᵥ x k)
    (hs : HasDwellTime s dwellCert.dwell) (k : ℕ) :
    quadForm (dwellCert.P (s k)) (x k) ≤
      dwellCert.jump * dwellCert.theta ^ (k / dwellCert.dwell) *
        quadForm (dwellCert.P (s 0)) (x 0) :=
  dwellCert_valid.decay_of_dwell hx hs k

/-- A cheaper switch, `jump = 3/2`, is refused (`3/2 · P₀ − P₁ < 0`). -/
example : ¬ ({ dwellCert with jump := 3/2 } :
    StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ).Valid dwellModes := by decide +kernel

/-- A slower decay, `λ = 1/2`, with the same dwell time is refused (`2 · 1/2 = 1`). -/
example : ¬ ({ dwellCert with lam := 1/2 } :
    StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ).Valid dwellModes := by decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]` in two modes with `V₀ = x²` and `V₁ = 2x²` (`λ = 1/2`,
`jump = 2`, `κ = 4`), switches at least 2 steps apart and `|w|² ≤ 1/16`: from `V ≤ 1`, `V`
stays below 2 (`κμ = 1/4 = (1 − 1/2)(1 − 2 · 1/4) · 1`, the rule holds with equality). -/
def ddCert : StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ where
  P := fun m => if m = 0 then !![1] else !![2]
  eps := 1/2
  lam := 1/2
  kappa := 4
  mu := 1/16
  jump := 2
  level := 1
  dwell := 2
  L₁ := fun _ => 1
  D₁ := fun m => if m = 0 then ![1/2] else ![3/2]
  L := fun _ => Matrix.fromBlocks 1 0 !![-2] 1
  D := fun m => if m = 0 then Sum.elim ![1/4] ![2] else Sum.elim ![1/2] ![0]
  L₃ := fun _ _ => 1
  D₃ := fun a _ => if a = 0 then ![0] else ![3]

/-- Kernel-checked validity. -/
theorem ddCert_valid : ddCert.Valid (fun _ => halfPlant) := by decide +kernel

open Matrix in
/-- Hence `V(x[k]) ≤ 2` at every step, for every such switching and disturbance. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} {w : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = halfPlant.step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ ddCert.mu)
    (hs : HasDwellTime s ddCert.dwell) (h0 : quadForm (ddCert.P (s 0)) (x 0) ≤ ddCert.level)
    (k : ℕ) : quadForm (ddCert.P (s k)) (x k) ≤ ddCert.jump * ddCert.level :=
  ddCert_valid.bound hx hw hs h0 k

/-- A larger disturbance, `μ = 1/8`, is refused (`κμ = 1/2 > 1/4`). -/
example : ¬ ({ ddCert with mu := 1/8 } :
    StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ).Valid (fun _ => halfPlant) := by
  decide +kernel

/-- Faster switching, `dwell = 1`, is refused (`2 · 1/2 = 1` leaves no room). -/
example : ¬ ({ ddCert with dwell := 1 } :
    StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ).Valid (fun _ => halfPlant) := by
  decide +kernel

/-! ## Invariant ellipsoids -/

/-- `x[k+1] = x[k]/2 + w[k]` with `|w|² ≤ 1/4`: the interval `x² ≤ 1` is invariant
(`P = 1`, `λ = 1/2`, `κ = 2`), and the limit `x² ≤ 1` holds in it. The invariance matrix is
`[[1/4, −1/2], [−1/2, 1]]`, the limit matrix `[[1, 1], [1, 1]]`, both singular. -/
def halfIE : StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 2
  mu := 1/4
  L := Matrix.fromBlocks 1 0 !![-2] 1
  D := Sum.elim ![1/4] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- Kernel-checked validity. -/
theorem halfIE_valid : halfIE.Valid halfPlant := by decide +kernel

open Matrix in
/-- From every start between `−1` and `1` (the convex hull of the two ends, both on the
boundary `x² = 1`), the limit `x² ≤ 1` holds at every step. -/
example {x₀ : Fin 1 → ℚ} (hx : x₀ ∈ convexHull ℚ {![1], ![-1]}) {w : ℕ → Fin 1 → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ halfIE.mu) (k : ℕ) :
    (halfIE.H 0 ⬝ᵥ halfPlant.traj x₀ w k) ^ 2 ≤ halfIE.b2 0 :=
  halfIE_valid.limit_le_of_mem_convexHull (S := {![1], ![-1]})
    (by rintro s (rfl | rfl) <;> decide +kernel) hx hw 0 k

/-- Hence, from `x₀² ≤ 1` and `|w[k]|² ≤ 1/4`, `x[k]² ≤ 1` at every step. -/
example {x₀ : Fin 1 → ℚ} (h0 : quadForm halfIE.P x₀ ≤ 1) {w : ℕ → Fin 1 → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ halfIE.mu) (k : ℕ) :
    (halfIE.H 0 ⬝ᵥ halfPlant.traj x₀ w k) ^ 2 ≤ halfIE.b2 0 :=
  halfIE_valid.limit_le h0 hw 0 k

/-- A larger disturbance, `μ = 1/2`, is refused (`λ + κ μ = 3/2 > 1`). -/
example : ¬ ({ halfIE with mu := 1/2 } :
    StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ).Valid halfPlant := by
  decide +kernel

/-- Two modes `x[k+1] = ±x[k]/2 + w[k]` with `|w|² ≤ 1/4`: the interval `x² ≤ 1` is invariant
whatever the sign at each step (`P = 1`, `λ = 1/2`, `κ = 2`), and `x² ≤ 1` holds in it. -/
def swIE : StateSpace.SwitchedInvariantEllipsoidCert (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 2
  mu := 1/4
  L := ![Matrix.fromBlocks 1 0 !![-2] 1, Matrix.fromBlocks 1 0 !![2] 1]
  D := fun _ => Sum.elim ![1/4] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- The modes of `swIE` (`C` and `D` unused). -/
def swModes : Fin 2 → StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) :=
  ![⟨!![1/2], !![1], 0, 0⟩, ⟨!![-1/2], !![1], 0, 0⟩]

/-- Kernel-checked validity. -/
theorem swIE_valid : swIE.Valid swModes := by decide +kernel

/-- A larger disturbance, `μ = 1/2`, is refused. -/
example : ¬ ({ swIE with mu := 1/2 } :
    StateSpace.SwitchedInvariantEllipsoidCert (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℚ).Valid
      swModes := by
  decide +kernel

/-- `ẋ = −x + w` with `|w|² ≤ 1`: `x² ≤ 1` is invariant (`P = 1`, `α = 1`, `κ = 1`); the
invariance matrix `[[1, −1], [−1, 1]]`. -/
def lagIE : StateSpace.CTInvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  alpha := 1
  kappa := 1
  mu := 1
  L := Matrix.fromBlocks 1 0 !![-1] 1
  D := Sum.elim ![1] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- Kernel-checked validity. -/
theorem lagIE_valid : lagIE.Valid lagPlant := by decide +kernel

/-- A tighter limit, `b² = 1/2`, is refused. -/
example : ¬ ({ lagIE with b2 := fun _ => 1/2 } :
    StateSpace.CTInvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ).Valid lagPlant := by
  decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]`, `|w[k]| ≤ 1/10`: `P = 4/3`, `ε = 1`, `ρ = 1/2`,
`η = 1/2` (so `ρ' = 3/4`, `γ = 1/75`, ultimate bound `x² ≤ 4/25`). -/
def halfJson (eta : String) : String :=
  "{\"kind\":\"dlti-lyapunov\",\"A\":[[{\"num\":1,\"den\":2}]],\"P\":[[{\"num\":4,\"den\":3}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":1},\"rho\":{\"num\":1,\"den\":2}," ++
  "\"L1\":[[{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":1,\"den\":3}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":1,\"den\":3}]," ++
  "\"disturbance\":{\"bound\":[{\"num\":1,\"den\":10}],\"eta\":" ++ eta ++ "}}"

#guard match Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":2}") with
  | .ok V => V.disturbance.map (fun d => (d.2.1, d.2.2)) == some ((1 : ℚ) / 2, 1 / 75)
  | .error _ => false

-- Per state: `P⁻¹ = 3/4`, so the ultimate bound tightens from `x² ≤ 4/25` to `x² ≤ 3/25`.
#guard match Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":2}") with
  | .ok V => V.n == 1 && (List.finRange V.n).all fun i => V.Pinv i i == 3 / 4
  | .error _ => false

-- `η = 1` gives `(1 + η) ρ = 1`: rejected.
#guard !(Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":1}")).toBool

/-! ## One model for several engineering fields -/

/-- 2.4: methane combustion `CH₄ + 2 O₂ → CO₂ + 2 H₂O` (elements C, H, O;
species CH₄, O₂, CO₂, H₂O). -/
def methane : Reaction (Fin 3) (Fin 4) :=
  ⟨!![1, 0, 1, 0; 4, 0, 0, 2; 0, 2, 2, 1], ![-1, -2, 1, 2]⟩

example : methane.Balanced := by decide

/-- With one `O₂` instead of two the oxygen does not balance. -/
example : ¬ (⟨methane.composition, ![-1, -1, 1, 2]⟩ : Reaction (Fin 3) (Fin 4)).Balanced := by
  decide

/-- Hence the masses balance for any atomic masses (here C = 12, H = 1, O = 16). -/
example : ∑ s, (methane.nu s : ℚ) * methane.molarMass ![12, 1, 16] s = 0 :=
  (by decide : methane.Balanced).mass_conserved _

-- 2.5: glass fibres (72 GPa, 60 %) in epoxy (3.5 GPa): Reuss ≈ 8.3 ≤ Voigt = 44.6.
#guard Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] == 223 / 5
#guard decide (Composite.reuss ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] ≤
  Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2])

-- 2.6: half of the drug retained between doses: peaks 1, 3/2, 7/4, …, below 2.
#guard Dosing.peak (1 : ℚ) (1 / 2) 2 == 7 / 4

-- 2.7: 90 % then 50 % removal gives 95 % overall (between 90 % and 140 %).
#guard Treatment.removal ![(9 : ℚ) / 10, 1 / 2] == 19 / 20

-- 2.8: μ_max = 1/h, K_s = 2, Y = 1/2, D = 1/2 /h, S_in = 10: S* = 2, X* = 4.
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).sStar == 2
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).xStar == 4

-- 2.9: 90 % of V_max needs S = 9 K_m.
#guard (⟨10, 2⟩ : Enzyme ℚ).rate 18 == 9

/-- 2.10: halving a quantum dot quadruples its levels. -/
example (h m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    Nano.boxEnergy h m ((1 / 2) * L) 1 = 4 * Nano.boxEnergy h m L 1 := by
  rw [Nano.boxEnergy_scale h m L _ 1 hm hL (by norm_num)]
  ring

/-- 2.11: a 12-D process leaves at most `N₀ · 10⁻¹²` survivors. -/
example {ι : Type} [Fintype ι] (Dref Tref z N₀ : ℝ) (hD : 0 < Dref) (hN : 0 ≤ N₀) (t T : ι → ℝ)
    (hF : 12 * Dref ≤ Thermal.lethality 10 Tref z t T) :
    N₀ * ∏ i, (10 : ℝ) ^ (-(t i / Thermal.dValue 10 Dref Tref z (T i))) ≤
      N₀ * (10 : ℝ) ^ (-12 : ℝ) :=
  Thermal.survivors_le (by norm_num) hD Tref z N₀ 12 hN t T hF

/-! ## Compliance (an invented rule, for the test only) -/

/-- A reference to the invented rule. -/
def testRef (clause : String) : RuleRef :=
  ⟨"Englib tests", "invented", "1", clause, .none, .standard⟩

/-- Cases `(height, inspected)`: above 10, the height is limited to 20 and an
inspection is required. -/
def testRule : Rule (Nat × Prop) := ⟨[
  ⟨testRef "1", fun c => 10 < c.1, fun c => c.1 ≤ 20⟩,
  ⟨testRef "2", fun c => 10 < c.1, fun c => c.2⟩]⟩

/-- The height is checked; the inspection is left to evidence. -/
theorem testRule_given (p : Prop) : testRule.CompliesGiven [testRef "2"] (15, p) := by
  simp [Rule.CompliesGiven, testRule, testRef]

/-- With evidence of the inspection, the case complies. -/
example (p : Prop) (hp : p) : testRule.Complies (15, p) :=
  (testRule_given p).complies (by simp [testRule, testRef, hp])

/-- Too high: no evidence can help. -/
example (p : Prop) : ¬ testRule.Complies (30, p) := by
  simp [Rule.Complies, testRule]

/-! ## EN 1993-1-1:2005, axial compression -/

/-- Curve `b` at `λ = 1`: `χ = 0.5970`, so at least `0.5969`. -/
example : (0.5969 : ℝ) ≤ EN1993.chi .b 1 :=
  EN1993.le_chi (m := 1) .b (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])

/-- HEB 200, S355, weak axis, curve `c`, `L_cr = 4 m` (N, mm). The partial
factors `1` are test values, not a national choice. -/
def heb200 (N : ℚ) (p₁ p₂ p₃ : Prop) : EN1993.Compression where
  NEd := N
  area := 7808
  fy := 355
  young := 210000
  inertia := 20030000
  length := 4000
  curve := .c
  national := ⟨.france, ⟨"Englib tests", "invented", "1", "1", .none, .standard⟩, 1, 1⟩
  ClassAtMost3 := p₁
  CurveFromTable62 := p₂
  TorsionNotGoverning := p₃

/-- 1400 kN complies once the evidence is given (slenderness at most `1.034`). -/
example (p₁ p₂ p₃ : Prop) (h₁ : p₁) (h₂ : p₂) (h₃ : p₃) :
    EN1993.compressionRule.Complies (heb200 1400000 p₁ p₂ p₃) :=
  EN1993.Compression.complies _ (piSq := 98696 / 10000) (m := 1034 / 1000)
    (by norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
      EN1993.Curve.alpha, EN1993.plateau, piSqCertified]) h₁ h₂ h₃

/-- 1500 kN fails the same check. -/
example (p₁ p₂ p₃ : Prop) :
    ¬ (heb200 1500000 p₁ p₂ p₃).Check (98696 / 10000) (1034 / 1000) := by
  norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
    EN1993.Curve.alpha, EN1993.plateau, piSqCertified]

/-! ## Nuclear engineering, regulations as data -/

/-- `k = 0.9`, one source neutron: never more than ten neutrons. -/
example (t : ℕ) : Nuclear.generation (9 / 10 : ℚ) 1 0 t ≤ 10 := by
  have h := Nuclear.generation_le (k := (9 / 10 : ℚ)) (s := 1) (n₀ := 0) (m := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl t
  norm_num at h ⊢
  exact h

/-- `k_eff = 0.93`, uncertainty `0.01`, margin `0.05` (invented): within it. -/
example (p : Prop) (k : ℝ) : (⟨93 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- `k_eff = 0.95` with the same uncertainty and margin is not. -/
example (p : Prop) (k : ℝ) : ¬ (⟨95 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- 20 mSv in each of two Januaries is within 20 mSv per twelve calendar months, not per
thirteen months. -/
example : Nuclear.MonthsOK 12 .calendarMonths 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] ∧
    ¬ Nuclear.MonthsOK 12 .anyDay 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] := by
  decide +kernel

/-- The country is a parameter: France has a regulation, Italy has none yet. -/
example : (Nuclear.DoseRegulation.find? "FR" "code-travail-dose-v1").isSome ∧
    Nuclear.DoseRegulation.find? "IT" "code-travail-dose-v1" = none ∧
    (Country.parse? "IT").isSome ∧ (Country.parse? "XX") = none := by
  decide +kernel

/-! ## Reactor physics -/

/-- Two unknowns: `k` is exactly `3/2`, and a rough importance brackets it. -/
example : Nuclear.ImportanceBound (ι := Fin 2) (fun i j => if i = j then (2 : ℚ) else 0)
    (fun i j => if i = j then 1 else 2) (fun _ => 1) (3 / 2) (3 / 2) := by
  decide +kernel

/-- One group of precursors: positive reactivity, growing power. -/
example (D : Nuclear.Delayed (Fin 1)) : 0 < D.inhour 1 :=
  (D.inhour_pos_iff fun i => by linarith [D.decay_pos i]).mpr one_pos

/-- 1200 °C, 10 % and 0.5 % pass the United States limits; 1205 °C does not. -/
example (p q : Prop) : ∀ R ∈ Nuclear.CoolingRegulation.find? "US" "10-cfr-50.46-v1",
    Nuclear.CoolingResult.Check ⟨1200, 1 / 10, 1 / 200, p, q⟩ R ∧
    ¬ Nuclear.CoolingResult.Check ⟨1205, 1 / 10, 1 / 200, p, q⟩ R := by
  simp [Nuclear.CoolingRegulation.find?, Nuclear.coolingRegulations, Nuclear.CoolingResult.Check,
    Nuclear.CoolingRegulation.Within, Nuclear.celsius, Country.unitedStates]
  norm_num

/-- Uncertainty `0.003` covers the worst bias of the published benchmarks. -/
example : Nuclear.worstBias Nuclear.fastBenchmarks ≤ 3 / 1000 := by
  rw [Nuclear.worstBias_fastBenchmarks]; norm_num

/-- The French design guide is a recommendation; the dose articles are binding. -/
example : (Nuclear.coreDesignRegulations.all fun R => R.voidRef.force == .recommendation) ∧
    (Nuclear.doseRegulations.all fun R => R.limits.all fun c => c.ref.force == .binding) := by
  decide +kernel

/-- Feedback with negative coefficients: one balanced power, at `P = 1`. -/
example (P : ℝ) :
    (⟨3, -1, -1, -1, id, id, id⟩ : Nuclear.Feedback).reactivity P < 0 ↔ 1 < P := by
  refine Nuclear.Feedback.reactivity_neg_iff _ (Nuclear.Feedback.reactivity_strictAnti _
    (by norm_num) (by norm_num) (by norm_num) strictMono_id monotone_id monotone_id) ?_
  norm_num [Nuclear.Feedback.reactivity]

/-- Fuel: stock 100, one per unit energy, conversion `1/2`, power 2: 50 units of time to 50. -/
example : (⟨100, 1, 1 / 2, 2⟩ : Nuclear.FuelUse ℚ).cycleLength 50 = 50 := by
  norm_num [Nuclear.FuelUse.cycleLength, Nuclear.FuelUse.netRate]

/-! ## Range of validity, plant -/

/-- Tests at 2 and 5: 4 is in range, 6 is refused, and so is a missing parameter. -/
example : Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 6)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("f", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [] := by
  decide +kernel

/-- Four trains of which two are needed survive a single failure; two of two do not. -/
example : Redundancy.SingleFailure (C := Fin 4) (Redundancy.atLeast 2) ∧
    ¬ Redundancy.SingleFailure (C := Fin 2) (Redundancy.atLeast 2) := by
  unfold Redundancy.SingleFailure
  rw [Redundancy.tolerates_atLeast_iff (by simp), Redundancy.tolerates_atLeast_iff (by simp)]
  simp

/-- A thick vessel is refused even at low stress. -/
example : (⟨1, 100, 5⟩ : Pressure.Vessel).Check 10 30 ∧
    ¬ (⟨1, 100, 50⟩ : Pressure.Vessel).Check 10 30 := by
  decide +kernel

/-- Invented store: 80 units at one unit per hour cover 72 hours, 70 do not. -/
example : (⟨80, 1⟩ : Nuclear.Store).Covers 72 ∧ ¬ (⟨70, 1⟩ : Nuclear.Store).Covers 72 := by
  decide +kernel

/-! ## Lattices, steam generator, containment, pressure equipment -/

/-- A use between the two lattices is accepted; power reactor enrichment is refused. -/
example : (⟨Nuclear.latticeCode, Nuclear.latticePoint (82 / 100),
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) ∧
    ¬ (⟨Nuclear.latticeCode, [("enrichment", 4), ("pelletDiameter", 52578 / 100000),
      ("pitch", 82 / 100), ("temperature", 25), ("boron", 0)],
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) := by
  decide +kernel

/-- Invented steam generator: accepted in the tested range, refused outside it. -/
example : (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 3)] 300 ∧
    ¬ (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 6)] 300 := by
  decide +kernel

/-- Invented containment: accepted in the tested range, refused outside it. -/
example : (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 400)] 1000 400 400 ∧
    ¬ (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 500)] 1000 400 400 := by
  decide +kernel

/-- Invented steels: 50 J is enough at 590 MPa and not at 600 MPa. -/
example : ∀ R ∈ Nuclear.materialRegulations,
    R.Holds ⟨22 / 100, 50, 590⟩ ∧ ¬ R.Holds ⟨22 / 100, 50, 600⟩ := by
  decide +kernel

/-- Invented circuit: a test at 1.2 times the design pressure passes, 1.19 does not. -/
example : ∀ R ∈ Nuclear.circuitRegulations,
    R.Check ⟨100, 100, 100, 105, 115, 120, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ ∧
    ¬ R.Check ⟨100, 100, 100, 105, 115, 119, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ := by
  decide +kernel

/-! ## Reference data -/

/-- Between the rod experiments: accepted. Enrichment 5 % or too much boron: refused. -/
example :
    let use (e b : ℚ) : Nuclear.Application := ⟨Nuclear.rodCode,
      [("enrichment", e), ("fissionEnergy", 3 / 10), ("pitch", 13 / 10), ("waterToFuel", 18 / 10),
        ("hydrogenToFissile", 120), ("boron", b)], ⟨9 / 10, 2 / 100, 5 / 100, True, 0⟩⟩
    (use 4 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 5 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 4 3000).Check (Nuclear.rodValidation (5 / 1000) 2) := by
  decide +kernel

/-- The building of the tests is in range; one ten times larger is refused. -/
example :
    Validity.InHull Nuclear.cvtrRange [("volume", Nuclear.cvtrVolume), ("steam", 7600)] ∧
    ¬ Validity.InHull Nuclear.cvtrRange
      [("volume", 10 * Nuclear.cvtrVolume), ("steam", 7600)] := by
  decide +kernel

/-- 1200 °C: within the American limit, not below the French one. -/
example : ∀ R ∈ Nuclear.coolingRegulations,
    (⟨1200, 1 / 10, 1 / 200, True, True⟩ : Nuclear.CoolingResult).Check R ↔
      R.country = .unitedStates := by
  decide +kernel

end Englib.Tests

/-! ## Beams and frames -/

/-- Invented timber beam (N, mm): accepted at 10 N/mm², refused at 5 N/mm². -/
example :
    let beam (stress : ℚ) : Beam.Design :=
      ⟨.simple, 4000, 2, 1000, 11000, 200000000 / 3, 100, stress, 16⟩
    (beam 10).Check ∧ ¬ (beam 5).Check := by
  decide +kernel

/-- The check is about beams that exist, and bounds their deflection. -/
example (d : Beam.Design) (h : d.Check) (hs : d.support = .cantilever) :
    ∃ v s M V : ℝ → ℝ,
      Beam.Cantilever (d.modulus * d.inertia) d.span d.uniform d.point v s M V ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ d.span → v x ≤ d.deflection := by
  obtain ⟨v, s, M, V, hb⟩ := Beam.exists_cantilever (d.modulus * d.inertia) d.span d.uniform d.point
  have hf : (0 : ℝ) < d.fibre := by exact_mod_cast h.1.2.2.2.2.2
  exact ⟨v, s, M, V, hb, fun x h0 hx =>
    (Beam.Design.cantilever_ok h hs hb h0 hx (y := 0) (by simpa using hf.le)).2⟩

/-- A cantilever of length 10 with the load 8 at its end: the fixing moment is 80. -/
example :
    let F : Frame 2 1 := ⟨![0, 10], ![0, 0], ![0], ![1]⟩
    let s (m : ℚ) : Frame.State 2 1 := ⟨![0], ![8], ![m], ![0], ![0, 0], ![8, -8], ![m, 0]⟩
    F.Equilibrium (s 80) ∧ ¬ F.Equilibrium (s 79) ∧
      F.StrengthOK (s 80) ⟨![1], ![8], ![80], ![0]⟩ ∧
      ¬ F.StrengthOK (s 80) ⟨![1], ![8], ![79], ![0]⟩ := by
  decide +kernel

/-! ## Pumps and heat exchangers -/

/-- Invented heat exchanger: accepted in the tested range, refused outside it or for too much
heat. -/
example :
    let x : Thermal.Exchanger := ⟨.counter, 10, 8, 15, 90, 20⟩
    let tests : List Validity.Point := [[("hot", 60)], [("hot", 100)]]
    x.Check tests [("hot", 90)] 300 ∧ ¬ x.Check tests [("hot", 120)] 300 ∧
      ¬ x.Check tests [("hot", 90)] 450 := by
  decide +kernel

/-- The check is about temperatures that exist. -/
example (x : Thermal.Exchanger) (tests : List Validity.Point) (use : Validity.Point) (n : ℚ)
    (hc : x.Check tests use n) :
    ∃ h c : ℝ → ℝ, Thermal.Exchange x.arrangement x.hotFlow x.coldFlow x.conductance h c ∧
      (n : ℝ) ≤ x.hotFlow * (h 0 - h 1) := by
  have h2 : (0 : ℝ) < x.coldFlow := by exact_mod_cast hc.2.1.2.1
  have h3 : (0 : ℝ) < x.conductance := by exact_mod_cast hc.2.1.2.2.1
  obtain ⟨h, c, e, hh, hk⟩ :=
    Thermal.exists_exchange x.arrangement (H := x.hotFlow) h2 h3 x.hot x.cold
  exact ⟨h, c, e, Thermal.Exchanger.needed_le_heat hc le_rfl e hh hk⟩

/-- Invented pump: accepted in the tested range; refused outside it, with a weak motor, and with
too little suction head. -/
example :
    let p (motor required : ℚ) : Fluid.Pump :=
      ⟨10, 1, 0, 1, 2, 0, 5, 1, required, 0, 1, 1 / 2, motor, 1, 2⟩
    let tests : List Validity.Point := [[("flow", 1)], [("flow", 3)]]
    (p 36 1).Check tests [] ∧ ¬ (p 36 1).Check [[("flow", 1)], [("flow", 3 / 2)]] [] ∧
      ¬ (p 35 1).Check tests [] ∧ ¬ (p 36 2).Check tests [] := by
  decide +kernel

/-! ## Circuits -/

/-- A source of 3 V feeds resistances of 1 and 2 ohm: the current is 1 A, and not 2 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![1, 2], ![0, 0], ![3, 0], ![0, 0],
        ![0, 0], ![0, 0]⟩
    let s (i : ℚ) : C.State := ⟨![0, 2], ![0, 0], ![i, i], ![0, 0]⟩
    C.Solves (s 1) ∧ ¬ C.Solves (s 2) := by
  decide +kernel

/-- Alternating current: 5 V across the resistance 3 and the reactance 4 gives 1 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![3, 1], ![4, 0], ![4, 0], ![4, 0],
        ![0, 0], ![0, 0]⟩
    C.Solves ⟨![0, 1], ![0, 0], ![1, 1], ![0, 0]⟩ := by
  decide +kernel

/-- Charging a capacitor: after 9 time constants at most a tenth of the distance is left. -/
example {y : ℝ → ℝ} (h : Transient.FirstOrder 1 1 y) (h0 : y 0 = 0) : |y 9 - 1| ≤ 1 / 10 := by
  refine h.settled one_pos (by norm_num) ?_
  rw [h0]
  norm_num

/-! ## Strength, fatigue, cracks, soil, channels, reliability, loans -/

/-- Invented fatigue curve: accepted in the tested range, refused outside it and for too much
damage. -/
example :
    let c : Fatigue.Curve := ⟨1000, 2⟩
    let tests : List Validity.Point := [[("stress", 1)], [("stress", 10)]]
    Fatigue.Check c tests [] [(5, 20), (2, 100)] 1 ∧ ¬ Fatigue.Check c tests [] [(11, 1)] 1 ∧
      ¬ Fatigue.Check c tests [] [(5, 20), (2, 100)] (8 / 10) := by
  decide +kernel

/-- Invented crack: 10 is enough toughness, 5 is not. -/
example : (⟨1, 100, 1 / 400, 10⟩ : Fracture.Crack).Check ∧
    ¬ (⟨1, 100, 1 / 400, 5⟩ : Fracture.Crack).Check := by
  decide +kernel

/-- Invented wall: a light one slides. -/
example : (⟨1 / 3, 18, 4, 200, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check ∧
    ¬ (⟨1 / 3, 18, 4, 100, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check := by
  decide +kernel

/-- A hydraulic jump from depth 1 to depth 2: the critical depth cubed is 3. -/
example : OpenChannel.energy (2 : ℚ) 2 = 3 ∧ (1 : ℚ) ^ 2 / 2 + 3 / 1 = 2 ^ 2 / 2 + 3 / 2 := by
  decide +kernel

/-- Voting with bad parts is worse than one part. -/
example : Reliability.twoOfThree (4 / 10 : ℚ) < 4 / 10 ∧
    9 / 10 < Reliability.twoOfThree (9 / 10 : ℚ) := by
  decide +kernel

/-- A loan of 100 at 10 % is repaid by two payments of 1210 / 21. -/
example : Loan.payment (100 : ℚ) (1 / 10) 2 = 1210 / 21 ∧
    Loan.balance (100 : ℚ) (1 / 10) (1210 / 21) 2 = 0 := by
  decide +kernel

/-- An ideal turbine exists: wind 3, rotor 2, behind 1, at the Betz limit. -/
example : ∃ w : Wind.Turbine ℚ, w.power = 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) :=
  ⟨⟨1, 1, 3, 2, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩

/-! ## Turbulent pipes, water in soil, lines -/

/-- Invented pipe: accepted in the tested range, refused outside it and for too much loss. -/
example :
    let p (speed allowed : ℚ) : Fluid.TurbulentPipe :=
      ⟨1 / 50, 100, 1, 1 / 1000, speed, 1 / 1000, 10, allowed⟩
    let tests : List Validity.Point :=
      [[("reynolds", 500), ("roughness", 1 / 1000)], [("reynolds", 3000), ("roughness", 1 / 100)]]
    (p 2 1).Check tests [] ∧ ¬ (p 4 10).Check tests [] ∧ ¬ (p 2 (1 / 10)).Check tests [] := by
  decide +kernel

/-- Two equal layers with permeabilities 1 and 3: 3/2 across and 2 along. -/
example : Geotech.acrossLayers ![(1 : ℚ), 3] ![1, 1] = 3 / 2 ∧
    Geotech.alongLayers ![(1 : ℚ), 3] ![1, 1] = 2 := by
  decide +kernel

/-- A line of resistance 1 and reactance 2, with 10 at the far end and the current 1. -/
example : PowerLine.IsFlow (1 : ℚ) 2 10 1 0 11 2 := ⟨by norm_num, by norm_num⟩

/-! ## Drift, footings, heating, separation, storage -/

/-- A shrinking state is accepted; a growing one is refused. -/
example :
    let c (a : ℚ) : Drift.Loop 1 :=
      ⟨fun _ _ => a, fun _ _ => 1 / 10, ![1 / 4], ![1], ![1], ![1]⟩
    (c (1 / 2)).Check ∧ ¬ (c 1).Check := by
  decide +kernel

/-- Footing: accepted; refused for a load that lifts one side. -/
example :
    let f (moment : ℚ) : Geotech.Footing 1 := ⟨2, 2, 600, moment, 250, ![2], ![20000], 1 / 10⟩
    (f 50).Check ∧ ¬ (f 250).Check := by
  decide +kernel

/-- Heating: accepted; refused when too weak. -/
example :
    let h (heating : ℚ) : Building.House :=
      ⟨20, 0, [⟨10, 1 / 10, 1 / 10, [(1 / 10, 1 / 10)]⟩], 1, heating, 15⟩
    (h 200).Check ∧ ¬ (h 100).Check := by
  decide +kernel

/-- Equal parts of substances with numbers 2 and 1/2: half becomes vapour. -/
example :
    let c (lo hi : ℚ) : Flash.Feed 2 := ⟨![1 / 2, 1 / 2], ![2, 1 / 2], lo, hi⟩
    (c (1 / 2) (1 / 2)).Check ∧ ¬ (c (3 / 5) 1).Check := by
  decide +kernel

/-- Storage: accepted; refused when the battery starts too empty. -/
example :
    let p (start : ℚ) : Storage.Plant :=
      ⟨1 / 2, 1, start, 1, 10, 4, 4, 0, [⟨0, 1, 0, 0, 1⟩, ⟨3, 1, 0, 2, 0⟩]⟩
    (p 2).Check ∧ ¬ (p 1).Check := by
  decide +kernel

/-! ## Tolerances, concrete, planning, barges -/

/-- Two parts: accepted; refused with twice the tolerance. -/
example :
    let c (t : ℚ) : Uncertainty.Stack 2 := ⟨![1, -1], ![10, 9], ![t, t], 1 / 2, 3 / 2⟩
    (c (1 / 4)).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Concrete: accepted; refused when there is so much steel that the concrete fails first. -/
example :
    let c (steel : ℚ) : Concrete.Section :=
      ⟨300, 500, steel, 435, 200000, 20, 4 / 5, 7 / 2000, 200000000⟩
    (c 1200).Check ∧ ¬ (c 5000).Check := by
  decide +kernel

/-- Plan of two tasks in a row: accepted; refused when they overlap. -/
example :
    let p : Industrial.Project 2 := ⟨![2, 3], [(0, 1)]⟩
    p.Check ![0, 2] 5 [0, 1] ∧ ¬ p.Check ![0, 1] 4 [0, 1] := by
  decide +kernel

/-- Barge: accepted; refused when its load is too high. -/
example :
    let b (centre : ℚ) : Floating.Barge := ⟨20, 10, 3, 400000, centre, 1000, 1 / 5, 1⟩
    (b 2).Check ∧ ¬ (b 5).Check := by
  decide +kernel

/-! ## Cables, storeys, electronics, queues, quality, doses -/

/-- Cable: accepted; refused when too weak. -/
example :
    let c (strength : ℚ) : Cable.Design := ⟨100, 10, 2000, strength, 7⟩
    (c 2200).Check ∧ ¬ (c 2000).Check := by
  decide +kernel

/-- Two floors: accepted; refused when the lower storey is too soft. -/
example :
    let b (k : ℚ) : Seismic.Building :=
      ⟨2, fun _ => 1, fun i => if i = 0 then k else 10, fun _ => 2, fun _ => 1 / 5⟩
    (b 10).Check ∧ ¬ (b 9).Check := by
  decide +kernel

/-- XOR in two ways: accepted; refused against a single NAND. -/
example :
    let x : Logic.Circuit := ⟨[(0, 1), (0, 2), (1, 2), (3, 4)], [5]⟩
    let y : Logic.Circuit := ⟨[(0, 0), (1, 1), (0, 3), (2, 1), (4, 5)], [6]⟩
    (⟨2, x, y⟩ : Logic.Pair).Check ∧ ¬ (⟨2, x, ⟨[(0, 1)], [2]⟩⟩ : Logic.Pair).Check := by
  decide +kernel

/-- Amplifier: accepted; refused when its own gain is too small. -/
example :
    let c (alone : ℚ) : Amplifier.Design := ⟨alone, 990, 1010, 8910, 9090, 97 / 10, 103 / 10⟩
    (c 100000).Check ∧ ¬ (c 50).Check := by
  decide +kernel

/-- Waiting line: accepted; refused with fewer places. -/
example :
    let c (places : ℕ) : Queue.Line := ⟨8, 10, places, 3 / 100⟩
    (c 10).Check ∧ ¬ (c 5).Check := by
  decide +kernel

/-- Sampling plan: accepted; refused when too many bad parts are allowed. -/
example :
    let c (allowed : ℕ) : Quality.Plan := ⟨10, allowed, 1 / 100, 1 / 20, 1 / 2, 1 / 10⟩
    (c 1).Check ∧ ¬ (c 4).Check := by
  decide +kernel

/-- Doses: accepted; refused when too large. -/
example :
    let c (dose : ℚ) : Dosing.Plan := ⟨dose, 2 / 5, 3 / 5, 3, 6, 25⟩
    (c 10).Check ∧ ¬ (c 12).Check := by
  decide +kernel

/-! ## Grids, springs, joints, controllers, chemistry -/

/-- One line and a load: accepted; refused when its limit is too low. -/
example :
    let c (limit : ℚ) : ACGrid.Case 2 :=
      ⟨⟨⟨[⟨0, 1, by decide⟩]⟩, fun _ => 0, fun _ => 1 / 10⟩, ⟨![1, 1], ![0, -1 / 10]⟩,
        ![0, -1], ![0, 1 / 10], ![true, false], 1 / 10, 9 / 10, 11 / 10, fun _ => limit⟩
    (c 2).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Spring: accepted; refused with a thin wire. -/
example :
    let c (wire : ℚ) : Spring.Design := ⟨200, 30, wire, 8, 80000, 6 / 5, 400, 30⟩
    (c 4).Check ∧ ¬ (c 3).Check := by
  decide +kernel

/-- Two bolts: accepted; refused with a larger moment. -/
example :
    let c (m : ℚ) : Group.Joint 2 ℚ := ⟨![1, 1], ![-1, 1], ![0, 0], 2, 0, m⟩
    (c 2).Check 2 ∧ ¬ (c 4).Check 2 := by
  decide +kernel

/-- Controller: accepted; refused when it adds up the error too fast. -/
example :
    let c (ki : ℚ) : PID.Loop := ⟨1, 2, 1 / 2, 2, 20, ki, 5⟩
    (c 10).Check ∧ ¬ (c 100).Check := by
  decide +kernel

/-- `A = B` with constant 1 stops halfway: accepted; refused with a bracket that misses it. -/
example :
    let c (hi : ℚ) : Equilibrium.Bracket 2 := ⟨![1, 0], ![1, 0], ![0, 1], 1, 2 / 5, hi⟩
    (c (3 / 5)).Check ∧ ¬ (c (9 / 20)).Check := by
  decide +kernel

/-- Column: accepted; refused with fewer stages. -/
example :
    let c (stages : ℕ) : Distillation.Column :=
      ⟨⟨5 / 2, 2, 1 / 2, 95 / 100, 1 / 2, 5⟩, stages⟩
    (c 11).Check ∧ ¬ (c 8).Check := by
  decide +kernel

/-! ## Cars, routes, risk -/

/-- Car: accepted; refused when it is too fast. -/
example :
    let c (speed : ℚ) : Braking.Design := ⟨speed, 3 / 2, 5, 45⟩
    (c 14).Check ∧ ¬ (c 28).Check := by
  decide +kernel

/-- Route with a detour that is shorter: accepted; the direct link is refused. -/
example :
    let g : Routing.Network := ⟨[(0, 1, 4), (0, 2, 1), (2, 1, 2)]⟩
    let p : ℕ → ℚ := fun i => if i = 1 then 3 else if i = 2 then 1 else 0
    g.Check [(0, 2, 1), (2, 1, 2)] 0 1 p ∧ ¬ g.Check [(0, 1, 4)] 0 1 p := by
  decide +kernel

/-- Two pumps: accepted; refused when one alone causes the accident. -/
example :
    let c (causes : List (Finset (Fin 2))) : Risk.Study 2 :=
      ⟨![1 / 100, 1 / 100], causes, 1 / 10000⟩
    (c [{0, 1}]).Check ∧ ¬ (c [{0}, {1}]).Check := by
  decide +kernel

/-- Bill: accepted; refused with a smaller budget. -/
example :
    let c (budget : ℚ) : Quantities.Bill 2 := ⟨![120, 85 / 2], ![140, 1150], budget⟩
    (c 70000).Check ∧ ¬ (c 60000).Check := by
  decide +kernel

/-- The car slides before it tips, for exact numbers. -/
example : Cornering.Upright (10 : ℚ) 50 (3 / 2) (1 / 2) 20 :=
  Cornering.upright_of_grips (μ := 4 / 5) (by norm_num [Cornering.Grips]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## Everyday models -/

-- 10 modules of 45 V on a cold day under a 1000 V inverter limit: 22 fit, 23 do not.
example : Photovoltaic.maxSeries 1000 45 = 22 := by decide +kernel

-- A 12-bit converter over 4.096 V: 1 mV steps.
example : Quantizer.lsb (4096 / 1000) 12 = 1 / 1000 := by norm_num [Quantizer.lsb]

-- A part 120 mm high in 0.2 mm layers: 600 layers.
example : Additive.layers 120 (2 / 10) = 600 := by decide +kernel

-- Boxes of 10 kg with a strength of 300 kg and a safety factor of 3: a stack of 11.
example : Packaging.maxStack 300 3 10 = 11 := by decide +kernel

-- Methane CH₄ needs 2 moles of O₂.
example : Combustion.oxygen (1 : ℚ) 4 0 = 2 := by norm_num [Combustion.oxygen]

-- The prismoidal formula and the integral agree for a cut with areas 10, 14, 22 m² over 20 m.
example : Earthwork.prismoidal (20 : ℚ) 10 14 22 = 20 * (10 + 4 * 14 + 22) / 6 := rfl

-- A camp of 1000 people with 250 people per tap needs 4 taps.
example : WaterSupply.taps 1000 250 = 4 := by decide +kernel

-- A 20-year bond paying 5 % at a 5 % yield is worth its face value.
example : Bond.price ((5 / 100) * 1000 : ℚ) 1000 (5 / 100) 20 = 1000 :=
  Bond.price_par (by norm_num) 20

-- A window of 21 frames keeps a link with a = 10 fully busy.
example : Window.utilization (21 : ℚ) 10 = 1 := by norm_num [Window.utilization]

-- One erlang of traffic on two lines: one call in five is blocked (Erlang B tables: 0.2).
example : ErlangB.blocking (1 : ℚ) 2 = 1 / 5 := by norm_num [ErlangB.blocking]

-- A duct box and a beam box that touch on all three axes clash; moved 1 m up, they do not.
example :
    let duct : Clash.Box ℚ := ⟨![0, 0, 3], ![10, 1/2, 7/2]⟩
    let beam : Clash.Box ℚ := ⟨![4, 0, 13/4], ![5, 8, 4]⟩
    let beamUp : Clash.Box ℚ := ⟨![4, 0, 17/4], ![5, 8, 5]⟩
    Clash.Overlap duct beam ∧ ¬ Clash.Overlap duct beamUp := by
  decide +kernel

-- A 1 m square has twice its area equal to 2 by the shoelace formula.
example : Shoelace.twiceArea (n := 4) (![0, 1, 1, 0] : Fin 4 → ℚ) ![0, 0, 1, 1] = 2 := by
  decide +kernel

-- The guard opens while the motor runs: the next scan stops it.
example : (Interlock.step ⟨true, true⟩ ⟨false, false, false⟩).running = false := rfl

-- A 3 m floor-to-floor height with risers of at most 18 cm needs 17 risers.
example : Stair.risers 3 (18 / 100) = 17 := by
  unfold Stair.risers
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- 40 % availability, 90 % performance, 95 % quality: OEE is 34.2 %.
example : OEE.oee (4 / 10 : ℚ) (9 / 10) (95 / 100) = 342 / 1000 := by norm_num [OEE.oee]

-- Fixed cost 12000, price 50, variable cost 20: break-even at 400 units.
example : BreakEven.quantity (50 : ℚ) 20 12000 = 400 := by norm_num [BreakEven.quantity]

-- 20 tex yarn is 180 denier.
example : Yarn.denier (20 : ℚ) 1000 = 9 * Yarn.tex 20 1000 := Yarn.denier_eq _ _

-- Grain of 1000 kg at 20 % moisture dried to 14 %: 1000 × 0.06 / 0.86 = 3000/43 kg of water.
example : Drying.removed (1000 : ℚ) (20 / 100) (14 / 100) = 3000 / 43 := by
  norm_num [Drying.removed, Drying.dried]

-- PERT estimate of 2, 4 and 12 days: (2 + 16 + 12) / 6 = 5 days.
example : Estimate.mean (2 : ℚ) 4 12 = 5 := by norm_num [Estimate.mean, Estimate.modeWeight]

-- A lagoon with k = 0.2 per day and 10 days of detention cuts 90 mg/L to 30 mg/L.
example : Lagoon.out (90 : ℚ) (2 / 10) 10 = 30 := by norm_num [Lagoon.out]

-- A bridge of 120, 120, 350, 350 Ω is balanced.
example : Wheatstone.out (5 : ℚ) 120 120 350 350 = 0 := by norm_num [Wheatstone.out]

-- 6 decimal reductions leave 1 of a million spores.
example : Sterilization.survivors (1000000 : ℚ) 6 = 1 := by norm_num [Sterilization.survivors]

-- A sensor reads 4 at 0 °C and 20 at 100 °C: a reading of 12 is 50 °C.
example : Calibration.value (4 : ℚ) 0 20 100 12 = 50 := by norm_num [Calibration.value]

-- Porosity 0.4 gives the void ratio 2/3.
example : Packing.voidRatio (4 / 10 : ℚ) = 2 / 3 := by norm_num [Packing.voidRatio]

-- 20 km at 10 km/h against a current of 2 km/h takes 2.5 h.
example : Passage.time (20 : ℚ) 10 (-2) = 5 / 2 := by norm_num [Passage.time]

-- K u = f with K = [4 1; 1 4], f = (5, 5). A solver answers (0.99, 1). With R the inverse of the
-- diagonal, the rows of 1 − R K add up to 1/4 and R (f − K v) is at most 1/100: the answer is
-- within (1/100) / (3/4) = 1/75 of the exact solution.
example (u : Fin 2 → ℚ) (hu : Matrix.mulVec !![(4 : ℚ), 1; 1, 4] u = ![5, 5]) (i : Fin 2) :
    |u i - ![99 / 100, 1] i| ≤ 1 / 75 := by
  have h := VerifiedSolve.error_bound (R := !![1 / 4, 0; 0, 1 / 4]) (q := 1 / 4) (ρ := 1 / 100)
    (v := ![99 / 100, 1])
    (by
      intro i
      fin_cases i <;> simp [Matrix.one_apply, Fin.sum_univ_two])
    (by norm_num) hu
    (by
      intro i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num) i
  convert h using 1
  norm_num

-- One bar of capacity 10 holding the load p = 1: the load factor 10 is static, and stretching
-- the bar is a mechanism with factor 10, so the collapse factor is exactly 10.
example : LimitAnalysis.Static !![(1 : ℚ)] ![10] ![1] 10 ![10] := by
  refine ⟨?_, fun k => ?_⟩
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · fin_cases k
    simp

example : LimitAnalysis.dissipation !![(1 : ℚ)] ![10] ![1] / dotProduct ![(1 : ℚ)] ![1] = 10 := by
  simp [LimitAnalysis.dissipation, Matrix.vecMul, dotProduct]

-- Dead load 40 (factor 1 to 1.35) and live load −10 (factor 0 to 1.5): the worst sum is 54.
example : Envelope.worst ![(1 : ℚ), 0] ![135 / 100, 15 / 10] ![40, -10] = 54 := by
  simp [Envelope.worst, Fin.sum_univ_two]
  norm_num

-- A strength between 230 and 250 times a factor between 0.9 and 1.1 lies between 207 and 275.
example : Interval.mul (⟨230, 250⟩ : Interval ℚ) ⟨9 / 10, 11 / 10⟩ = ⟨207, 275⟩ := by
  simp [Interval.mul]
  norm_num

-- The formula 2 x + 1 with x between 1 and 3 lies between 3 and 7.
example : Formula.enclose #[⟨1, 3⟩]
    (.add (.mul (.const 2) (.var 0)) (.const 1)) = some ⟨3, 7⟩ := by
  simp [Formula.enclose, Interval.mul, Interval.add, Interval.const]
  norm_num

-- The matrix [[2, 1], [1, 2]] is positive definite: L = [[1, 0], [1/2, 1]], D = (2, 3/2).
example : Stability.LDLCert (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) !![1, 0; 1 / 2, 1]
    ![2, 3 / 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

-- The square root of an input in its range lies below the end of the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sqrt (.var 0)) = some I) : Real.sqrt (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- e lies between the two computed fractions.
example : (ExpBounds.expLo 1 : ℝ) ≤ Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ExpBounds.expHi 1 :=
  ⟨ExpBounds.expLo_le 1, ExpBounds.le_expHi 1⟩

-- x² − 2 changes sign between 1 and 2, so it has a root there (√2).
example : ∃ t ∈ Set.Icc (1 : ℝ) 2,
    Formula.eval (Function.update (fun _ => 0) 0 t) (.sub (.pow (.var 0) 2) (.const 2)) = 0 := by
  refine Formula.exists_root (box := #[⟨1, 2⟩]) (I := ⟨-1, 2⟩) (by norm_num) ?_ ?_ ?_
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.enclose, Formula.powI, Formula.powMul, Interval.mul, Interval.sub,
      Interval.const]
    norm_num
  · left
    norm_num [Formula.eval]

-- π lies between the two fractions of `TrigBounds`.
example : (TrigBounds.piLo : ℝ) < Real.pi ∧ Real.pi < TrigBounds.piHi :=
  ⟨TrigBounds.piLo_lt, TrigBounds.lt_piHi⟩

-- The sine of an input in its range lies in the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sin (.var 0)) = some I) : Real.sin (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- The derivative of x² in x is 2 x (written by the rules as (1 + 1) x¹ · 1).
example : Formula.diff 0 (.pow (.var 0) 2) =
    .mul (.mul (.const 2) (.pow (.var 0) 1)) (.const 1) := by
  simp [Formula.diff]
  norm_num

-- A positive definite matrix gives at most one solution.
example (M : Matrix (Fin 2) (Fin 2) ℚ) (h : Stability.PosDef M) (u v : Fin 2 → ℚ)
    (e : M.mulVec v = M.mulVec u) : v = u :=
  h.eq_of_mulVec_eq e

-- A value read from a table on [a, b] lies between the computed lowest and highest values.
example (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    Table.rangeLo [((0 : ℚ), (2 : ℚ)), (1, 4)] (0 : ℝ) 1 ≤
      Table.interp [((0 : ℚ), (2 : ℚ)), (1, 4)] t :=
  Table.rangeLo_le (by decide) ht.1 ht.2

-- A table of two inputs: rows at y = 0 (values 0 to 2) and y = 1 (values 4 to 6). On the whole
-- square the computed range is [0, 6], and at (1/2, 1/2) the value is 1 + 2 = 3.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 1⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (0, 6)
#guard (Table2.interp [((0 : ℚ), [((0 : ℚ), (0 : ℚ)), (1, 2)]), (1, [(0, 4), (1, 6)])]
    (1 / 2 : ℚ) (1 / 2)) = 3
-- Its slopes on the square: along x every row rises by 2 (slope 2), along y the rows differ by
-- 4 (slope between 4 − 2 = 2 and 6 − 0 = 6, from the row ranges).
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 0 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 2)
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 1 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 6)
-- Read outside its rows (y up to 2), the table is refused.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 2⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).isNone

-- x (1 − x) ≤ 0.2501 on [0, 1] (true highest value 0.25). With the plain range alone this needs
-- about 5000 pieces; with the mean-value range 256 pieces (split 8) are enough.
-- Advice on y = 2 x with the limit y ≤ 10: at x = 6 the fix is x at most 5 (−16.7%); at x = 4
-- the room before the limit is +25% (to 5).
#guard ((Englib.Cert.adviseFail (fun xs => 2 * xs.getD 0 0) #[("x", 6)] 10 true).splitOn
  "x at most 5 (-16.7%)").length == 2
#guard ((Englib.Cert.adviseOk (fun xs => 2 * xs.getD 0 0) #[("x", 4)] 10 true).splitOn
  "x +25% (to 5)").length == 2

-- Margins and fixes are rounded to 3 significant digits, down or up.
#guard Englib.Cert.niceDown (123456 / 1000) = 123 && Englib.Cert.niceUp (123456 / 1000) = 124 &&
  Englib.Cert.sigDown (-2 / 3) = -667 / 1000

#guard (Englib.Cert.verifyRobustJson
  "{\"kind\": \"robust\", \"formula\": {\"op\": \"mul\", \"args\": [{\"input\": 0},
    {\"op\": \"sub\", \"args\": [{\"const\": {\"num\": 1, \"den\": 1}}, {\"input\": 0}]}]},
    \"inputs\": [{\"name\": \"x\", \"lo\": {\"num\": 0, \"den\": 1},
    \"hi\": {\"num\": 1, \"den\": 1}}], \"high\": {\"num\": 2501, \"den\": 10000},
    \"split\": 8}").isOk
-- x − x on [0, 1]: the plain range is [−1, 1], the mean-value range is exactly 0.
#guard (Formula.mvEnclose #[⟨0, 1⟩] (.sub (.var 0) (.var 0))).map (fun I => (I.lo, I.hi)) =
  some (0, 0)

-- x / (x + 1) on [0, 1]: its slope 1 / (x + 1)² is above 0, but the plain slope range has 0 in
-- it (x appears twice). Cutting the box into pieces shows the sign.
#guard (Formula.slope #[⟨0, 1⟩] 0 (.div (.var 0) (.add (.var 0) (.const 1)))).map
  (fun S => decide (0 < S.lo)) = some false
#guard Formula.monoSplit (.div (.var 0) (.add (.var 0) (.const 1))) 0 true 6 #[⟨0, 1⟩]

-- A formula with a slope range above 0 strictly grows: here 2 t + 1 on [0, 1].
example (x0 : ℕ → ℝ) : StrictMonoOn
    (fun t => Formula.eval (Function.update x0 0 t) (.add (.mul (.const 2) (.var 0)) (.const 1)))
    (Set.Icc 0 1) := by
  refine Formula.strictMonoOn_of_slope (box := #[⟨0, 1⟩]) (S := ⟨2, 2⟩) ?_ ?_ (by norm_num)
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.slope, Formula.enclose, Interval.add, Interval.mul, Interval.const]

-- With no Lipschitz bound, the Grönwall bound is the start error plus the defect times the time.
example : Englib.ODECheck.gbUp (1 / 10) 0 (1 / 100) 2 = 3 / 25 := by
  norm_num [Englib.ODECheck.gbUp]

-- The Grönwall bound is at most its exact upper bound.
example : gronwallBound ((1 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ≤
    Englib.ODECheck.gbUp 1 (1 / 2) (1 / 10) 1 :=
  Englib.ODECheck.gronwallBound_le_gbUp (by norm_num) (by norm_num)

-- Rounding up never lowers a bound.
example : (1 / 3 : ℚ) ≤ Englib.Cert.roundUp (1 / 3) := Englib.Cert.le_roundUp _

-- x' = 1 from x = 0 over one second, below 2: the path (0, 1) is exact.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 2, \"den\": 1}]}").isOk
-- The same path, claimed to stay below 1/2: refused.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 1, \"den\": 2}]}").isOk

-- With a rate below 0 the bound shrinks: from 1, at rate -1 with no defect, after time 1 it is
-- below 1/2 (e^(-1) ≈ 0.37).
#guard decide (Englib.ODECheck.gbUp 1 (-1) 0 1 < 1 / 2)

-- x' = -x from 1 over one second, path (1, 2/5): every solution stays above 0 (true value 0.37).
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"neg\", \"args\": [{\"input\": 0}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 4},
    {\"num\": 1, \"den\": 2}, {\"num\": 3, \"den\": 4}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 1, \"den\": 1}], [{\"num\": 7788, \"den\": 10000}],
    [{\"num\": 6065, \"den\": 10000}], [{\"num\": 4724, \"den\": 10000}],
    [{\"num\": 3679, \"den\": 10000}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 2},
    \"low\": [{\"num\": 0, \"den\": 1}]}").isOk

-- The same, with the checker finding its own coordinates.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"neg\", \"args\": [{\"input\": 0}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 4},
    {\"num\": 1, \"den\": 2}, {\"num\": 3, \"den\": 4}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 1, \"den\": 1}], [{\"num\": 7788, \"den\": 10000}],
    [{\"num\": 6065, \"den\": 10000}], [{\"num\": 4724, \"den\": 10000}],
    [{\"num\": 3679, \"den\": 10000}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 2},
    \"low\": [{\"num\": 0, \"den\": 1}], \"findCoordinates\": true}").isOk

-- Substituting into a formula: x² with x replaced by 2y is 4y² (at y = 3: 36).
example : Formula.eval (fun _ => 3)
    ((Formula.pow (.var 0) 2).subst fun _ => .mul (.const 2) (.var 0))
    = 36 := by
  rw [Formula.eval_subst]; norm_num [Formula.eval]

-- The checker refuses coordinates whose product is not the identity.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \
    \"Q\": [[{\"num\": 1, \"den\": 1}]]}}").isOk
-- With P = 2 and Q = 1/2 the same path passes.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \
    \"Q\": [[{\"num\": 1, \"den\": 2}]]}}").isOk

-- x' = 2t from 0 over one second (true x = t², up to 1), claimed below 1.01, with no middle
-- state. The checker takes the middle from the slopes at both ends (0 and 2): 1/4, so the path is
-- exactly t²: accepted. (Joined by a straight line, it would miss the equation by up to 1.)
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk
-- With the middle state 1/4 the path is the parabola t², exact: accepted.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"midStates\": [[{\"num\": 1, \"den\": 4}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk

-- The rate check with slope tables: for x' = −x in plain coordinates (P = Q = 1), errors shrink
-- at rate 1, so the rate −1 passes and −2 does not.
#guard ODEMatrix.rateOkB (n := 1) (fun _ => .neg (.var 0)) (fun _ _ => 1) (fun _ _ => 1)
  #[⟨0, 1⟩, ⟨0, 1⟩] (-1)
#guard !ODEMatrix.rateOkB (n := 1) (fun _ => .neg (.var 0)) (fun _ _ => 1) (fun _ _ => 1)
  #[⟨0, 1⟩, ⟨0, 1⟩] (-2)

-- Changing coordinates: with the same coordinates the error carries over as it is. Going from
-- P = Q = 1 to P = 2, Q = 1/2 halves every length, so an error of 1 becomes 1/2 (not 1/3).
#guard decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
  (fun _ _ => 1) 1 1)
#guard decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
  (fun _ _ => 1 / 2) 1 (1 / 2))
#guard !decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
  (fun _ _ => 1 / 2) 1 (1 / 3))

-- Pinning: x / (x + y) on x, y in [1, 2] rises in x and falls in y, so both inputs are pinned
-- and the exact lowest value 1/3 (x = 1, y = 2) is proved without cutting; 0.34 is refused.
#guard Formula.checkPinned (.div (.var 0) (.add (.var 0) (.var 1))) (some (1 / 3)) none 0
  #[⟨1, 2⟩, ⟨1, 2⟩]
#guard !Formula.checkPinned (.div (.var 0) (.add (.var 0) (.var 1))) (some (34 / 100)) none 0
  #[⟨1, 2⟩, ⟨1, 2⟩]

-- An even power is never below 0: x² for x in [-1, 2] is in [0, 4] (repeated products would
-- give [-2, 4]).
#guard (Formula.enclose #[⟨-1, 2⟩] (.pow (.var 0) 2)).map (fun I => (I.lo, I.hi)) == some (0, 4)

-- Pinning through the logarithm: x exp(-x y) for x in [1/2, 19/10] and y = 1/2 rises in x. Its
-- slope range holds both signs (the two parts of the product hide each other), but its logarithm
-- log x - x y has the slope 1/x - 1/2, which stays above 0.
#guard (Formula.slope #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0
  (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))).all fun S => S.lo < 0
#guard Formula.dirOk true (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))
  #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0
#guard !Formula.dirOk false (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))
  #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0

-- A curve table: from (0, 0) to (1, 1), flat at both ends (an S-curve). At 1/2 its value is 1/2;
-- on [0, 1] its range is exactly [0, 1]; on [0, 1/2] it is [0, 1/2]; reading at 2 is refused.
example : Curve.interp [((0 : ℚ), (0 : ℚ), (0 : ℚ)), (1, 1, 0)] (1 / 2 : ℚ) = 1 / 2 := by
  norm_num [Curve.interp, Curve.seg, Curve.bern, Curve.frac, Curve.c0, Curve.c1, Curve.c2,
    Curve.c3]
#guard (Formula.enclose #[⟨0, 1⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 1)
#guard (Formula.enclose #[⟨0, 1 / 2⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 1 / 2)
#guard (Formula.enclose #[⟨0, 2⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).isNone
-- Its slope is proved to stay between 0 and 3: the slopes of its control values are 0, 3, 0.
-- (The true steepest slope is 3/2, at 1/2; the bound is correct but not tight.)
#guard (Formula.slope #[⟨0, 1⟩] 0 (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 3)
-- On half the range the bound is tight: between 0 and 3/2, the true steepest slope.
#guard (Formula.slope #[⟨0, 1 / 2⟩] 0 (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 3 / 2)

-- The defect check on pieces: `t²` on [−1, 1] is checked within 5/4 when the range is cut once
-- (on [−1, 0]: 1/4 at the middle plus a slope of at most 2 times 1/2), but not uncut (0 at the
-- middle plus a slope of up to 2 times 1).
#guard decide (ODEPath.DefectCut (.mul (.var 0) (.var 0)) 0 #[] (5 / 4) 1 (-1) 1)
#guard !decide (ODEPath.DefectCut (.mul (.var 0) (.var 0)) 0 #[] (5 / 4) 0 (-1) 1)

-- Krawczyk test: `x² − 2 = 0` has exactly one solution in [1.4, 1.5] (it is √2). The test fails
-- on [1.5, 1.6], which holds no solution, and with a guess outside the box.
#guard Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨14 / 10, 15 / 10⟩],
    c := fun _ => 141421 / 100000, Y := fun _ _ => 35355 / 100000 }
#guard !Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨15 / 10, 16 / 10⟩],
    c := fun _ => 155 / 100, Y := fun _ _ => 32 / 100 }
#guard !Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨14 / 10, 15 / 10⟩],
    c := fun _ => 16 / 10, Y := fun _ _ => 35355 / 100000 }

-- Frequency bands: one mass of 1 on a spring of 4 has `λ = 4` (ω = 2 rad/s, f ≈ 0.318 Hz).
-- The band [0.4, 0.5] Hz holds no frequency; the band [0.3, 0.35] Hz does.
#guard Cert.ldlOk (Cert.bandMat !![4] !![1] !![1] (Cert.bandLam (4 / 10) (5 / 10)).1
  (Cert.bandLam (4 / 10) (5 / 10)).2)
#guard !Cert.ldlOk (Cert.bandMat !![4] !![1] !![1] (Cert.bandLam (3 / 10) (35 / 100)).1
  (Cert.bandLam (3 / 10) (35 / 100)).2)

-- Exact polynomial integral: ∫₀¹ (1 + 3x²) dx = 2.
#guard Poly.integralQ [1, 0, 3] 0 1 = 2

-- Bar error: `-u'' = 2` on [0, 1] with u = 0 at both ends; exact u = x(1 − x). With the nodes
-- 0, 1/2, 1 and the exact nodal values, η² = 1/12, so the smallest provable bound is
-- √(1/24) ≈ 0.204 (the true largest error is 1/16): 1/4 passes and 1/100 fails.
#guard (Cert.verifyBarErrorJson "{\"kind\":\"bar-error\",\"a\":{\"num\":1,\"den\":1},
  \"c\":{\"num\":0,\"den\":1},\"load\":[{\"num\":2,\"den\":1}],
  \"nodes\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":2},{\"num\":1,\"den\":1}],
  \"values\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":4},{\"num\":0,\"den\":1}],
  \"tol\":{\"num\":1,\"den\":4}}").toBool
#guard !(Cert.verifyBarErrorJson "{\"kind\":\"bar-error\",\"a\":{\"num\":1,\"den\":1},
  \"c\":{\"num\":0,\"den\":1},\"load\":[{\"num\":2,\"den\":1}],
  \"nodes\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":2},{\"num\":1,\"den\":1}],
  \"values\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":4},{\"num\":0,\"den\":1}],
  \"tol\":{\"num\":1,\"den\":100}}").toBool

-- Design code: demand `x0` at most capacity `2` for `x0` in [1, 3/2] passes; in [1, 3] fails.
#guard (Cert.verifyDesignCodeJson "{\"kind\":\"design-code\",\"rule\":{\"issuer\":\"Test\",
  \"identifier\":\"T 1\",\"edition\":\"1\",\"jurisdiction\":\"none\",\"force\":\"standard\"},
  \"inputs\":[{\"name\":\"x\",\"lo\":{\"num\":1,\"den\":1},\"hi\":{\"num\":3,\"den\":2}}],
  \"checks\":[{\"name\":\"c\",\"clause\":\"1\",\"demand\":{\"input\":0},
  \"capacity\":{\"const\":{\"num\":2,\"den\":1}}}]}").toBool
#guard !(Cert.verifyDesignCodeJson "{\"kind\":\"design-code\",\"rule\":{\"issuer\":\"Test\",
  \"identifier\":\"T 1\",\"edition\":\"1\",\"jurisdiction\":\"none\",\"force\":\"standard\"},
  \"inputs\":[{\"name\":\"x\",\"lo\":{\"num\":1,\"den\":1},\"hi\":{\"num\":3,\"den\":1}}],
  \"checks\":[{\"name\":\"c\",\"clause\":\"1\",\"demand\":{\"input\":0},
  \"capacity\":{\"const\":{\"num\":2,\"den\":1}}}]}").toBool

-- Fault tree: two independent events of probability at most 1/10, both needed: at most 1/100.
-- Without independence, the bound is 1/10.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 1))).2 = 1 / 100
#guard (FaultTree.bounds false (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 1))).2 = 1 / 10
-- The same event twice is not independent of itself: the product rule is not used.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 0))).2 = 1 / 10
-- At least 2 of 3 independent events of probability at most 1/10: at most 3/100 − 2/1000 = 7/250.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10))
  (.vote 2 (.cons (.basic 0) (.cons (.basic 1) (.cons (.basic 2) .nil))))).2 = 7 / 250

-- Counting frequencies: K = [[2, −1], [−1, 2]] and M = I have λ = 1 and 3. One `λ` lies below
-- 3/2, two below 4.
#guard Cert.negCount (!![2, -1; -1, 2] - (3 / 2 : ℚ) • !![1, 0; 0, 1]) = some 1
#guard Cert.negCount (!![2, -1; -1, 2] - (4 : ℚ) • !![1, 0; 0, 1]) = some 2

-- Buckling factors: K = [[2, −1], [−1, 2]] and KG = I buckle at 1 and 3. Factor 1 lies in
-- [1/2, 3/2), factor 2 in [5/2, 4); factor 2 does not lie in [1/2, 3/2).
#guard Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (3 / 2)
#guard Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 2 (5 / 2) 4
#guard !Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 2 (1 / 2) (3 / 2)
-- Buckled shapes: [1, 1] is the true first shape (MAC 1); [1, 1/2] is too far off for 0.99.
#guard Cert.bShapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (5 / 2) ![1, 1] (99 / 100)
#guard !Cert.bShapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (5 / 2) ![1, 1 / 2] (99 / 100)

-- A quantity of interest on one cell [0, 1]², load f = 1, uh = 0, weight 1, zh = 1:
-- J_h = ∫ f zh = 1.
#guard
  let P : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i, fun j => j,
    fun _ _ => [], fun _ _ => [], fun _ _ => [], [], fun _ _ => true, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  P.goalVal (fun _ _ => [[1]]) (fun _ _ => [[1]]) = 1

-- Plate error, one cell [0, 1]²: uh = 0, load f = 1, flux (−x, 0). It balances the load, and
-- η² = ∫∫ x² = 1/3.
#guard
  let P : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i, fun j => j,
    fun _ _ => [], fun _ _ => [[], [-1]], fun _ _ => [], [], fun _ _ => true, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  P.ok && P.eta2 == 1 / 3

-- The same cell with its left side insulated: the flux −x is 0 at x = 0, so the check passes.
-- With its right side insulated it fails: the flux is −1 at x = 1.
#guard
  let P (side : ℕ) : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i,
    fun j => j, fun _ _ => [], fun _ _ => [[], [-1]], fun _ _ => [], [], fun _ _ => true,
    fun i _ => i == side, fun _ _ => false, fun _ _ => 0⟩
  (P 0).ok && !(P 1).ok

-- Two cells side by side, the second left out of the plate (a notch): its data are ignored,
-- even nonsense (uh = 5), and the right side of the first cell is held at 0. With both cells
-- in the plate, the check fails: uh jumps from 0 to 5.
#guard
  let P (both : Bool) : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 2, 1,
    fun i => i, fun j => j, fun i _ => if i = 0 then [] else [[5]],
    fun _ _ => [[], [-1]], fun _ _ => [], [], fun i _ => i == 0 || both, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  (P false).ok && (P false).eta2 == 1 / 3 && !(P true).ok

-- Mode shapes: K = [[2, −1], [−1, 2]], M = I. The exact shape (1, 1) of λ = 1 in the window
-- λ ∈ [0, 2) gives MAC 1; the shape (1, 0) does not reach MAC 0.9 (its MAC is 1/2).
#guard Cert.shapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 0 (1 / 5) ![1, 1] 1
#guard !Cert.shapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 0 (1 / 5) ![1, 0] (9 / 10)

-- Polynomials in three variables: the integral of 1 over the unit cube is 1; of x y z over
-- [0, 2]³ it is 2 · 2 · 2 = 8; the derivative of x y z along y is x z.
#guard Poly3.intBox [[[1]]] 0 1 0 1 0 1 = 1
#guard Poly3.intBox [[], [[], [0, 1]]] 0 2 0 2 0 2 = 8
#guard Poly3.dy [[], [[], [0, 1]]] = [[], [[0, 1], []]]

-- One brick, the unit cube, −Δu = 1 held at 0, u_h = 0: the flux σ = (−x, 0, 0) balances the
-- load, and η² = ∫ x² = 1/3. The flux σ = (x, 0, 0) does not balance it.
#guard
  let P (s : List (List (List ℚ))) : Hypercircle3.Brick := ⟨fun _ _ _ => 1, fun _ _ _ => 0,
    fun _ _ _ => [[[1]]], 1, 1, 1, fun i => i, fun j => j, fun k => k, fun _ _ _ => [],
    fun _ _ _ => s, fun _ _ _ => [], fun _ _ _ => [], [], fun _ _ _ => true,
    fun _ _ _ => false, fun _ _ _ => false, fun _ _ _ => false⟩
  (P [[], [[-1]]]).ok && (P [[], [[-1]]]).eta2 == 1 / 3 && !(P [[], [[1]]]).ok

-- The area of the triangle (0,0), (1,0), (0,1) is 1/2, and the integral of x over it is 1/6.
#guard PolyTri.intTri [[1]] (0, 0) (1, 0) (0, 1) = 1 / 2
#guard PolyTri.intTri [[], [1]] (0, 0) (1, 0) (0, 1) = 1 / 6

-- One triangle, (0,0), (1,0), (0,1), −Δu = 1 held at 0 on all three sides, u_h = 0: the flux
-- σ = (−x, 0) balances the load, and η² = ∫ x² = 1/12. The flux σ = (x, 0) does not.
#guard
  let M (s : List (List ℚ)) : HyperTri.Mesh := ⟨1, fun _ i => [(0, 0), (1, 0), (0, 1)][i]!,
    fun _ => 1, fun _ => 0, fun _ => [[1]], fun _ => [], fun _ => s, fun _ => [], [],
    fun _ _ => (0, 0), fun _ _ => 2, fun _ => [], fun _ => []⟩
  (M [[], [-1]]).ok && (M [[], [-1]]).eta2 == 1 / 12 && !(M [[], [1]]).ok

-- A network: source 0, breaker 1 (rated 20 A), load 2 (16 A). Both cables rated 25 A.
#guard
  let N : Topo.Net := ⟨3, fun k => k - 1, fun k => k == 0, fun k => k == 1, fun k => k == 2,
    fun k => if k = 2 then 16 else 0, fun _ => 25, fun _ => 20⟩
  N.radialOk && N.ratingOk && N.graphOk && N.flow 1 == 16 && N.guard 2 == some 1

-- The same with the breaker rated 32 A: it cannot protect the 25 A cable after it.
#guard
  let N : Topo.Net := ⟨3, fun k => k - 1, fun k => k == 0, fun k => k == 1, fun k => k == 2,
    fun k => if k = 2 then 16 else 0, fun _ => 25, fun _ => 32⟩
  !N.ratingOk

-- A pipe: source 0 gives 2, junction 1, sink 2 takes 2; vessel 1 relieved by device 3 to
-- flare 4 (capacity 5 for a relief load 4). Balanced and relieved.
#guard
  let N : FlowBalance.Net := ⟨5, ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
      ⟨3, 4, by decide⟩]⟩, fun j => if j.val < 2 then 2 else 0,
    fun i => if i = 0 then 2 else if i = 2 then -2 else 0, fun _ => none, fun _ => false,
    fun i => i = 1, fun i => i = 3, fun i => i = 4, fun i => if i = 1 then 4 else 0,
    fun i => if i = 3 then 5 else 0⟩
  N.flowOk && N.reliefOk

-- The same with a valve that can be closed under the relief device: no relief path.
#guard
  let N : FlowBalance.Net := ⟨5, ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
      ⟨3, 4, by decide⟩]⟩, fun j => if j.val < 2 then 2 else 0,
    fun i => if i = 0 then 2 else if i = 2 then -2 else 0, fun _ => none, fun j => j.val = 2,
    fun i => i = 1, fun i => i = 3, fun i => i = 4, fun i => if i = 1 then 4 else 0,
    fun i => if i = 3 then 5 else 0⟩
  N.flowOk && !N.reliefOk

-- A half adder (XOR and AND of inputs 0 and 1): for 1 + 1 the sum is 0 and the carry 1.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  C.tableOk [⟨[true, true], [], [false, true], []⟩] &&
    !C.tableOk [⟨[true, true], [], [true, true], []⟩] && C.fanoutOk 2 && !C.fanoutOk 1

-- The half adder's whole table, in counting order, is complete. With gate delays 2 (XOR) and 1
-- (AND) and inputs settled at 0, arrival times 2 and 1 are late enough; 1 and 1 are not.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  let rows : List Netlist.Circuit.Row := [⟨[false, false], [], [false, false], []⟩,
    ⟨[false, true], [], [true, false], []⟩, ⟨[true, false], [], [true, false], []⟩,
    ⟨[true, true], [], [false, true], []⟩]
  let D : Netlist.Circuit.Timing := ⟨fun _ => 0, fun k => if k = 0 then 2 else 1⟩
  C.tableOk rows && C.completeB rows && !C.completeB rows.tail &&
    C.arrivalOk D (fun i => if i = 2 then 2 else if i = 3 then 1 else 0) &&
    !C.arrivalOk D (fun i => if i ≥ 2 then 1 else 0)

-- A NOT gate and a NAND of the input with itself do the same: CaDiCaL's proof is accepted.
-- No proof, or the proof against a different pair, is refused.
#guard
  let L : Netlist.Circuit := ⟨1, 0, [(.not, [0])], [], [1]⟩
  let R : Netlist.Circuit := ⟨1, 0, [(.nand, [0, 0])], [], [1]⟩
  let B : Netlist.Circuit := ⟨1, 0, [(.buf, [0])], [], [1]⟩
  match Cert.parseLRAT "11 -1 -3 0 3 0\n11 d 3 0\n12 -3 0 10 11 9 1 0\n13 1 0 12 4 0\n\
      14 2 0 12 10 6 0\n15 0 13 14 2 0\n" with
  | .ok p => Netlist.equivOk L R p && !Netlist.equivOk L R #[] && !Netlist.equivOk L B p
  | .error _ => false

-- After reset, with no proofs: refused.
#guard
  let L : Netlist.Circuit := ⟨1, 1, [(.xor, [0, 1])], [2], [1]⟩
  !Netlist.seqOk L L 1 ([false], [false]) [] #[] #[]

-- A half adder computes s + 2·c = a + b, by algebra; with the output bits swapped it does not.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  let rhs : List Netlist.Arith.Term := [⟨1, [⟨[0], false⟩]⟩, ⟨1, [⟨[1], false⟩]⟩]
  Netlist.Arith.arithOk C [⟨1, [⟨[2, 3], false⟩]⟩] rhs 0 [] &&
    !Netlist.Arith.arithOk C [⟨1, [⟨[3, 2], false⟩]⟩] rhs 0 []

-- The reference ripple-carry adder passes its own check, with and without carries in and out;
-- a claim with no gates and no proof is refused.
#guard Netlist.Arith.rcaOk 4 true true && Netlist.Arith.rcaOk 4 false false &&
  Netlist.Arith.rcaOk 1 false true
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1])], [], [2]⟩
  !Netlist.Arith.adderOk C 0 ⟨[0], [1], none, [2], none, [], 1, #[]⟩

-- A flip-flop that stores its input: after inputs 1 then 0, it holds 1 (a cover is reached);
-- after 0 then 0 it does not.
#guard
  let C : Netlist.Circuit := ⟨1, 1, [(.buf, [0])], [2], [1]⟩
  Netlist.coverOk C [false] [[true], [false]] 1 && !Netlist.coverOk C [false] [[false], [false]] 1

-- Two 2-bit words differ by less than 4: equal modulo 4 means equal; modulo 3 does not.
#guard
  let t : List Netlist.Arith.Term := [⟨1, [⟨[0, 1], false⟩]⟩]
  let u : List Netlist.Arith.Term := [⟨1, [⟨[2, 3], false⟩]⟩]
  Netlist.Arith.exactOk t u 4 && !Netlist.Arith.exactOk t u 3

-- K = [[2, -1], [-1, 2]] is at least 1/2 stiff (a rounded factor of K - 3/4 I proves it), so
-- the answer v = (1, 1) of K u = (1, 1) is within the limit 1; claiming 2 or a limit of 1/2 fails.
#guard
  let K : Array SparseSolve.Row := #[[(0, 2), (1, -1)], [(0, -1), (1, 2)]]
  let L : List SparseSolve.Row := [[(0, 1145), (1, -916)], [(1, 687)]]
  let D : Int := 1024 * 1024
  let one : ℕ → ℚ := fun _ => 1
  SparseSolve.solveOk K 1 D (D / 2) 1 L one one one &&
    !SparseSolve.solveOk K 1 D (2 * D) 1 L one one one &&
    !SparseSolve.solveOk K 1 D (D / 2) 1 L one one fun _ => 1 / 2

-- Two cross-coupled NAND gates (an SR latch) with no flip-flop: a combinational loop.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.nand, [0, 3]), (.nand, [1, 2])], [], [2, 3]⟩
  !C.orderedB

-- A footing 0 carries a column 1, which carries a beam 2: a load path. Without the column's
-- support, none.
#guard
  let M (s : ℕ → List ℕ) : ModelRefs.Model := ⟨3, fun _ => false, fun _ => false,
    fun _ => none, fun _ => none, fun _ => true, fun k => k = 0, s, fun _ => none⟩
  (M fun k => if k = 0 then [] else [k - 1]).loadPathOk &&
    (M fun k => if k = 0 then [] else [k - 1]).refsOk &&
    !(M fun k => if k = 2 then [1] else []).loadPathOk

-- A column box from height 0 to 3 under a beam box from 3 to 3.5 touch; one from 3.1 does not.
#guard
  let M (z : ℚ) : ModelRefs.Model := ⟨2, fun _ => false, fun _ => false, fun _ => none,
    fun _ => none, fun _ => true, fun k => k = 0, fun k => if k = 1 then [0] else [],
    fun k => some (if k = 0 then ⟨fun _ => 0, fun i => if i = 2 then 3 else 1⟩
      else ⟨fun i => if i = 2 then z else 0, fun i => if i = 2 then z + 1 / 2 else 1⟩)⟩
  (M 3).placeOk && !(M (31 / 10)).placeOk

-- GD&T rules: symbol 0 (flatness) takes no datum, symbol 1 (position) needs one. A drawing with
-- two datums: flatness with none and position on datums 0 and 1 pass; flatness on datum 0 fails.
#guard
  let R : FCF.Rules := ⟨2, fun s => if s = 0 then .forbidden else .required, 3⟩
  (FCF.Drawing.ok ⟨2, [⟨0, 1/20, []⟩, ⟨1, 1/10, [0, 1]⟩]⟩ R) &&
    !(FCF.Drawing.ok ⟨2, [⟨0, 1/20, [0]⟩]⟩ R) && !(FCF.Drawing.ok ⟨2, [⟨1, 1/10, [0, 0]⟩]⟩ R)

-- A dimension chain: datum 0, feature 1 at 10 ± 1/10 from it, feature 2 at 5 ± 1/10 from 1.
-- From 0 to 2 the worst case is 14.8 to 15.2.
#guard
  let C : DimChain.Chain := ⟨3, fun i => if i = 0 then ⟨0, 1, 10, -1/10, 1/10⟩
    else ⟨1, 2, 5, -1/10, 1/10⟩⟩
  C.treeOk && C.lowGap 0 2 == 148 / 10 && C.highGap 0 2 == 152 / 10 &&
    C.pos (fun i => (C.dim i).nom) 2 == 15

-- Feature 1 placed twice (a redundant dimension) and feature 2 never (a missing one): refused.
#guard
  let C : DimChain.Chain := ⟨3, fun i => if i = 0 then ⟨0, 1, 10, 0, 0⟩ else ⟨0, 1, 5, 0, 0⟩⟩
  !C.treeOk

-- The goal estimate on one triangle with corners (0,0), (1,0), (0,1): with `u_h = x`, the weight
-- 1 and `z_h = 0`, it is `∫ x = 1/6`.
#guard
  let M : HyperTri.Mesh := ⟨1, fun _ i => ([(0, 0), (1, 0), (0, 1)] : List (ℚ × ℚ))[i]!,
    fun _ => 1, fun _ => 0, fun _ => [], fun _ => [[], [1]], fun _ => [], fun _ => [], [],
    fun _ _ => (0, 0), fun _ _ => 2, fun _ => [], fun _ => []⟩
  M.goalEst (M.withDual (fun _ => [[1]]) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ => []) (fun _ => [])) = 1 / 6

-- A square cut into two triangles: no overlap. The same triangle twice: overlap. A triangle
-- whose edge side has another triangle's corner in its middle: a hanging corner.
#guard
  let M (q : List (List (ℚ × ℚ))) (kind : ℕ → ℕ → ℕ) : HyperTri.Mesh :=
    ⟨q.length, fun k i => (q[k]!)[i]!, fun _ => 1, fun _ => 0, fun _ => [], fun _ => [],
      fun _ => [], fun _ => [], [], fun _ _ => (0, 0), kind, fun _ => [], fun _ => []⟩
  let sq := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 1), (0, 1)]]
  let twice := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 0), (1, 1)]]
  let hang := [[(0, 0), (2, 0), (0, 2)], [(1, 0), (2, 0), (2, 1)]]
  (M sq fun _ _ => 1).sepOk && !(M twice fun _ _ => 1).sepOk &&
    !(M hang fun _ _ => 1).hangOk && (M sq fun _ _ => 1).hangOk

-- The checker refuses a certificate with a field its kind does not know (here a misspelt
-- `insulatedX`), and lets through one whose fields are all known.
#guard Cert.unknownField "plate-error" "{\"kind\": \"plate-error\", \"insulatedx\": []}" ==
  some "insulatedx"
#guard Cert.unknownField "plate-error" "{\"kind\": \"plate-error\", \"insulatedX\": []}" == none


-- The resistor catalog: E24 has 24 values per power of ten, 4.7 kΩ is one of them, 4.75 kΩ is
-- an E96 value only.
#guard (ESeries.resistors .e24).items.length == 24 * ESeries.decades.length
#guard (ESeries.resistors .e24).find? "4.7 kΩ" == some 4700
#guard (ESeries.resistors .e24).find? "4.75 kΩ" == none
#guard (ESeries.resistors .e96).find? "4.75 kΩ" == some 4750

-- Budgets: a rover of 2 items within 100 kg passes; at 50 kg it fails, naming the rover.
#guard (Cert.verifyBudgetJson "{\"kind\":\"budget\",\"quantity\":\"mass\",\"unit\":\"kg\",
  \"items\":[{\"name\":\"rover\",\"own\":{\"num\":10,\"den\":1},
  \"allocation\":{\"num\":100,\"den\":1}},{\"name\":\"arm\",\"parent\":\"rover\",
  \"own\":{\"num\":50,\"den\":1}}]}" |>.toOption |>.isSome)
#guard (match Cert.verifyBudgetJson "{\"kind\":\"budget\",\"quantity\":\"mass\",\"unit\":\"kg\",
  \"items\":[{\"name\":\"rover\",\"own\":{\"num\":10,\"den\":1},
  \"allocation\":{\"num\":50,\"den\":1}},{\"name\":\"arm\",\"parent\":\"rover\",
  \"own\":{\"num\":50,\"den\":1}}]}" with
  | .error e => e.startsWith "mass: \"rover\" uses 60 kg"
  | .ok _ => false)

-- Requirements: R1 split into R1.1 (tested, passed) passes; with R1.1 open it fails, naming it.
#guard (Cert.verifyRequirements { kind := "requirements", requirements := #[
  { id := "R1", text := "a" },
  { id := "R1.1", text := "b", parent := some "R1",
    evidence := some #[{ method := "test", ref := "T1", status := some "passed" }] }] }
  (fun _ => none) |>.toOption |>.isSome)
#guard (match Cert.verifyRequirements { kind := "requirements", requirements := #[
  { id := "R1", text := "a" },
  { id := "R1.1", text := "b", parent := some "R1",
    evidence := some #[{ method := "test", ref := "T1", status := some "open" }] }] }
  (fun _ => none) with
  | .error e => e.startsWith "1 of 2 requirements are not shown yet: R1.1"
  | .ok _ => false)

-- Single points of failure: in "0 or (1 and 2)", only event 0 causes the top event alone.
#guard FaultTree.singlePoints (.or (.basic 0) (.and (.basic 1) (.basic 2))) == [0]
#guard FaultTree.singlePoints (.vote 2 (.cons (.basic 0) (.cons (.basic 1) (.cons (.basic 2)
  .nil)))) == []

-- FMEA: a severity-9 mode without an action fails, naming it.
#guard (match Cert.verifyFmeaJson "{\"kind\":\"fmea\",\"scale\":10,\"severityLevel\":9,
  \"rpnLevel\":100,\"parts\":[\"pump\"],\"modes\":[{\"part\":\"pump\",\"mode\":\"stops\",
  \"effect\":\"no flow\",\"severity\":9,\"occurrence\":2,\"detection\":2}]}" with
  | .error e => e.endsWith "\"pump\" stops needs an action: severity 9 (level 9)"
  | .ok _ => false)

-- Derating: 15 V on a 25 V part derated to 50% fails, asking for a 30 V part.
#guard (match Cert.verifyDeratingJson "{\"kind\":\"derating\",\"parts\":[{\"name\":\"C1\",
  \"quantity\":\"voltage\",\"unit\":\"V\",\"rating\":{\"num\":25,\"den\":1},
  \"load\":{\"num\":15,\"den\":1},\"factor\":{\"num\":1,\"den\":2}}]}" with
  | .error e => e.endsWith "Fix: a part rated at least 30 V"
  | .ok _ => false)

-- Operating range: a part rated 0 to 70 °C in a place from -20 °C fails, naming the cold end.
#guard (match Cert.verifyOperatingRangeJson "{\"kind\":\"operating-range\",\"zones\":[{
  \"name\":\"box\",\"conditions\":[{\"condition\":\"temperature\",\"unit\":\"°C\",
  \"lo\":{\"num\":-20,\"den\":1},\"hi\":{\"num\":50,\"den\":1}}]}],\"parts\":[{\"name\":\"U1\",
  \"zone\":\"box\",\"ratings\":[{\"condition\":\"temperature\",\"lo\":{\"num\":0,\"den\":1},
  \"hi\":{\"num\":70,\"den\":1}}]}]}" with
  | .error e => e.startsWith "U1 (temperature): box goes down to -20 °C"
  | .ok _ => false)

-- Fault spread: a → b → c with c a hazard fails with the path; a barrier at b passes.
#guard (match Cert.verifyFaultSpreadJson "{\"kind\":\"fault-spread\",\"parts\":[{\"name\":\"a\",
  \"start\":true},{\"name\":\"b\"},{\"name\":\"c\",\"hazard\":true}],
  \"arrows\":[[\"a\",\"b\"],[\"b\",\"c\"]]}" with
  | .error e => e.startsWith "a fault can reach the hazard \"c\": a → b → c"
  | .ok _ => false)
#guard (Cert.verifyFaultSpreadJson "{\"kind\":\"fault-spread\",\"parts\":[{\"name\":\"a\",
  \"start\":true},{\"name\":\"b\",\"barrier\":true},{\"name\":\"c\",\"hazard\":true}],
  \"arrows\":[[\"a\",\"b\"],[\"b\",\"c\"]]}" |>.toOption |>.isSome)

-- Testability: a fault no test sees fails, naming it.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\"]}]}" with
  | .error e => e.startsWith "1 of 2 faults are seen by no test: \"b\""
  | .ok _ => false)

-- Testability with isolate: two faults seen by the same test are refused.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\",\"b\"]}],\"isolate\":true}" with
  | .error e => e.startsWith "some faults cannot be told apart"
  | .ok _ => false)

-- Testability: a second test that sees only "a" tells the two faults apart, with a proof.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\",\"b\"]},{\"name\":\"T2\",
  \"sees\":[\"a\"]}],\"isolate\":true}" with
  | .ok V => V.apart.isSome
  | .error _ => false)

-- Drift: 10% drift widens 1 to 2 into 0.9 to 2.2.
#guard (({ lo := ⟨1, 1⟩, hi := ⟨2, 1⟩, drift := some ⟨1, 10⟩ } : Cert.InputLit).lifeRange ==
  (9 / 10, 11 / 5))

-- Catalogs: IPE 240 has Iy = 38.92 × 10⁶ mm⁴; M12 is coarse with a 1.75 mm pitch.
#guard (Profiles.ipe.find? "IPE 240").map (·.iy) == some 38920000
#guard (Fasteners.threads.find? "M12").map (·.pitch) == some (7 / 4)
#guard (Fasteners.classes.find? "10.9").map (·.yield) == some 900
-- Bolts: "M13" is refused with its neighbours.
#guard (match Cert.verifyBoltsJson "{\"kind\":\"bolts\",\"thread\":\"M13\",\"class\":\"8.8\",
  \"count\":4,\"load\":{\"num\":1,\"den\":1},\"safetyFactor\":{\"num\":1,\"den\":1}}" with
  | .error e => e.endsWith "the nearest standard sizes are M12 and M14"
  | .ok _ => false)

-- Beam by profile: a 5 m beam under 10 N/mm with IPE 180 fails and asks for IPE 220.
#guard (match Cert.verifyBeamJson "{\"kind\":\"beam\",\"support\":\"simple\",
  \"span\":{\"num\":5000,\"den\":1},\"uniform\":{\"num\":10,\"den\":1},\"point\":{\"num\":0,
  \"den\":1},\"modulus\":{\"num\":210000,\"den\":1},\"profile\":\"IPE 180\",
  \"stress\":{\"num\":160,\"den\":1},\"deflection\":{\"num\":20,\"den\":1}}" with
  | .error e => e.endsWith "Fix: use IPE 220 (26.2 kg/m)"
  | .ok _ => false)

-- Parts catalog: a 1N4004 at 400 V with an 80% rule fails and is offered a 1N4005.
#guard (Components.parts.find? "1N4007").bind (·.rating? "voltage") == some 1000
#guard (match Cert.verifyDeratingJson "{\"kind\":\"derating\",\"parts\":[{\"name\":\"D1\",
  \"quantity\":\"voltage\",\"unit\":\"V\",\"part\":\"1N4004\",\"load\":{\"num\":400,\"den\":1},
  \"factor\":{\"num\":4,\"den\":5}}]}" with
  | .error e => (e.splitOn "Fix: use a 1N4005 (600 V)").length == 2
  | .ok _ => false)

-- Second sources: a 1N4004 used at 300 V (80% rule) can also be a 1N4005.
/-- A diode entry for the second-source test. -/
def secondSourceEntry : Cert.DeratedLit where
  name := "D1"
  quantity := "voltage"
  unit := "V"
  part := some "1N4004"
  load := ⟨300, 1⟩
  factor := ⟨4, 5⟩
#guard (Cert.secondSources #[secondSourceEntry]).endsWith "D1 (1N4004): 1N4005"

-- Uncertainty budget: two sources of 0.003 and 0.004 combine to 0.005; with k = 2 that is
-- 0.01, exactly at the limit.
#guard (Cert.verifyUncertaintyBudgetJson "{\"kind\":\"uncertainty-budget\",\"quantity\":\"l\",
  \"unit\":\"mm\",\"coverage\":{\"num\":2,\"den\":1},\"limit\":{\"num\":1,\"den\":100},
  \"sources\":[{\"name\":\"a\",\"u\":{\"num\":3,\"den\":1000}},{\"name\":\"b\",
  \"u\":{\"num\":4,\"den\":1000}}]}" |>.toOption |>.isSome)

-- Radioactive decay: 800 Bq with a 10-year half-life is at most 100 Bq after 30 years
-- (three half-lives), but not after 29 years (only two whole half-lives counted).
#guard Decay.leftBound 800 10 30 == 100
#guard (Cert.verifyRadioDecayJson "{\"kind\":\"radioactive-decay\",\"unit\":\"Bq\",
  \"timeUnit\":\"years\",\"wait\":{\"num\":29,\"den\":1},\"limit\":{\"num\":100,\"den\":1},
  \"substances\":[{\"name\":\"X\",\"amount\":{\"num\":800,\"den\":1},
  \"halfLife\":{\"num\":10,\"den\":1}}]}" |>.toOption |>.isNone)

-- HEA and HEB catalogs: 24 profiles each; HEA 300 is 290 mm high.
#guard Profiles.hea.items.length == 24 && Profiles.heb.items.length == 24
#guard (Profiles.find? "HEA 300").map (·.h) == some 290

-- Fits: H7/g6 at 40 mm gives a gap of 9 to 50 µm; H7/k6 is too tight for a gap of 5 to 60 µm
-- and the fix proposes H7/g6.
#guard (Fits.fitAt "H7/g6" 40).toOption.map (fun f => (f.minClear, f.maxClear)) == some (9, 50)
#guard (match Cert.verifyFitJson "{\"kind\":\"fit\",\"diameter\":{\"num\":40,\"den\":1},
  \"fit\":\"H7/k6\",\"minClearance\":{\"num\":5,\"den\":1},
  \"maxClearance\":{\"num\":60,\"den\":1}}" with
  | .error e => (e.splitOn "Fix: use H7/g6").length == 2
  | .ok _ => false)

-- Spares: with no failures expected, any stock lasts for sure; 4 pump seals at 1/5 a year
-- each, 1 spare, 2 years: refused, and the fix asks for 3.
#guard Spares.chanceLo 0 0 == 1
#guard (match Cert.verifySparesJson "{\"kind\":\"spares\",\"timeUnit\":\"years\",
  \"period\":{\"num\":2,\"den\":1},\"target\":{\"num\":9,\"den\":10},\"parts\":[{\"name\":
  \"seal\",\"inService\":4,\"rate\":{\"num\":1,\"den\":5},\"stock\":1}]}" with
  | .error e => (e.splitOn "seal to 3 (now 1)").length == 2
  | .ok _ => false)

-- Availability: MTBF 99, MTTR 1 works 99% of the time; two such copies work 99.99%.
#guard Availability.unit 99 1 == 99 / 100
#guard Availability.group (99 / 100) 2 == 9999 / 10000

-- Tools: an ISO M10 hex takes a 16 mm spanner, a DIN one 17 mm; an M6 socket screw a 5 mm key.
#guard Tools.toolFor "M10" .hexIso == some "spanner 16"
#guard Tools.toolFor "M10" .hexDin == some "spanner 17"
#guard Tools.toolFor "M6" .socket == some "hex key 5"
#guard Tools.toolFor "M3" .hexIso == some "spanner 5.5"

-- Assembly: B is in the way of A, C of B, A of C: no order, and the loop is named in the
-- right direction (each in the way of the next).
#guard (match Cert.verifyAssemblyJson "{\"kind\":\"assembly\",\"parts\":[\"A\",\"B\",\"C\"],
  \"inTheWay\":[{\"part\":\"A\",\"blocker\":\"B\"},{\"part\":\"B\",\"blocker\":\"C\"},
  {\"part\":\"C\",\"blocker\":\"A\"}]}" with
  | .error e => ["A → C → B → A", "C → B → A → C", "B → A → C → B"].any fun l =>
      (e.splitOn l).length == 2
  | .ok _ => false)
-- A cover in the way of a pump: to reach the pump, take off the cover.
#guard (match Cert.verifyAssemblyJson "{\"kind\":\"assembly\",\"parts\":[\"pump\",\"cover\"],
  \"inTheWay\":[{\"part\":\"pump\",\"blocker\":\"cover\"}],\"reach\":[\"pump\"]}" with
  | .ok V => (Cert.assemblyAdvice V).endsWith "to reach pump, take off cover"
  | .error _ => false)

-- Tool room: a socket of radius 12 at the origin and an obstacle of radius 10 at x = 20 overlap
-- (22 needed); at x = 30 they do not.
#guard decide (ToolRoom.Far ⟨0, 0, 12, 50, 40⟩ ⟨30, 0, 10⟩)
#guard !(decide (ToolRoom.Far ⟨0, 0, 12, 50, 40⟩ ⟨20, 0, 10⟩))

-- Spanner swing: a 170 mm spanner swinging from 0° to about 63° at the origin; a post of
-- radius 15 at (110, 60) is in its way, at (-80, 60) it is not.
#guard (match Cert.verifySpannerSwingJson "{\"kind\":\"spanner-swing\",\"unit\":\"mm\",\
  \"spanners\":[{\"name\":\"s\",\"length\":{\"num\":170,\"den\":1},\
  \"width\":{\"num\":34,\"den\":1}}],\"fasteners\":[{\"name\":\"b\",\
  \"x\":{\"num\":0,\"den\":1},\"y\":{\"num\":0,\"den\":1},\"spanner\":\"s\",\
  \"start\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":0,\"den\":1}},\
  \"finish\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":2,\"den\":1}}}],\
  \"obstacles\":[{\"name\":\"post\",\"x\":{\"num\":-80,\"den\":1},\
  \"y\":{\"num\":60,\"den\":1},\"radius\":{\"num\":15,\"den\":1}}]}" with
  | .ok V => V.n == 1
  | .error _ => false)
#guard (match Cert.verifySpannerSwingJson "{\"kind\":\"spanner-swing\",\"unit\":\"mm\",\
  \"spanners\":[{\"name\":\"s\",\"length\":{\"num\":170,\"den\":1},\
  \"width\":{\"num\":34,\"den\":1}}],\"fasteners\":[{\"name\":\"b\",\
  \"x\":{\"num\":0,\"den\":1},\"y\":{\"num\":0,\"den\":1},\"spanner\":\"s\",\
  \"start\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":0,\"den\":1}},\
  \"finish\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":2,\"den\":1}}}],\
  \"obstacles\":[{\"name\":\"post\",\"x\":{\"num\":110,\"den\":1},\
  \"y\":{\"num\":60,\"den\":1},\"radius\":{\"num\":15,\"den\":1}}]}" with
  | .ok _ => false
  | .error e => (e.splitOn "post is in the way").length > 1)

-- Head-loss laws: 0.36 ^ 0.852 is about 0.419. The checker accepts 0.4 below it and 0.5 above
-- it (checked with whole powers), and refuses 0.3 as the value above it.
#guard Cert.pipeOk HeadLossLaw.hazenWilliamsV1 1 (36 / 100) (2 / 10) 1 (4 / 10) (5 / 10)
#guard !(Cert.pipeOk HeadLossLaw.hazenWilliamsV1 1 (36 / 100) (2 / 10) 1 (4 / 10) (3 / 10))
-- The quadratic law: a flow of 2 through a resistance of 3 loses 12; a drop of 12 passes with
-- tolerance 0, a drop of 11 does not.
#guard Cert.pipeOk HeadLossLaw.quadraticV1 3 2 12 0 2 2
#guard !(Cert.pipeOk HeadLossLaw.quadraticV1 3 2 11 0 2 2)
-- One-pass balance: on the path 0 → 1 → 2 with flows 5 and 3, node 1 has net outflow -2.
#guard (FinGraph.outflowArr (⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩]⟩ : FinGraph 3)
  (R := ℚ) (fun j => if j.val = 0 then 5 else 3)).toList == [5, -2, -3]

-- Logic levels: a 3.3 V output (high at least 2.9 V) is read as high by a TTL input (2 V), not
-- by a 5 V CMOS input (3.5 V).
#guard decide (LogicLevels.Ok ⟨2 / 5, 29 / 10, 33 / 10⟩ (LogicLevels.Input.ttl (11 / 2)) 0)
#guard !(decide (LogicLevels.Ok ⟨2 / 5, 29 / 10, 33 / 10⟩ (LogicLevels.Input.cmos 5 (11 / 2)) 0))

-- Calibration chain: steps of 3 and 4 make 5; with coverage 2 that is 10, exactly the limit.
#guard (Cert.verifyCalibrationChainJson "{\"kind\":\"calibration-chain\",\"unit\":\"µm\",
  \"coverage\":{\"num\":2,\"den\":1},\"steps\":[{\"name\":\"a\",\"u\":{\"num\":3,\"den\":1}},
  {\"name\":\"b\",\"u\":{\"num\":4,\"den\":1},\"limit\":{\"num\":10,\"den\":1}}]}"
  |>.toOption |>.isSome)

-- Single points: in a - b - c, with a second route a - d - c, nothing is single; drop d and b is.
#guard (match Cert.verifySinglePointsJson "{\"kind\":\"single-points\",\"source\":\"a\",
  \"target\":\"c\",\"parts\":[\"a\",\"b\",\"c\",\"d\"],\"links\":[[\"a\",\"b\"],[\"b\",\"c\"],
  [\"a\",\"d\"],[\"d\",\"c\"]]}" with
  | .ok V => V.W.cut.size == 0
  | .error _ => false)
#guard (match Cert.verifySinglePointsJson "{\"kind\":\"single-points\",\"source\":\"a\",
  \"target\":\"c\",\"parts\":[\"a\",\"b\",\"c\"],\"links\":[[\"a\",\"b\"],[\"b\",\"c\"]],
  \"redundant\":true}" with
  | .error e => e.startsWith "\"b\" is a single point of failure"
  | .ok _ => false)

-- Trade-off: "b" costs more and does no more than "a", so "a" beats it.
#guard (match Cert.verifyTradeOffJson "{\"kind\":\"trade-off\",\"chosen\":\"b\",\"criteria\":
  [{\"name\":\"cost\",\"better\":\"lower\"},{\"name\":\"flow\",\"better\":\"higher\"}],
  \"options\":[{\"name\":\"a\",\"values\":[{\"num\":1,\"den\":1},{\"num\":5,\"den\":1}]},
  {\"name\":\"b\",\"values\":[{\"num\":2,\"den\":1},{\"num\":5,\"den\":1}]}]}" with
  | .error e => e.startsWith "\"b\" is beaten by \"a\""
  | .ok _ => false)

-- Mix-ups: two plugs with the same fit in one zone are refused.
#guard (match Cert.verifyMixUpsJson "{\"kind\":\"mix-ups\",\"parts\":[{\"name\":\"a\",
  \"fit\":\"2-pin\",\"way\":\"keyed\"},{\"name\":\"b\",\"fit\":\"2-pin\",\"way\":\"keyed\"}]}" with
  | .error e => e.startsWith "in \"the assembly\", \"a\" and \"b\" have the same fit"
  | .ok _ => false)

-- Machines: a 3500 mm part on a press brake that bends up to 3000 mm is refused.
#guard (match Cert.verifyMachinesJson "{\"kind\":\"machines\",\"machines\":[{\"name\":\"PB\",
  \"limits\":[{\"property\":\"length\",\"unit\":\"mm\",\"max\":{\"num\":3000,\"den\":1}}]}],
  \"parts\":[{\"name\":\"bracket\",\"machine\":\"PB\",\"needs\":[{\"property\":\"length\",
  \"value\":{\"num\":3500,\"den\":1}}]}]}" with
  | .error e => e.startsWith "\"bracket\" cannot be made on \"PB\": length 3500 mm is above"
  | .ok _ => false)

-- Lifts: at 9 m the chart is read at 10 m (8 t), so 9 t is refused and 8 t passes.
#guard (match Cert.verifyLiftsJson "{\"kind\":\"lifts\",\"radiusUnit\":\"m\",\"loadUnit\":\"t\",
  \"cranes\":[{\"name\":\"A\",\"chart\":[{\"radius\":{\"num\":5,\"den\":1},\"capacity\":
  {\"num\":12,\"den\":1}},{\"radius\":{\"num\":10,\"den\":1},\"capacity\":{\"num\":8,\"den\":1}}]}],
  \"lifts\":[{\"name\":\"x\",\"crane\":\"A\",\"radius\":{\"num\":9,\"den\":1},
  \"load\":{\"num\":9,\"den\":1}}]}" with
  | .error e => e.startsWith "\"x\": 9 t at 9 m is more than the 8 t"
  | .ok _ => false)

-- End of life: 6 kg recycled out of 10 kg misses a 70% target by 1 kg.
#guard (match Cert.verifyEndOfLifeJson "{\"kind\":\"end-of-life\",\"unit\":\"kg\",
  \"target\":{\"num\":7,\"den\":10},\"counts\":[\"recycle\"],\"parts\":[{\"name\":\"a\",
  \"mass\":{\"num\":6,\"den\":1},\"route\":\"recycle\"},{\"name\":\"b\",\"mass\":{\"num\":4,
  \"den\":1},\"route\":\"landfill\"}]}" with
  | .error e => e.startsWith "only 60% of the mass is recycled, less than the 70% target: 1 kg"
  | .ok _ => false)

-- Controllability: a cart (position, speed) pushed by a force, sampled every 0.1 s, is
-- controllable and observable from its position; seen only through its speed, the position is
-- hidden.
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":1,\"den\":1},{\"num\":1,\"den\":10}],\
  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]],\
  \"B\":[[{\"num\":1,\"den\":200}],[{\"num\":1,\"den\":10}]],\
  \"C\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}]]}" with
  | .ok V => V.ctrl.isSome && V.obs.isSome
  | .error _ => false)
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":1,\"den\":1},{\"num\":1,\"den\":10}],\
  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]],\
  \"C\":[[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]]}" with
  | .ok _ => false
  | .error e => "differ only in x1".isPrefixOf ((e.splitOn "states that ").getD 1 ""))
-- Two equal tanks fed by one pipe: the difference of the levels never changes.
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":9,\"den\":10},{\"num\":0,\"den\":1}],\
  [{\"num\":0,\"den\":1},{\"num\":9,\"den\":10}]],\
  \"B\":[[{\"num\":1,\"den\":1}],[{\"num\":1,\"den\":1}]]}" with
  | .ok _ => false
  | .error e => (e.splitOn "combination x1 − x2").length == 2)

/-! ## The checker's report -/

/- SHA-256 of the test messages of FIPS 180-4 (the empty message, "abc", the 448-bit
message) and of 1000 letters `a`, compared with Python's `hashlib`. -/
#guard Englib.Cert.Sha256.hex "".toUTF8 =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Englib.Cert.Sha256.hex "abc".toUTF8 =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Englib.Cert.Sha256.hex
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard Englib.Cert.Sha256.hex (String.ofList (List.replicate 1000 'a')).toUTF8 =
  "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

/- Every function and type the report names exists, and each function returns the type the
report names (so the report cites the right theorems). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (kind, f, ty) in Englib.Cert.kindGuarantees do
    let some c := env.find? f.toName | throwError "{kind}: no function {f}"
    for g in ty.splitOn " ⊕ " do
      unless env.contains g.toName do throwError "{kind}: no type {g}"
      unless c.type.getUsedConstants.contains g.toName do
        throwError "{kind}: {f} does not return {g}"

/-! ## Space frames -/

/-- A cantilever 2 long along x, fixed at node 0, with a downward load 1 at its tip: the force
on the member at its start is 1 up, the moment there −2 about y, nothing at the tip. -/
def spaceCantilever (bound2 : String) : String :=
  "{\"kind\":\"space-frame\",\"coords\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]]," ++
  "\"loads\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":-1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1}]],\"reactions\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":-2,\"den\":1},{\"num\":0,\"den\":1}]," ++
  "[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]],\"supports\":[{\"node\":0,\"restrained\":" ++
  "[true,true,true,true,true,true]}],\"members\":[{\"u\":0,\"v\":1,\"orient\":" ++
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],\"f\":[{\"num\":0," ++
  "\"den\":1},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\"ms\":[{\"num\":0,\"den\":1}," ++
  "{\"num\":-2,\"den\":1},{\"num\":0,\"den\":1}],\"me\":[{\"num\":0,\"den\":1},{\"num\":0," ++
  "\"den\":1},{\"num\":0,\"den\":1}],\"axial\":{\"num\":100,\"den\":1},\"shear2\":{\"num\":10," ++
  "\"den\":1},\"shear3\":{\"num\":10,\"den\":1},\"torsion\":{\"num\":10,\"den\":1}," ++
  "\"bending2\":{\"num\":10,\"den\":1},\"bending3\":{\"num\":10,\"den\":1},\"boundN\":" ++
  "{\"num\":0,\"den\":1},\"bound2\":" ++ bound2 ++ ",\"bound3\":{\"num\":0,\"den\":1}}]}"

#guard match Englib.Cert.verifySpaceFrameJson (spaceCantilever "{\"num\":2,\"den\":1}") with
  | .ok V => V.n == 2 && V.m == 1
  | .error _ => false

/- The bending moment at the fixed end is 2: a bound of 1 is refused, and the message says
which moment and what bound would do. -/
#guard match Englib.Cert.verifySpaceFrameJson (spaceCantilever "{\"num\":1,\"den\":1}") with
  | .ok _ => false
  | .error e => (e.splitOn "bending moment about e2 at its start").length == 2 &&
      (e.splitOn "bound2 of at least 2").length == 2

/-! ## Cross-sections bounded by polygons -/

open PolygonSection in
/-- A rectangle 4 wide and 6 high: area 24, `∫ (z − c_z)² = 4 · 6³ / 12 = 72`,
`∫ (y − c_y)² = 6 · 4³ / 12 = 32`. -/
example : (ringMoments ![((0 : ℚ), (0 : ℚ)), (4, 0), (4, 6), (0, 6)]).centroidal =
    ⟨24, 0, 0, 32, 72, 0⟩ := by
  decide +kernel

open PolygonSection in
/-- The rectangle is a simple ring; the same corners in a crossing order are not. -/
example : Simple ![((0 : ℚ), (0 : ℚ)), (4, 0), (4, 6), (0, 6)] ∧
    ¬ Simple ![((0 : ℚ), (0 : ℚ)), (4, 0), (0, 6), (4, 6)] := by
  decide +kernel

/-! ## Reinforced concrete: axial force and moment from a plane of strain -/

open Concrete.Interaction in
/-- A section 300 wide and 500 deep, no bars, with the parabola-rectangle law (`f_c = 17`,
`ε_c = 2/1000`, `n = 2`): with `3.5/1000` at the top and the neutral axis at depth 200, the
concrete carries `17/21 · f_c · 300 · 200 = 5780000/7` (the classical factor `17/21`). -/
example : (Section.axial ⟨⟨17, 2 / 1000, 2⟩, ⟨400, 200000⟩, [⟨0, 500, 300⟩], []⟩
    (35 / 10000) (-(35 / 10000) / 200) : ℚ) = 5780000 / 7 := by
  decide +kernel

/-! ## Modal combination: exact bounds of the correlation -/

open ModalCombination in
/-- Two modes 5 % apart, 5 % damping: `ρ ≈ 0.807452` (Der Kiureghian 1981); the exact bounds
bracket it within `10⁻¹²`. -/
example : 8074520 / 10 ^ 7 ≤ rhoLo (1 / 20) (21 / 20) ∧
    rhoHi (1 / 20) (21 / 20) ≤ 8074521 / 10 ^ 7 ∧
    rhoHi (1 / 20) (21 / 20) - rhoLo (1 / 20) (21 / 20) ≤ 3 / 10 ^ 12 := by
  decide +kernel

/-! ## Case tables: no gap, no overlap -/

open CaseTable in
/-- `x ≤ 1` and `1 < x` cover `[0, 2]` exactly once; `x < 1` and `1 < x` leave a gap at 1. -/
example : partitionOk #[⟨0, 2⟩] [[⟨0, none, some (1, false)⟩], [⟨0, some (1, true), none⟩]] ∧
    partitionOk #[⟨0, 2⟩] [[⟨0, none, some (1, true)⟩], [⟨0, some (1, true), none⟩]] = false := by
  decide +kernel
