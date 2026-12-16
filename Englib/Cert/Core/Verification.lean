/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Verification.GridConvergence

/-!
# Code and solution verification certificates (JSON)

Two kinds for the numerical error of a simulation code, after Oberkampf and Roy,
*Verification and Validation in Scientific Computing* (Cambridge University Press, 2010):

* `order-of-accuracy` (code verification, exact solution known): the errors of a code on
  systematically refined meshes, coarse to fine. The claim: on the two finest meshes the
  observed order `p̂ = ln (e_c / e_f) / ln r` (Eq. (5.22)) lies within `tolerance` of the formal
  order.

  ```json
  { "kind": "order-of-accuracy", "formalOrder": {...}, "tolerance": {...},
    "levels": [ { "spacing": {...}, "error": {...} }, ... ], "quantity": "L2 norm of the error" }
  ```

* `grid-convergence` (solution verification, exact solution unknown): one result on two or three
  meshes refined by a constant factor `r`, fine first. The claim: the uncertainty `U` is at least
  Roache's grid convergence index, with the factor of safety and the order of the rule
  `"oberkampf-roy-2010-table-8.1"` (Section 8.6.2, Table 8.1, Eq. (8.78)).

  ```json
  { "kind": "grid-convergence", "rule": "oberkampf-roy-2010-table-8.1",
    "refinementRatio": {...}, "formalOrder": 2, "solutions": [ f₁, f₂, f₃ ],
    "uncertainty": {...}, "quantity": "drag coefficient" }
  ```

## Main definitions

* `Cert.OrderOfAccuracyLit`, `Cert.VerifiedOrderOfAccuracy`, `Cert.verifyOrderOfAccuracyJson`.
* `Cert.GridConvergenceLit`, `Cert.VerifiedGridConvergence`, `Cert.verifyGridConvergenceJson`.

## Main statements

* `Cert.VerifiedOrderOfAccuracy.mem`: **`p_f − tol ≤ p̂ ≤ p_f + tol`** on the two finest meshes.
* `Cert.VerifiedGridConvergence.gci_le`: **`GCI ≤ U`** (Table 8.1, two or three meshes).

## Tags

certificate, JSON, code verification, solution verification, order of accuracy,
grid convergence index
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Verification

/-- One mesh of an order-of-accuracy study. -/
structure OrderLevelLit where
  /-- Mesh spacing (or time step), in any unit. -/
  spacing : RatLit
  /-- Discretization error against the exact solution (a norm, or a positive error). -/
  error : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `order-of-accuracy` certificate. -/
structure OrderOfAccuracyLit where
  /-- Must be `"order-of-accuracy"`. -/
  kind : String
  /-- Formal order of the scheme. -/
  formalOrder : RatLit
  /-- Largest accepted difference between observed and formal order. -/
  tolerance : RatLit
  /-- The meshes, coarse to fine. -/
  levels : Array OrderLevelLit
  /-- What the error measures (for the report). -/
  quantity : Option String := none
  deriving FromJson, ToJson, Repr

/-- The check on the two finest meshes: spacings `h_c > h_f > 0`, positive errors, and
`p_f − tol ≤ p̂ ≤ p_f + tol` written as comparisons of fractions (`r = h_c / h_f`). -/
def OrderCheck (hc hf ec ef pf tol : ℚ) : Prop :=
  0 < hf ∧ hf < hc ∧ 0 < ef ∧ 0 < ec ∧ 0 ≤ tol ∧
    (hc / hf) ^ (pf - tol).num ≤ (ec / ef) ^ (pf - tol).den ∧
    (ec / ef) ^ (pf + tol).den ≤ (hc / hf) ^ (pf + tol).num

instance (hc hf ec ef pf tol : ℚ) : Decidable (OrderCheck hc hf ec ef pf tol) := by
  unfold OrderCheck; infer_instance

/-- A verified `order-of-accuracy` certificate (the two finest meshes). -/
structure VerifiedOrderOfAccuracy where
  /-- Coarse and fine spacing. -/
  hc : ℚ
  /-- Fine spacing. -/
  hf : ℚ
  /-- Coarse error. -/
  ec : ℚ
  /-- Fine error. -/
  ef : ℚ
  /-- Formal order. -/
  pf : ℚ
  /-- Tolerance. -/
  tol : ℚ
  /-- Number of meshes in the study. -/
  levels : ℕ
  /-- **Proof** of the check. -/
  ok : OrderCheck hc hf ec ef pf tol

/-- **The observed order on the two finest meshes is within the tolerance of the formal order**:
`p_f − tol ≤ ln (e_c / e_f) / ln (h_c / h_f) ≤ p_f + tol`, over the reals. -/
theorem VerifiedOrderOfAccuracy.mem (V : VerifiedOrderOfAccuracy) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤ observedOrder ((V.hc / V.hf : ℚ) : ℝ) V.ec V.ef ∧
      observedOrder ((V.hc / V.hf : ℚ) : ℝ) V.ec V.ef ≤ ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨hf, hfc, hef, hec, -, hlo, hhi⟩ := V.ok
  have hr : (1 : ℝ) < ((V.hc / V.hf : ℚ) : ℝ) := by
    have : (1 : ℚ) < V.hc / V.hf := (one_lt_div hf).2 hfc
    exact_mod_cast this
  have hc' : (0 : ℝ) < V.ec := by exact_mod_cast hec
  have hf' : (0 : ℝ) < V.ef := by exact_mod_cast hef
  constructor
  · have key := le_observedOrder_iff hr hc' hf' (V.pf - V.tol).num (V.pf - V.tol).den_pos
    have e : (((V.pf - V.tol : ℚ)) : ℝ) = ((V.pf - V.tol).num : ℝ) / (V.pf - V.tol).den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [e, key]
    exact_mod_cast hlo
  · have key := observedOrder_le_iff hr hc' hf' (V.pf + V.tol).num (V.pf + V.tol).den_pos
    have e : (((V.pf + V.tol : ℚ)) : ℝ) = ((V.pf + V.tol).num : ℝ) / (V.pf + V.tol).den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [e, key]
    exact_mod_cast hhi

/-- A fraction in floating point, also when its numerator and denominator are huge (for messages
only). -/
def verificationFloat (q : ℚ) : Float := Float.ofInt ⌊q * 2 ^ 64⌋ / Float.ofNat (2 ^ 64)

/-- The observed order of two meshes, in floating point (for messages only). -/
def approxOrder (hc hf ec ef : ℚ) : Float :=
  let f := verificationFloat
  Float.log (f ec / f ef) / Float.log (f hc / f hf)

/-- A float, for messages, with three decimals. -/
def showFloat3 (x : Float) : String :=
  if x.isNaN || x.isInf then "undefined" else
  let k : Int := (x * 1000).round.toInt64.toInt
  let s := if k < 0 then "-" else ""
  let a := k.natAbs
  let frac := toString (a % 1000)
  s!"{s}{a / 1000}.{String.ofList (List.replicate (3 - frac.length) '0')}{frac}"

/-- Validate a raw `order-of-accuracy` certificate. -/
def verifyOrderOfAccuracy (cert : OrderOfAccuracyLit) : Except String VerifiedOrderOfAccuracy := do
  unless cert.kind = "order-of-accuracy" do
    throw s!"kind: expected \"order-of-accuracy\", got \"{cert.kind}\""
  checkVector "formalOrder, tolerance" #[cert.formalOrder, cert.tolerance] 2
  let n := cert.levels.size
  unless 2 ≤ n do throw s!"levels: at least two meshes needed, got {n}"
  for l in cert.levels, i in [0:n] do
    checkVector s!"levels[{i}]" #[l.spacing, l.error] 2
    unless decide (0 < l.spacing.toRat) do throw s!"levels[{i}].spacing: must be positive"
    unless decide (0 < l.error.toRat) do
      throw s!"levels[{i}].error: must be positive (a zero error gives no order)"
  for i in [1:n] do
    let a := (cert.levels.getD (i - 1) default).spacing.toRat
    let b := (cert.levels.getD i default).spacing.toRat
    unless decide (b < a) do
      throw s!"levels[{i}].spacing: the meshes go from coarse to fine, so it must be below \
        {showShort a}"
  let c := cert.levels.getD (n - 2) default
  let f := cert.levels.getD (n - 1) default
  let hc := c.spacing.toRat
  let hf := f.spacing.toRat
  let ec := c.error.toRat
  let ef := f.error.toRat
  let pf := cert.formalOrder.toRat
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if hok : OrderCheck hc hf ec ef pf tol then
    pure ⟨hc, hf, ec, ef, pf, tol, n, hok⟩
  else
    throw s!"observed order on the two finest meshes ≈ {showFloat3 (approxOrder hc hf ec ef)}, \
      not within {showShort tol} of the formal order {showShort pf} (Oberkampf and Roy 2010, \
      Eq. (5.22)). A mismatch points to a coding mistake, a mistake in the exact solution, or \
      meshes outside the asymptotic range"

/-- Parse a JSON string and `verifyOrderOfAccuracy` it. -/
def verifyOrderOfAccuracyJson (s : String) : Except String VerifiedOrderOfAccuracy := do
  let j ← Json.parse s
  let cert ← fromJson? (α := OrderOfAccuracyLit) j
  verifyOrderOfAccuracy cert

/-- The rule of the `grid-convergence` kind: Oberkampf and Roy (2010), Section 8.6.2, Table 8.1. -/
def gciRule : String := "oberkampf-roy-2010-table-8.1"

/-- Raw (untrusted) `grid-convergence` certificate. -/
structure GridConvergenceLit where
  /-- Must be `"grid-convergence"`. -/
  kind : String
  /-- Must be `"oberkampf-roy-2010-table-8.1"`. -/
  rule : String
  /-- Constant refinement factor `r > 1` (coarse spacing over fine spacing). -/
  refinementRatio : RatLit
  /-- Formal order of the scheme (a whole number, at least 1). -/
  formalOrder : Nat
  /-- The result on each mesh, fine first: two or three values. -/
  solutions : Array RatLit
  /-- Claimed numerical uncertainty of the fine result, in its units. -/
  uncertainty : RatLit
  /-- What the result is (for the report). -/
  quantity : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `grid-convergence` certificate. -/
inductive VerifiedGridConvergence where
  /-- Three meshes. -/
  | three (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) (ok : GridConvergence.Check r pf f₁ f₂ f₃ U)
  /-- Two meshes. -/
  | two (r : ℚ) (pf : ℕ) (f₁ f₂ U : ℚ) (ok : GridConvergence.TwoCheck r pf f₁ f₂ U)

/-- **The claimed uncertainty is at least the grid convergence index** of Table 8.1
(Eq. (8.78)), with the real logarithm, power and square root. -/
theorem VerifiedGridConvergence.gci_le (V : VerifiedGridConvergence) :
    match V with
    | .three r pf f₁ f₂ f₃ U _ =>
        GridConvergence.gci (GridConvergence.table81 r pf f₁ f₂ f₃).1 r
          (GridConvergence.table81 r pf f₁ f₂ f₃).2 f₁ f₂ ≤ U
    | .two r pf f₁ f₂ U _ => GridConvergence.gci (GridConvergence.fsOther : ℝ) r pf f₁ f₂ ≤ U := by
  cases V with
  | three r pf f₁ f₂ f₃ U ok => exact ok.gci_le
  | two r pf f₁ f₂ U ok => exact ok.gci_le

/-- Validate a raw `grid-convergence` certificate. -/
def verifyGridConvergence (cert : GridConvergenceLit) : Except String VerifiedGridConvergence := do
  unless cert.kind = "grid-convergence" do
    throw s!"kind: expected \"grid-convergence\", got \"{cert.kind}\""
  unless cert.rule = gciRule do
    throw s!"rule: \"{cert.rule}\" is unknown; the known rule is \"{gciRule}\""
  checkVector "refinementRatio, uncertainty" #[cert.refinementRatio, cert.uncertainty] 2
  let n := cert.solutions.size
  unless n = 2 ∨ n = 3 do throw s!"solutions: two or three meshes (fine first), got {n}"
  checkVector "solutions" cert.solutions n
  let r := cert.refinementRatio.toRat
  let pf := cert.formalOrder
  let U := cert.uncertainty.toRat
  let f₁ := (cert.solutions.getD 0 default).toRat
  let f₂ := (cert.solutions.getD 1 default).toRat
  unless decide (1 < r) do throw "refinementRatio: must be above 1 (coarse spacing / fine)"
  unless 0 < pf do throw "formalOrder: must be at least 1"
  unless decide (0 ≤ U) do throw "uncertainty: must be nonnegative"
  if n = 2 then
    if hok : GridConvergence.TwoCheck r pf f₁ f₂ U then pure (.two r pf f₁ f₂ U hok)
    else
      throw s!"uncertainty: {showShort U} is below the GCI with two meshes, \
        3 |f₂ − f₁| / (r^{pf} − 1) = {showShort (3 * |f₂ - f₁| / (r ^ pf - 1))} \
        (Oberkampf and Roy 2010, Section 8.6.2)"
  else
    let f₃ := (cert.solutions.getD 2 default).toRat
    unless f₂ ≠ f₁ do
      throw "solutions: the two finest results are equal, so no order can be observed; \
        Table 8.1 does not apply"
    let R := GridConvergence.ratio f₁ f₂ f₃
    unless decide (0 < R) do
      throw s!"solutions: oscillating convergence (R = (f₃ − f₂) / (f₂ − f₁) = {showShort R} ≤ 0): \
        the observed order is undefined and Table 8.1 does not apply"
    if hok : GridConvergence.Check r pf f₁ f₂ f₃ U then pure (.three r pf f₁ f₂ f₃ U hok)
    else
      let c := GridConvergence.caseOf r pf R
      let need : String := match c with
        | .agree => showShort (c.fs * |f₂ - f₁| / (r ^ pf - 1))
        | .formal => showShort (c.fs * |f₂ - f₁| / (r ^ pf - 1))
        | .observed => showShort (c.fs * |f₂ - f₁| / (R - 1))
        | .half => s!"3 |f₂ − f₁| / (√r − 1) ≈ \
            {showFloat3 (3 * verificationFloat |f₂ - f₁| / ((verificationFloat r).sqrt - 1))}"
      throw s!"uncertainty: {showShort U} is below the GCI of Table 8.1, {need} \
        ({c.describe}, factor of safety {showShort c.fs})"

/-- Parse a JSON string and `verifyGridConvergence` it. -/
def verifyGridConvergenceJson (s : String) : Except String VerifiedGridConvergence := do
  let j ← Json.parse s
  let cert ← fromJson? (α := GridConvergenceLit) j
  verifyGridConvergence cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreVerification

open Englib.Run Englib.Cert Englib.Verification

/-- Checks `order-of-accuracy` certificates. -/
def checkOrderOfAccuracy : KindCheck := .simple fun contents => do
  let V ← verifyOrderOfAccuracyJson contents
  let few := if V.levels < 4 then
      ["at least four meshes, to show the asymptotic range (Oberkampf and Roy 2010, \
        Section 5.5.1, step 5): this study has " ++ toString V.levels]
    else []
  pure ("verified",
    s!"  (observed order ≈ {showFloat3 (approxOrder V.hc V.hf V.ec V.ef)} on the two finest \
      meshes, formal {showShort V.pf} ± {showShort V.tol}; ",
    few ++ ["errors computed against an exact solution of the same mathematical model \
        (the checker trusts the error values)",
      "systematic mesh refinement (Section 5.4)",
      "round-off and iterative errors at most 1% of the finest discretization error \
        (Section 5.3.2.2)"])

/-- Checks `grid-convergence` certificates. -/
def checkGridConvergence : KindCheck := .simple fun contents => do
  let V ← verifyGridConvergenceJson contents
  let detail : String := match V with
    | .two r pf f₁ f₂ U _ =>
        s!"  (two meshes: GCI = {showShort (3 * |f₂ - f₁| / (r ^ pf - 1))} ≤ U = {showShort U}, \
          factor of safety 3, formal order {pf}; "
    | .three r pf f₁ f₂ f₃ U _ =>
        let R := GridConvergence.ratio f₁ f₂ f₃
        let c := GridConvergence.caseOf r pf R
        let p := showFloat3 (Float.log (verificationFloat R) / Float.log (verificationFloat r))
        let ext : String := match c with
          | .agree | .formal =>
            s!", Richardson estimate {showShort (f₁ + (f₁ - f₂) / (r ^ pf - 1))}"
          | .observed => s!", Richardson estimate {showShort (f₁ + (f₁ - f₂) / (R - 1))}"
          | .half => ""
        s!"  (three meshes: observed order ≈ {p}: {c.describe}, factor \
          of safety {showShort c.fs}{ext}; U = {showShort U}; "
  pure ("covered", detail,
    ["systematic mesh refinement by a constant factor (Section 5.4)",
      "round-off and iterative errors two orders of magnitude below the discretization error \
        (Section 8.3.3.5)",
      "the GCI estimates an uncertainty (aimed at 95% coverage), it does not bound the error; \
        far from the asymptotic range no factor of safety is guaranteed (Section 8.6.1)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "order-of-accuracy", check := checkOrderOfAccuracy },
  { kind := "grid-convergence", check := checkGridConvergence }]

end Englib.Cert.Kinds.CoreVerification
