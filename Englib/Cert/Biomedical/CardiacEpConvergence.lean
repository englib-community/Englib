/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.CardiacTestProblems
public import Englib.Core.Elementary.CosPi
public import Englib.Core.Elementary.Sqrt
public import Englib.Core.Interval
public import Englib.Core.Verification.Order

/-!
# Cardiac electrophysiology solver verification certificates (JSON)

A `cardiac-ep-convergence` certificate gives the transmembrane voltage `V` computed by a cardiac
electrophysiology solver for one of the FDA test problems (`Englib.Biomedical.CardiacTestProblems`:
monodomain or bidomain, 1D to 3D; FDA/CDRH, *Verification Test Problems Cardiac
Electrophysiology Modeling Software*, 2023) at a time `T`, on structured grids refined from
coarse to fine. The checker computes the exact solution `V = √(1 + T) ∏ cos(j π x_j)` itself, with
proved rational bounds, finds the largest nodal error on each grid, and checks that on the two
finest grids the observed order of convergence is within `tolerance` of `formalOrder`
(Oberkampf and Roy 2010, Eq. (5.22)). Nothing computed by the solver is trusted but the values
of `V`.

```json
{ "kind": "cardiac-ep-convergence", "problem": "monodomain-1d", "time": {...},
  "formalOrder": {...}, "tolerance": {...},
  "levels": [ { "spacing": {...}, "axes": [[x₀, x₁, ...]], "V": [...] }, ... ] }
```

`axes` lists the coordinates along each direction; `V` lists the values at the grid nodes, with
the last direction varying fastest.

## Main definitions

* `Cert.CardiacEpLit`, `Cert.VerifiedCardiacEp`, `Cert.verifyCardiacEpJson`.
* `Cert.CardiacEp.levelError`: the largest error at the nodes against the exact `V`.

## Main statements

* `Cert.CardiacEp.exact_eq`: the reference is `CardiacTestProblems.V` with modes `1, 2, 3`.
* `Cert.VerifiedCardiacEp.error_le`: **the largest nodal error of each grid is at most the
  reported bound**.
* `Cert.VerifiedCardiacEp.order`: **the observed order on the two finest grids is within the
  tolerance of the formal order**.

## Tags

certificate, JSON, cardiac electrophysiology, monodomain, bidomain, code verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

namespace CardiacEp

open Englib Englib.TrigBounds

/-- A rational interval seen in `ℝ`. -/
def ivR (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

lemma ivR_mul (I J : Interval ℚ) : ivR (Interval.mul I J) = Interval.mul (ivR I) (ivR J) := by
  simp [ivR, Interval.mul]

/-- A grid coordinate `a` with bounds `lo`, `hi` of the cosine of its mode. -/
abbrev Entry := ℚ × ℚ × ℚ

/-- The entry `(a, lo, hi)` holds the bounds of `cos (m π a)`. -/
def EntryOk (m : ℕ) (e : Entry) : Prop :=
  e.2.1 = cosPiLo (m * e.1) ∧ e.2.2 = cosPiHi (m * e.1)

instance (m : ℕ) (e : Entry) : Decidable (EntryOk m e) := by unfold EntryOk; infer_instance

/-- The tables of the directions `m, m + 1, …` hold the right bounds. -/
def TablesOk : ℕ → List (List Entry) → Prop
  | _, [] => True
  | m, T :: Ts => (∀ e ∈ T, EntryOk m e) ∧ TablesOk (m + 1) Ts

/-- `TablesOk` is decidable. -/
def decTablesOk : ∀ (m : ℕ) (Ts : List (List Entry)), Decidable (TablesOk m Ts)
  | _, [] => isTrue trivial
  | m, T :: Ts =>
    haveI := decTablesOk (m + 1) Ts
    inferInstanceAs (Decidable ((∀ e ∈ T, EntryOk m e) ∧ TablesOk (m + 1) Ts))

instance (m : ℕ) (Ts : List (List Entry)) : Decidable (TablesOk m Ts) := decTablesOk m Ts

/-- A node: its entries hold the right bounds for the directions `m, m + 1, …`. -/
def NodeOk : ℕ → List Entry → Prop
  | _, [] => True
  | m, e :: es => EntryOk m e ∧ NodeOk (m + 1) es

/-- The nodes of the grid: every choice of one entry per direction, the last varying fastest. -/
def grid : List (List Entry) → List (List Entry)
  | [] => [[]]
  | T :: Ts => T.flatMap fun e => (grid Ts).map (e :: ·)

lemma nodeOk_of_mem_grid : ∀ (m : ℕ) (Ts : List (List Entry)), TablesOk m Ts →
    ∀ n ∈ grid Ts, NodeOk m n
  | _, [], _, n, hn => by
    simp only [grid, List.mem_singleton] at hn
    subst hn
    trivial
  | m, T :: Ts, ⟨hT, hTs⟩, n, hn => by
    simp only [grid, List.mem_flatMap, List.mem_map] at hn
    obtain ⟨e, he, n', hn', rfl⟩ := hn
    exact ⟨hT e he, nodeOk_of_mem_grid (m + 1) Ts hTs n' hn'⟩

/-- `∏ cos ((m + j) π a_j)` over the coordinates of a node. -/
noncomputable def realProd : ℕ → List ℚ → ℝ
  | _, [] => 1
  | m, a :: as => Real.cos (m * Real.pi * a) * realProd (m + 1) as

/-- The interval of a node's product of cosines. -/
def nodeIv : List Entry → Interval ℚ
  | [] => Interval.const 1
  | e :: es => Interval.mul ⟨e.2.1, e.2.2⟩ (nodeIv es)

lemma mem_nodeIv : ∀ (m : ℕ) (n : List Entry), NodeOk m n →
    Interval.Mem (realProd m (n.map Prod.fst)) (ivR (nodeIv n))
  | _, [], _ => by simp [realProd, nodeIv, ivR, Interval.const, Interval.Mem]
  | m, e :: es, ⟨⟨h1, h2⟩, hes⟩ => by
    rw [List.map_cons, realProd, nodeIv, ivR_mul]
    refine Interval.mem_mul ?_ (mem_nodeIv (m + 1) es hes)
    have a := cosPiLo_le (m * e.1)
    have b := le_cosPiHi (m * e.1)
    have hc : Real.cos (Real.pi * ((m * e.1 : ℚ) : ℝ)) = Real.cos (m * Real.pi * e.1) := by
      push_cast; ring_nf
    rw [hc] at a b
    exact ⟨by simpa [ivR, h1] using a, by simpa [ivR, h2] using b⟩

/-- **The reference is the exact solution**: `√(1 + T) ∏ cos ((j + 1) π c_j)` is
`CardiacTestProblems.V` with modes `1, 2, …` at the point `c`. -/
theorem exact_eq (T : ℝ) (c : List ℚ) :
    √(1 + T) * realProd 1 c =
      CardiacTestProblems.V (fun j : Fin c.length => (j : ℕ) + 1) T (fun j => (c.get j : ℝ)) := by
  unfold CardiacTestProblems.V CardiacTestProblems.F
  congr 1
  suffices h : ∀ (m : ℕ) (c : List ℚ), realProd m c =
      ∏ j : Fin c.length, Real.cos (((j : ℕ) + m : ℕ) * Real.pi * (c.get j : ℝ)) by
    rw [h]
  intro m c
  induction c generalizing m with
  | nil => simp [realProd]
  | cons a as ih =>
    change _ = ∏ j : Fin (as.length + 1),
      Real.cos (((j : ℕ) + m : ℕ) * Real.pi * ((a :: as).get j : ℝ))
    rw [realProd, ih, Fin.prod_univ_succ]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]
      congr 2
      push_cast
      ring

/-- The largest and the smallest possible error `|v − y|` for `y` in `I`. -/
def errHi (v : ℚ) (I : Interval ℚ) : ℚ := max |v - I.lo| |v - I.hi|

/-- The smallest possible error `|v − y|` for `y` in `I`. -/
def errLo (v : ℚ) (I : Interval ℚ) : ℚ :=
  if I.lo ≤ v ∧ v ≤ I.hi then 0 else min |v - I.lo| |v - I.hi|

lemma err_mem {v : ℚ} {I : Interval ℚ} {y : ℝ} (hy : Interval.Mem y (ivR I)) :
    (errLo v I : ℝ) ≤ |(v : ℝ) - y| ∧ |(v : ℝ) - y| ≤ errHi v I := by
  obtain ⟨h1, h2⟩ := hy
  simp only [ivR] at h1 h2
  constructor
  · unfold errLo
    split_ifs with h
    · simp
    · push_cast
      rcases not_and_or.1 h with h' | h'
      · have : (v : ℝ) < I.lo := by exact_mod_cast lt_of_not_ge h'
        refine min_le_of_left_le ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
      · have : (I.hi : ℝ) < v := by exact_mod_cast lt_of_not_ge h'
        refine min_le_of_right_le ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
  · unfold errHi
    push_cast
    rcases le_total (v : ℝ) y with h | h
    · refine le_max_of_le_right ?_
      rw [abs_of_nonpos (by linarith)]
      exact (by linarith : -((v : ℝ) - y) ≤ -((v : ℝ) - I.hi)).trans (neg_le_abs _)
    · refine le_max_of_le_left ?_
      rw [abs_of_nonneg (by linarith)]
      exact (by linarith : (v : ℝ) - y ≤ v - I.lo).trans (le_abs_self _)

/-- The interval of `√(1 + T)`. -/
def sqrtIv (T : ℚ) : Interval ℚ := ⟨SqrtBounds.lo (1 + T), SqrtBounds.hi (1 + T)⟩

/-- The interval of the exact `V` at a node. -/
def exactIv (T : ℚ) (n : List Entry) : Interval ℚ := Interval.mul (sqrtIv T) (nodeIv n)

/-- The exact `V` at a node (over the reals). -/
noncomputable def exactV (T : ℚ) (n : List Entry) : ℝ :=
  √(1 + (T : ℝ)) * realProd 1 (n.map Prod.fst)

/-- A grid: spacing, tables of the directions, values at the nodes. -/
structure EpGrid where
  /-- Mesh spacing. -/
  h : ℚ
  /-- Coordinates and cosine bounds, one table per direction. -/
  tables : List (List Entry)
  /-- Computed `V` at the nodes, in the order of `grid`. -/
  values : List ℚ

/-- **The largest error at the nodes** of a grid: `max |V_h − V(T, x)|`, `0` without nodes. -/
noncomputable def levelError (T : ℚ) (L : EpGrid) : ℝ :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max |(p.2 : ℝ) - exactV T p.1| acc) 0

/-- Upper bound of `levelError`. -/
def levelHi (T : ℚ) (L : EpGrid) : ℚ :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max (errHi p.2 (exactIv T p.1)) acc) 0

/-- Lower bound of `levelError`. -/
def levelLo (T : ℚ) (L : EpGrid) : ℚ :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max (errLo p.2 (exactIv T p.1)) acc) 0

/-- A grid is consistent: right tables, one value per node. -/
def LevelOk (L : EpGrid) : Prop := TablesOk 1 L.tables ∧ (grid L.tables).length = L.values.length

instance (L : EpGrid) : Decidable (LevelOk L) := by unfold LevelOk; infer_instance

lemma foldr_bounds {α : Type*} (ps : List α) (f : α → ℝ) (lo hi : α → ℚ)
    (h : ∀ p ∈ ps, (lo p : ℝ) ≤ f p ∧ f p ≤ hi p) :
    ((ps.foldr (fun p acc => max (lo p) acc) 0 : ℚ) : ℝ) ≤
        ps.foldr (fun p acc => max (f p) acc) 0 ∧
      ps.foldr (fun p acc => max (f p) acc) 0 ≤
        ((ps.foldr (fun p acc => max (hi p) acc) 0 : ℚ) : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨h1, h2⟩ := h p (by simp)
    simp only [List.foldr_cons]
    push_cast
    exact ⟨max_le_max h1 ih1, max_le_max h2 ih2⟩

/-- **The largest nodal error lies between the two bounds.** -/
theorem levelError_mem {T : ℚ} (hT : SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T))
    (SqrtBounds.hi (1 + T))) {L : EpGrid} (hL : LevelOk L) :
    (levelLo T L : ℝ) ≤ levelError T L ∧ levelError T L ≤ levelHi T L := by
  unfold levelLo levelError levelHi
  refine foldr_bounds _ _ _ _ fun p hp => ?_
  have hn := nodeOk_of_mem_grid 1 L.tables hL.1 p.1 (List.of_mem_zip hp).1
  refine err_mem ?_
  unfold exactIv exactV
  rw [ivR_mul]
  refine Interval.mem_mul ⟨?_, ?_⟩ (mem_nodeIv 1 p.1 hn)
  · have := SqrtBounds.lo_le hT
    simpa [ivR, sqrtIv] using this
  · have := SqrtBounds.le_hi hT
    simpa [ivR, sqrtIv] using this

end CardiacEp

open CardiacEp

/-- One grid in JSON. -/
structure CardiacEpLevelLit where
  /-- Mesh spacing. -/
  spacing : RatLit
  /-- Coordinates along each direction. -/
  axes : Array (Array RatLit)
  /-- Computed `V` at the nodes, the last direction varying fastest. -/
  V : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `cardiac-ep-convergence` certificate. -/
structure CardiacEpLit where
  /-- Must be `"cardiac-ep-convergence"`. -/
  kind : String
  /-- `monodomain-1d`, `-2d`, `-3d` or `bidomain-1d`, `-2d`, `-3d` (FDA 2023, Section 3). -/
  problem : String
  /-- Time of the comparison (at least 0). -/
  time : RatLit
  /-- Formal order of convergence of the solver in the refinement parameter. -/
  formalOrder : RatLit
  /-- Largest accepted difference between observed and formal order. -/
  tolerance : RatLit
  /-- The grids, coarse to fine. -/
  levels : Array CardiacEpLevelLit
  /-- Name of the solver (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- The order test on the two finest grids, with the bounds of their errors. -/
def CardiacOrderCheck (hc hf cLo cHi fLo fHi pf tol : ℚ) : Prop :=
  0 < hf ∧ hf < hc ∧ 0 < cLo ∧ 0 < fLo ∧ 0 ≤ tol ∧
    (hc / hf) ^ (pf - tol).num ≤ (cLo / fHi) ^ (pf - tol).den ∧
    (cHi / fLo) ^ (pf + tol).den ≤ (hc / hf) ^ (pf + tol).num

instance (hc hf cLo cHi fLo fHi pf tol : ℚ) :
    Decidable (CardiacOrderCheck hc hf cLo cHi fLo fHi pf tol) := by
  unfold CardiacOrderCheck; infer_instance

/-- The whole check. -/
def CardiacEpCheck (T : ℚ) (levels : List EpGrid) (c f : EpGrid) (pf tol : ℚ) : Prop :=
  0 ≤ T ∧ SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T)) ∧
    (∀ L ∈ levels, LevelOk L) ∧ LevelOk c ∧ LevelOk f ∧
    CardiacOrderCheck c.h f.h (levelLo T c) (levelHi T c) (levelLo T f) (levelHi T f) pf tol

instance (T : ℚ) (levels : List EpGrid) (c f : EpGrid) (pf tol : ℚ) :
    Decidable (CardiacEpCheck T levels c f pf tol) := by
  unfold CardiacEpCheck; infer_instance

/-- A verified `cardiac-ep-convergence` certificate. -/
structure VerifiedCardiacEp where
  /-- Problem name. -/
  problem : String
  /-- Time. -/
  T : ℚ
  /-- All grids, coarse to fine. -/
  levels : List EpGrid
  /-- The second finest grid. -/
  c : EpGrid
  /-- The finest grid. -/
  f : EpGrid
  /-- Formal order. -/
  pf : ℚ
  /-- Tolerance. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : CardiacEpCheck T levels c f pf tol

/-- **The largest nodal error of each grid is at most the reported bound.** -/
theorem VerifiedCardiacEp.error_le (V : VerifiedCardiacEp) {L : EpGrid} (hL : L ∈ V.levels) :
    levelError V.T L ≤ levelHi V.T L :=
  (levelError_mem V.ok.2.1 (V.ok.2.2.1 L hL)).2

/-- **The observed order on the two finest grids is within the tolerance of the formal order**:
`p_f − tol ≤ ln (E_c / E_f) / ln (h_c / h_f) ≤ p_f + tol`, with the true largest nodal errors. -/
theorem VerifiedCardiacEp.order (V : VerifiedCardiacEp) :
    ((V.pf - V.tol : ℚ) : ℝ) ≤
        Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (levelError V.T V.c)
          (levelError V.T V.f) ∧
      Verification.observedOrder ((V.c.h / V.f.h : ℚ) : ℝ) (levelError V.T V.c)
          (levelError V.T V.f) ≤ ((V.pf + V.tol : ℚ) : ℝ) := by
  obtain ⟨-, hbox, -, hc, hf, hhf, hhc, hcLo, hfLo, -, hlo, hhi⟩ := V.ok
  obtain ⟨c1, c2⟩ := levelError_mem hbox hc
  obtain ⟨f1, f2⟩ := levelError_mem hbox hf
  set Ec := levelError V.T V.c
  set Ef := levelError V.T V.f
  have hr : (1 : ℝ) < ((V.c.h / V.f.h : ℚ) : ℝ) := by
    have : (1 : ℚ) < V.c.h / V.f.h := (one_lt_div hhf).2 hhc
    exact_mod_cast this
  have hcLo' : (0 : ℝ) < levelLo V.T V.c := by exact_mod_cast hcLo
  have hfLo' : (0 : ℝ) < levelLo V.T V.f := by exact_mod_cast hfLo
  have hEc : 0 < Ec := hcLo'.trans_le c1
  have hEf : 0 < Ef := hfLo'.trans_le f1
  have hfHi : (0 : ℝ) < levelHi V.T V.f := hEf.trans_le f2
  have rlo : ((levelLo V.T V.c / levelHi V.T V.f : ℚ) : ℝ) ≤ Ec / Ef := by
    push_cast
    exact div_le_div₀ hEc.le c1 hEf f2
  have rhi : Ec / Ef ≤ ((levelHi V.T V.c / levelLo V.T V.f : ℚ) : ℝ) := by
    push_cast
    exact div_le_div₀ (hEc.le.trans c2) c2 hfLo' f1
  have e (q : ℚ) : (q : ℝ) = (q.num : ℝ) / q.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  constructor
  · rw [e (V.pf - V.tol), Verification.le_observedOrder_iff hr hEc hEf _ (V.pf - V.tol).den_pos]
    have h1 : ((((V.c.h / V.f.h) ^ (V.pf - V.tol).num : ℚ)) : ℝ) ≤
        (((levelLo V.T V.c / levelHi V.T V.f) ^ (V.pf - V.tol).den : ℚ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at h1 ⊢
    refine h1.trans (pow_le_pow_left₀ ?_ (by push_cast at rlo; exact rlo) _)
    positivity
  · rw [e (V.pf + V.tol), Verification.observedOrder_le_iff hr hEc hEf _ (V.pf + V.tol).den_pos]
    have h1 : ((((levelHi V.T V.c / levelLo V.T V.f) ^ (V.pf + V.tol).den : ℚ)) : ℝ) ≤
        (((V.c.h / V.f.h) ^ (V.pf + V.tol).num : ℚ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at h1 ⊢
    refine (pow_le_pow_left₀ (div_pos hEc hEf).le (by push_cast at rhi; exact rhi) _).trans h1

/-- The dimension of an FDA problem, or `none`. -/
def cardiacProblemDim : String → Option ℕ
  | "monodomain-1d" | "bidomain-1d" => some 1
  | "monodomain-2d" | "bidomain-2d" => some 2
  | "monodomain-3d" | "bidomain-3d" => some 3
  | _ => none

/-- The tables of the directions of a grid: each coordinate with the bounds of its cosine. -/
def cardiacTables (axes : List (List ℚ)) : List (List Entry) :=
  (axes.zipIdx 1).map fun (ax, m) =>
    ax.map fun a => (a, TrigBounds.cosPiLo (m * a), TrigBounds.cosPiHi (m * a))

/-- A float with three decimals, for messages. -/
def showFloat3Cardiac (x : Float) : String :=
  if x.isNaN || x.isInf then "undefined" else
  let k : Int := (x * 1000).round.toInt64.toInt
  let a := k.natAbs
  let sign := if k < 0 then "-" else ""
  let frac := toString (a % 1000)
  sign ++ s!"{a / 1000}." ++ String.ofList (List.replicate (3 - frac.length) '0') ++ frac

/-- Validate a raw `cardiac-ep-convergence` certificate. -/
def verifyCardiacEp (cert : CardiacEpLit) : Except String VerifiedCardiacEp := do
  unless cert.kind = "cardiac-ep-convergence" do
    throw s!"kind: expected \"cardiac-ep-convergence\", got \"{cert.kind}\""
  let some d := cardiacProblemDim cert.problem
    | throw s!"problem: \"{cert.problem}\" is not one of monodomain-1d, -2d, -3d, \
        bidomain-1d, -2d, -3d"
  checkVector "time, formalOrder, tolerance" #[cert.time, cert.formalOrder, cert.tolerance] 3
  let T := cert.time.toRat
  unless decide (0 ≤ T) do throw "time: must be at least 0"
  let n := cert.levels.size
  unless 2 ≤ n do throw s!"levels: at least two grids needed, got {n}"
  let mut levels : List EpGrid := []
  for L in cert.levels, i in [0:n] do
    checkVector s!"levels[{i}].spacing" #[L.spacing] 1
    unless decide (0 < L.spacing.toRat) do throw s!"levels[{i}].spacing: must be positive"
    unless L.axes.size = d do
      throw s!"levels[{i}].axes: {L.axes.size} directions for a problem in {d}"
    let mut count := 1
    for ax in L.axes, j in [0:d] do
      unless 0 < ax.size do throw s!"levels[{i}].axes[{j}]: no coordinates"
      checkVector s!"levels[{i}].axes[{j}]" ax ax.size
      for a in ax do
        unless decide (0 ≤ a.toRat ∧ a.toRat ≤ 1) do
          throw s!"levels[{i}].axes[{j}]: {showShort a.toRat} is outside the domain [0, 1]"
      count := count * ax.size
    unless L.V.size = count do
      throw s!"levels[{i}].V: {L.V.size} values for {count} nodes"
    checkVector s!"levels[{i}].V" L.V count
    let axes := L.axes.toList.map fun ax => ax.toList.map RatLit.toRat
    levels := levels ++
      [EpGrid.mk L.spacing.toRat (cardiacTables axes) (L.V.toList.map RatLit.toRat)]
  for i in [1:n] do
    unless decide ((levels.getD i ⟨0, [], []⟩).h < (levels.getD (i - 1) ⟨0, [], []⟩).h) do
      throw s!"levels[{i}].spacing: the grids go from coarse to fine"
  let c := levels.getD (n - 2) ⟨0, [], []⟩
  let f := levels.getD (n - 1) ⟨0, [], []⟩
  let pf := cert.formalOrder.toRat
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if hok : CardiacEpCheck T levels c f pf tol then
    pure ⟨cert.problem, T, levels, c, f, pf, tol, hok⟩
  else
    unless decide (SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T))) do
      throw "internal: square root bounds"
    unless decide (LevelOk c ∧ LevelOk f ∧ ∀ L ∈ levels, LevelOk L) do
      throw "internal: grid tables"
    let cLo := levelLo T c
    let fLo := levelLo T f
    unless decide (0 < cLo ∧ 0 < fLo) do
      throw "levels: the error of a fine grid is too small to be resolved by the bounds of the \
        exact solution"
    let fl (q : ℚ) : Float := Float.ofInt ⌊q * 2 ^ 64⌋ / Float.ofNat (2 ^ 64)
    let p := Float.log (fl (levelHi T c) / fl (levelHi T f)) / Float.log (fl (c.h / f.h))
    throw s!"observed order on the two finest grids ≈ {showFloat3Cardiac p} (largest nodal errors \
      {showShort (levelHi T c)} and {showShort (levelHi T f)}), not within {showShort tol} of \
      the formal order {showShort pf}"

/-- Parse a JSON string and `verifyCardiacEp` it. -/
def verifyCardiacEpJson (s : String) : Except String VerifiedCardiacEp := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CardiacEpLit) j
  verifyCardiacEp cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalCardiacEpConvergence

open Englib.Run Englib.Cert Englib.Cert.CardiacEp

/-- Checks `cardiac-ep-convergence` certificates. -/
def checkCardiacEp : KindCheck := .simple fun contents => do
  let V ← verifyCardiacEpJson contents
  let errs := ", ".intercalate
    (V.levels.map fun L => s!"h = {showShort L.h}: {showShort (levelHi V.T L)}")
  pure ("converges",
    s!"  ({V.problem}, FDA 2023; largest nodal errors of V at t = {showShort V.T}: \
      {errs}; ",
    ["the values are those of the solver on the FDA test problem (the checker trusts them)",
      "only V at the nodes is compared, not u or the extracellular potential",
      "a non-physiological cell model: the solver's equations are verified, not a heart model",
      "at least four grids in the asymptotic range (Oberkampf and Roy 2010, Section 5.5.1)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cardiac-ep-convergence", check := checkCardiacEp }]

end Englib.Cert.Kinds.BiomedicalCardiacEpConvergence
