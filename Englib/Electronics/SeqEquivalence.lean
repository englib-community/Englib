/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Electronics.Equivalence

/-!
# Two circuits with memory do the same after reset, by k-induction

`Netlist.equivalent` pairs the flip-flops of two netlists one to one. Two designs that store
their state differently (a binary counter and a Gray-code counter; a state machine before and
after its states are re-encoded) cannot be compared that way, and they may differ in states
that are never reached. This file compares what they show at their outputs, clock step after
clock step, starting from given reset states.

The method is *k-induction*, with two SAT proofs:

* **base**: from the reset states, for every input sequence, the outputs agree at steps
  `0, …, k − 1`;
* **step**: from *any* states, if the outputs agree at `k` steps in a row, they agree at the
  next step.

Each is a formula built here from the two netlists copied once per clock step (*unrolled*),
and each proof is checked by Lean's verified LRAT checker.

## Main definitions

* `Netlist.Circuit.Steps`: a run of a netlist, clock step by clock step.
* `Netlist.unrollCNF`, `Netlist.unrollOk`: the formula for `n` steps, and its check.
* `Netlist.seqOk`: the two checks of k-induction.

## Main statements

* `Netlist.unroll_sound`: what a passed `unrollOk` proves about runs.
* `Netlist.seq_equivalent`: **if both checks pass, then for every input sequence the two
  netlists, started in their reset states, give the same outputs at every clock step.**

## Implementation notes

Only the outputs are compared; the two netlists may have different numbers of flip-flops. The
step check may fail for two circuits that do agree after reset: states that are never reached
can break it. A larger `k` often helps; the checker never accepts a wrong claim either way.

## Tags

sequential equivalence, k-induction, bounded model checking, SAT, LRAT, netlist
-/

open Std.Sat

namespace Englib

namespace Netlist

namespace Circuit

variable (C : Circuit)

/-- A run of the netlist: `w t i` is the value of net `i` at clock step `t`, for the inputs
`x t`. At each step every gate does its job, and the flip-flops at step `t + 1` hold what their
D nets had at step `t`. The state at step `0` is `w 0 (nIn + j)`. -/
def Steps (x w : ℕ → ℕ → Bool) : Prop :=
  ∀ t, C.Consistent (x t) (fun j => w t (C.nIn + j)) (w t) ∧
    ∀ j < C.nFF, w (t + 1) (C.nIn + j) = w t (C.ffD.getD j 0)

/-- A run looked at from step `m` on is a run. -/
theorem Steps.shift {C : Circuit} {x w : ℕ → ℕ → Bool} (h : C.Steps x w) (m : ℕ) :
    C.Steps (fun s => x (s + m)) (fun s => w (s + m)) := by
  intro s
  refine ⟨(h (s + m)).1, fun j hj => ?_⟩
  have := (h (s + m)).2 j hj
  rwa [Nat.add_right_comm] at this

/-- The variable of net `i` at step `t`, when the netlist is copied once per step. Inputs:
`t * nIn + i`. The state at step `0`: `a + j`; at step `t + 1`: the variable of the D net at
step `t` (the same value, so the same variable). Gate `k`: `g + t * (number of gates) + k`. -/
def nv (a g : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i < C.nIn then 0 * C.nIn + i else if i < C.base then a + (i - C.nIn)
      else g + 0 * C.gates.length + (i - C.base)
  | t + 1, i => if i < C.nIn then (t + 1) * C.nIn + i
      else if i < C.base then nv a g t (C.ffD.getD (i - C.nIn) 0)
      else g + (t + 1) * C.gates.length + (i - C.base)

variable {C}

/-- The variable of an input. -/
theorem nv_in {a g t i : ℕ} (h : i < C.nIn) : C.nv a g t i = t * C.nIn + i := by
  cases t <;> simp [nv, h]

/-- The variable of a gate's net. -/
theorem nv_gate {a g t i : ℕ} (h : C.base ≤ i) :
    C.nv a g t i = g + t * C.gates.length + (i - C.base) := by
  have h1 : ¬ i < C.nIn := by unfold Circuit.base at h; omega
  have h2 : ¬ i < C.base := by omega
  cases t <;> simp [nv, h1, h2]

/-- **The variables carry the run's values**: if an assignment gives each input variable, each
step-0 state variable and each gate variable the run's value, it gives every net at every step
up to `n` its value. -/
theorem nv_val (ho : C.orderedB = true) {n a g : ℕ} {σ : ℕ → Bool} {x w : ℕ → ℕ → Bool}
    (hS : C.Steps x w) (hin : ∀ t < n, ∀ i < C.nIn, σ (t * C.nIn + i) = x t i)
    (hinit : ∀ j < C.nFF, σ (a + j) = w 0 (C.nIn + j))
    (hg : ∀ t < n, ∀ k < C.gates.length, σ (g + t * C.gates.length + k) = w t (C.base + k)) :
    ∀ t < n, ∀ i < C.size, σ (C.nv a g t i) = w t i := by
  have fC := ordered_facts ho
  intro t
  induction t with
  | zero =>
    intro hn i hi
    by_cases h1 : i < C.nIn
    · rw [nv_in h1, hin 0 hn i h1, ((hS 0).1).1 i h1]
    · by_cases h2 : i < C.base
      · simp only [nv, h1, h2, ↓reduceIte]
        rw [hinit _ (by unfold Circuit.base at h2; omega)]
        congr 1; omega
      · rw [nv_gate (by omega), hg 0 hn _ (by unfold Circuit.size at hi; omega)]
        congr 1; omega
  | succ t ih =>
    intro hn i hi
    by_cases h1 : i < C.nIn
    · rw [nv_in h1, hin _ hn i h1, ((hS _).1).1 i h1]
    · by_cases h2 : i < C.base
      · have hj : i - C.nIn < C.nFF := by unfold Circuit.base at h2; omega
        have hD : C.ffD.getD (i - C.nIn) 0 < C.size := by
          apply fC.2.2.1
          simp [List.getD_eq_getElem?_getD, hj, fC.1]
        simp only [nv, h1, h2, ↓reduceIte]
        rw [ih (by omega) _ hD, ← (hS t).2 _ hj]
        congr 1; omega
      · rw [nv_gate (by omega), hg _ hn _ (by unfold Circuit.size at hi; omega)]
        congr 1; omega

end Circuit

/-- The gates of `n` copies of a netlist, one per clock step, as `(op, input variables,
output variable)`. -/
def sideTrips (C : Circuit) (a g n : ℕ) : List (Op × List ℕ × ℕ) :=
  (List.range n).flatMap fun t => C.gates.zipIdx.map fun e =>
    (e.1.1, e.1.2.map (C.nv a g t), C.nv a g t (C.base + e.2))

/-- Lists whose maps agree agree pair by pair. -/
theorem zip_of_map_eq {f g : ℕ → Bool} :
    ∀ (l1 l2 : List ℕ), l1.map f = l2.map g → ∀ p ∈ l1.zip l2, f p.1 = g p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: l1, b :: l2, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zip_of_map_eq l1 l2 h.2 p hp

/-- Splitting `t * m + i` (with `i < m`) back into `t` and `i`. -/
theorem divmod {t i m : ℕ} (h : i < m) : (t * m + i) / m = t ∧ (t * m + i) % m = i := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- `t * m + i < n * m` when `t < n` and `i < m`. -/
theorem lt_mul {t i m n : ℕ} (ht : t < n) (h : i < m) : t * m + i < n * m :=
  Nat.lt_of_lt_of_le (by omega : t * m + i < t * m + m)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht)

/-- The variables of the copies of a netlist are below `B` when the inputs (`n * nIn`), the
step-0 state (`a + nFF`) and the gates (`g + n * (number of gates)`) are. -/
theorem Circuit.nv_lt {C : Circuit} (ho : C.orderedB = true) {n a g B : ℕ}
    (h1 : n * C.nIn ≤ B) (h2 : a + C.nFF ≤ B) (h3 : g + n * C.gates.length ≤ B) :
    ∀ t < n, ∀ i < C.size, C.nv a g t i < B := by
  have fC := ordered_facts ho
  intro t
  induction t with
  | zero =>
    intro hn i hi
    by_cases hi1 : i < C.nIn
    · rw [Circuit.nv_in hi1]; have := lt_mul hn hi1; omega
    · by_cases hi2 : i < C.base
      · simp only [Circuit.nv, hi1, hi2, ↓reduceIte]
        unfold Circuit.base at hi2; omega
      · rw [Circuit.nv_gate (by omega)]
        have := lt_mul (i := i - C.base) (m := C.gates.length) hn
          (by unfold Circuit.size at hi; omega); omega
  | succ t ih =>
    intro hn i hi
    by_cases hi1 : i < C.nIn
    · rw [Circuit.nv_in hi1]; have := lt_mul hn hi1; omega
    · by_cases hi2 : i < C.base
      · have hj : i - C.nIn < C.nFF := by unfold Circuit.base at hi2; omega
        have hD : C.ffD.getD (i - C.nIn) 0 < C.size := by
          apply fC.2.2.1
          simp [List.getD_eq_getElem?_getD, hj, fC.1]
        simp only [Circuit.nv, hi1, hi2, ↓reduceIte]
        exact ih (by omega) _ hD
      · rw [Circuit.nv_gate (by omega)]
        have := lt_mul (i := i - C.base) (m := C.gates.length) hn
          (by unfold Circuit.size at hi; omega); omega

/-- The gates of the copies of a run obey their gates, with variables below `B`. -/
theorem side_trips_ok {C : Circuit} (ho : C.orderedB = true) {n a g B : ℕ} {σ : ℕ → Bool}
    {x w : ℕ → ℕ → Bool} (hS : C.Steps x w)
    (hin : ∀ t < n, ∀ i < C.nIn, σ (t * C.nIn + i) = x t i)
    (hinit : ∀ j < C.nFF, σ (a + j) = w 0 (C.nIn + j))
    (hg : ∀ t < n, ∀ k < C.gates.length, σ (g + t * C.gates.length + k) = w t (C.base + k))
    (hlt : ∀ t < n, ∀ i < C.size, C.nv a g t i < B) :
    ∀ e ∈ sideTrips C a g n,
      (∀ x ∈ e.2.1, x < B) ∧ e.2.2 < B ∧ σ e.2.2 = e.1.eval (e.2.1.map σ) := by
  have fC := ordered_facts ho
  have hv := Circuit.nv_val ho hS hin hinit hg
  intro e he
  simp only [sideTrips, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨t, ht, ⟨g', k⟩, hm, rfl⟩ := he
  obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
  have hgd : C.gates.getD k default = g' := by simp only at hgk; rw [← hgk]; simp [hk]
  simp only at hk ⊢
  have hy : C.base + k < C.size := by unfold Circuit.size; omega
  have hins : ∀ i ∈ g'.2, i < C.size := fun i hi => by
    have := fC.2.1 k hk i (by rw [hgd]; exact hi); unfold Circuit.size; omega
  refine ⟨fun z hz => ?_, hlt t ht _ hy, ?_⟩
  · simp only [List.mem_map] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    exact hlt t ht i (hins i hi)
  · rw [hv t ht _ hy, ((hS t).1).2.2 k hk, hgd, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => (hv t ht i (hins i hi)).symm

section Unroll

variable (L R : Circuit) (n : ℕ)

/-- Where the step-0 state of `R` starts; the inputs come first (`n * nIn` variables), then
the step-0 state of `L`. -/
def aR : ℕ := n * L.nIn + L.nFF

/-- Where the gates of `L` start. -/
def gL : ℕ := aR L n + R.nFF

/-- Where the gates of `R` start. -/
def gR : ℕ := gL L R n + n * L.gates.length

/-- The first variable after all the nets: the "differ" variables start here. -/
def utop : ℕ := gR L R n + n * R.gates.length

/-- The variable of net `i` of `L` at step `t`. -/
def vL : ℕ → ℕ → ℕ := L.nv (n * L.nIn) (gL L R n)

/-- The variable of net `i` of `R` at step `t`. -/
def vR : ℕ → ℕ → ℕ := R.nv (aR L n) (gR L R n)

/-- The pairs of output variables at step `t`. -/
def outPairs (t : ℕ) : List (ℕ × ℕ) :=
  (L.outs.zip R.outs).map fun p => (vL L R n t p.1, vR L R n t p.2)

/-- The pairs to show equal: the outputs at each step of `goal`. -/
def goalPairs (goal : List ℕ) : List (ℕ × ℕ) := goal.flatMap (outPairs L R n)

/-- The first helper variable (for wide XOR gates): after the "differ" variables. -/
def uaux (goal : List ℕ) : ℕ := utop L R n + (goalPairs L R n goal).length

/-- The clauses besides the gates: the reset states, if given; "the outputs agree" at each step
of `assume`; for each pair `q` to show equal, a variable `utop + q` that is their XOR; and "one
of these is true" (some output differs at some step of `goal`). -/
def restClauses (reset : Option (List Bool × List Bool)) (assume goal : List ℕ) :
    List (List (ℕ × Bool)) :=
  let gp := goalPairs L R n goal
  ((reset.map fun r => (List.range L.nFF).map (fun j => [(n * L.nIn + j, r.1.getD j false)]) ++
      (List.range R.nFF).map fun j => [(aR L n + j, r.2.getD j false)]).getD []) ++
    (assume.flatMap fun t => (outPairs L R n t).flatMap fun p =>
      [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]) ++
    (gp.zipIdx.flatMap fun e => tableClauses .xor [e.1.1, e.1.2] (utop L R n + e.2)) ++
    [(List.range gp.length).map fun q => (utop L R n + q, true)]

/-- The formula for `n` steps: both netlists copied `n` times with shared inputs (helper
variables from `uaux`), then `restClauses`. -/
def unrollCNF (reset : Option (List Bool × List Bool)) (assume goal : List ℕ) : CNF ℕ :=
  toCNF (encGates (sideTrips L (n * L.nIn) (gL L R n) n ++ sideTrips R (aR L n) (gR L R n) n)
    (uaux L R n goal) ++ restClauses L R n reset assume goal)

/-- The check: both netlists are well formed, with the same inputs and as many outputs; the
steps named are among the `n`; and `proof` shows that `unrollCNF` has no solution. -/
def unrollOk (reset : Option (List Bool × List Bool)) (assume goal : List ℕ)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  L.orderedB && R.orderedB && L.nIn == R.nIn && L.outs.length == R.outs.length &&
    assume.all (· < n) && goal.all (· < n) &&
    Std.Tactic.BVDecide.LRAT.check proof (unrollCNF L R n reset assume goal)

end Unroll

/-- The values of two runs on the unrolled variables (below `utop`). -/
def dec (L R : Circuit) (n : ℕ) (x wL wR : ℕ → ℕ → Bool) (v : ℕ) : Bool :=
  if v < n * L.nIn then x (v / L.nIn) (v % L.nIn)
  else if v < aR L n then wL 0 (L.nIn + (v - n * L.nIn))
  else if v < gL L R n then wR 0 (R.nIn + (v - aR L n))
  else if v < gR L R n then
    wL ((v - gL L R n) / L.gates.length) (L.base + (v - gL L R n) % L.gates.length)
  else wR ((v - gR L R n) / R.gates.length) (R.base + (v - gR L R n) % R.gates.length)

/-- **What a passed `unrollOk` proves.** Take runs of the two netlists with the same inputs,
started in the reset states if they are given. If the outputs agree at each step of `assume`,
they agree at each step of `goal`. -/
theorem unroll_sound {L R : Circuit} {n : ℕ} {reset : Option (List Bool × List Bool)}
    {assume goal : List ℕ} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : unrollOk L R n reset assume goal proof = true) {x wL wR : ℕ → ℕ → Bool}
    (hL : L.Steps x wL) (hR : R.Steps x wR)
    (hreset : ∀ r ∈ reset, (∀ j < L.nFF, wL 0 (L.nIn + j) = r.1.getD j false) ∧
      ∀ j < R.nFF, wR 0 (R.nIn + j) = r.2.getD j false)
    (hA : ∀ t ∈ assume, L.outs.map (wL t) = R.outs.map (wR t)) :
    ∀ t ∈ goal, L.outs.map (wL t) = R.outs.map (wR t) := by
  simp only [unrollOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hoL, hoR⟩, hin⟩, hout⟩, hAn⟩, hGn⟩, hchk⟩ := h
  have hunsat := Std.Tactic.BVDecide.LRAT.check_sound proof _ hchk
  have fL := ordered_facts hoL
  have fR := ordered_facts hoR
  -- The pairs to show equal, with the value of "they differ".
  set gp' : List ((ℕ × ℕ) × Bool) := goal.flatMap fun t => (L.outs.zip R.outs).map fun p =>
    ((vL L R n t p.1, vR L R n t p.2), xor (wL t p.1) (wR t p.2)) with hgp'
  have hgp : goalPairs L R n goal = gp'.map Prod.fst := by
    rw [hgp', goalPairs, List.map_flatMap]
    congr 1; funext t; simp [outPairs, Function.comp_def]
  set σ : ℕ → Bool := fun v => if v < utop L R n then dec L R n x wL wR v
    else (gp'.getD (v - utop L R n) default).2 with hσ
  have hpos : ∀ v, v < utop L R n → σ v = dec L R n x wL wR v := fun v hv => by simp [hσ, hv]
  -- The two runs, on the variables.
  have hinL : ∀ t < n, ∀ i < L.nIn, σ (t * L.nIn + i) = x t i := by
    intro t ht i hi
    have h1 := lt_mul ht hi
    rw [hpos _ (by unfold utop gR gL aR; omega)]
    simp [dec, h1, divmod hi]
  have hinR : ∀ t < n, ∀ i < R.nIn, σ (t * R.nIn + i) = x t i := by
    rw [← hin]; exact hinL
  have hinitL : ∀ j < L.nFF, σ (n * L.nIn + j) = wL 0 (L.nIn + j) := by
    intro j hj
    rw [hpos _ (by unfold utop gR gL aR; omega)]
    have h1 : ¬ n * L.nIn + j < n * L.nIn := by omega
    have h2 : n * L.nIn + j < aR L n := by unfold aR; omega
    simp [dec, h1, h2]
  have hinitR : ∀ j < R.nFF, σ (aR L n + j) = wR 0 (R.nIn + j) := by
    intro j hj
    rw [hpos _ (by unfold utop gR gL; omega)]
    have h1 : ¬ aR L n + j < n * L.nIn := by unfold aR; omega
    have h2 : ¬ aR L n + j < aR L n := by omega
    have h3 : aR L n + j < gL L R n := by unfold gL; omega
    simp [dec, h1, h2, h3]
  have hgL : ∀ t < n, ∀ k < L.gates.length,
      σ (gL L R n + t * L.gates.length + k) = wL t (L.base + k) := by
    intro t ht k hk
    have hm := lt_mul ht hk
    rw [hpos _ (by unfold utop gR; omega)]
    have h1 : ¬ gL L R n + t * L.gates.length + k < n * L.nIn := by unfold gL aR; omega
    have h2 : ¬ gL L R n + t * L.gates.length + k < aR L n := by unfold gL; omega
    have h3 : ¬ gL L R n + t * L.gates.length + k < gL L R n := by omega
    have h4 : gL L R n + t * L.gates.length + k < gR L R n := by unfold gR; omega
    have h5 : gL L R n + t * L.gates.length + k - gL L R n = t * L.gates.length + k := by
      omega
    simp only [dec, h1, h2, h3, h4, ↓reduceIte, h5, divmod hk]
  have hgR : ∀ t < n, ∀ k < R.gates.length,
      σ (gR L R n + t * R.gates.length + k) = wR t (R.base + k) := by
    intro t ht k hk
    have hm := lt_mul ht hk
    rw [hpos _ (by unfold utop; omega)]
    have h1 : ¬ gR L R n + t * R.gates.length + k < n * L.nIn := by unfold gR gL aR; omega
    have h2 : ¬ gR L R n + t * R.gates.length + k < aR L n := by unfold gR gL; omega
    have h3 : ¬ gR L R n + t * R.gates.length + k < gL L R n := by unfold gR; omega
    have h4 : ¬ gR L R n + t * R.gates.length + k < gR L R n := by omega
    have h5 : gR L R n + t * R.gates.length + k - gR L R n = t * R.gates.length + k := by
      omega
    simp only [dec, h1, h2, h3, h4, ↓reduceIte, h5, divmod hk]
  have hvL := Circuit.nv_val hoL hL hinL hinitL hgL
  have hvR := Circuit.nv_val hoR hR hinR hinitR hgR
  -- Each pair of `gp'`: its variables carry the run's values.
  have hmem : ∀ e ∈ gp', xor (σ e.1.1) (σ e.1.2) = e.2 := by
    intro e he
    simp only [hgp', List.mem_flatMap, List.mem_map] at he
    obtain ⟨t, ht, p, hp, rfl⟩ := he
    obtain ⟨ha, hb⟩ := List.of_mem_zip hp
    simp only [vL, vR]
    rw [hvL t (hGn t ht) _ (fL.2.2.2 _ ha), hvR t (hGn t ht) _ (fR.2.2.2 _ hb)]
  by_contra hne
  push Not at hne
  obtain ⟨t, ht, hdiff⟩ := hne
  -- Some pair differs.
  have hex : ∃ p ∈ L.outs.zip R.outs, wL t p.1 ≠ wR t p.2 := by
    by_contra hall
    push Not at hall
    exact hdiff (map_eq_of_zip _ _ hout hall)
  obtain ⟨p, hp, hpd⟩ := hex
  have hin' : ((vL L R n t p.1, vR L R n t p.2), xor (wL t p.1) (wR t p.2)) ∈ gp' := by
    simp only [hgp', List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, p, hp, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 hin'
  -- Bounds on the variables.
  have hU : utop L R n ≤ uaux L R n goal := Nat.le_add_right _ _
  have hltL : ∀ t < n, ∀ i < L.size, vL L R n t i < utop L R n :=
    Circuit.nv_lt hoL (by unfold utop gR gL aR; omega) (by unfold utop gR gL aR; omega)
      (by unfold utop gR; omega)
  have hltR : ∀ t < n, ∀ i < R.size, vR L R n t i < utop L R n :=
    Circuit.nv_lt hoR (by rw [← hin]; unfold utop gR gL aR; omega)
      (by unfold utop gR gL; omega) (by unfold utop; omega)
  -- The gates, under σ, then under τ with the helper variables.
  have hG : ∀ e ∈ sideTrips L (n * L.nIn) (gL L R n) n ++ sideTrips R (aR L n) (gR L R n) n,
      (∀ x ∈ e.2.1, x < uaux L R n goal) ∧ e.2.2 < uaux L R n goal ∧
        σ e.2.2 = e.1.eval (e.2.1.map σ) := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := side_trips_ok hoL hL hinL hinitL hgL (B := utop L R n) hltL e he
      exact ⟨fun z hz => Nat.lt_of_lt_of_le (a z hz) hU, Nat.lt_of_lt_of_le b hU, c⟩
    · obtain ⟨a, b, c⟩ := side_trips_ok hoR hR hinR hinitR hgR (B := utop L R n) hltR e he
      exact ⟨fun z hz => Nat.lt_of_lt_of_le (a z hz) hU, Nat.lt_of_lt_of_le b hU, c⟩
  obtain ⟨τ, hτ, hsatG⟩ := encGates_ok _ (uaux L R n goal) σ hG
  have hrest : satB σ (restClauses L R n reset assume goal) = true := by
    simp only [restClauses, satB, List.all_append, Bool.and_eq_true, List.all_cons,
      List.all_nil, Bool.and_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- The reset states.
      cases reset with
      | none => simp
      | some r =>
        obtain ⟨h0L, h0R⟩ := hreset r rfl
        simp only [Option.map_some, Option.getD_some, List.all_append, List.all_map,
          List.all_eq_true, List.mem_range, Function.comp_apply, Bool.and_eq_true]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp [hinitL j hj, h0L j hj]
        · simp [hinitR j hj, h0R j hj]
    · -- The steps where the outputs agree.
      simp only [List.all_flatMap, List.all_eq_true, outPairs, List.mem_map]
      intro s hs c hc
      obtain ⟨p, hp, rfl⟩ := hc
      obtain ⟨ha, hb⟩ := List.of_mem_zip hp
      have he := zip_of_map_eq _ _ (hA s hs) p hp
      have e1 := hvL s (hAn s hs) _ (fL.2.2.2 _ ha)
      have e2 := hvR s (hAn s hs) _ (fR.2.2.2 _ hb)
      simp only [vL, vR] at *
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp only [List.any_cons, List.any_nil, e1, e2, he] <;>
        cases wR s p.2 <;> decide
    · -- The "differ" variables.
      simp only [List.all_flatMap, List.all_eq_true]
      intro e he
      obtain ⟨hj, he1⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
      have hj' : e.2 < gp'.length := by simpa [hgp] using hj
      have hg : (goalPairs L R n goal)[e.2] = gp'[e.2].1 := by simp [hgp]
      have hv : σ (utop L R n + e.2) = gp'[e.2].2 := by simp [hσ, hj']
      refine List.all_eq_true.1 (table_sat σ _ _ _ ?_)
      rw [← he1, hg, hv, ← hmem _ (List.getElem_mem hj')]
      simp [Op.eval]
    · -- Some output differs.
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
        beq_iff_eq]
      have hq' : q < (goalPairs L R n goal).length := by simpa [hgp] using hq
      refine ⟨q, hq', ?_⟩
      simp only [hσ, show ¬ utop L R n + q < utop L R n by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some,
        hqe]
      revert hpd
      cases wL t p.1 <;> cases wR t p.2 <;> simp
  have hbelow : Below (uaux L R n goal) (restClauses L R n reset assume goal) := by
    have hvb : ∀ s ∈ assume ++ goal, ∀ p ∈ outPairs L R n s,
        p.1 < utop L R n ∧ p.2 < utop L R n := by
      intro s hs p hp
      have hsn : s < n := by
        rcases List.mem_append.1 hs with h | h
        · exact hAn s h
        · exact hGn s h
      simp only [outPairs, List.mem_map] at hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
      obtain ⟨ha, hb⟩ := List.of_mem_zip hab
      exact ⟨hltL s hsn a (fL.2.2.2 _ ha), hltR s hsn b (fR.2.2.2 _ hb)⟩
    intro c hc p hp
    simp only [restClauses, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hc | hc) | hc) | rfl
    · cases reset with
      | none => simp at hc
      | some r =>
        simp only [Option.map_some, Option.getD_some, List.mem_append, List.mem_map,
          List.mem_range] at hc
        rcases hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · simp only [List.mem_singleton] at hp; subst hp
          simp only; unfold uaux utop gR gL aR; omega
        · simp only [List.mem_singleton] at hp; subst hp
          simp only; unfold uaux utop gR gL; omega
    · simp only [List.mem_flatMap] at hc
      obtain ⟨s, hs, q, hq, hc⟩ := hc
      have := hvb s (List.mem_append_left _ hs) q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;> simp only <;> omega
    · simp only [List.mem_flatMap] at hc
      obtain ⟨e, he, hc⟩ := hc
      obtain ⟨hj, he1⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
      have hmem2 := List.getElem_mem hj
      rw [he1] at hmem2
      simp only [goalPairs, List.mem_flatMap] at hmem2
      obtain ⟨s, hs, hp2⟩ := hmem2
      have := hvb s (List.mem_append_right _ hs) _ hp2
      refine table_below .xor (fun z hz => ?_) (by unfold uaux; omega) c hc p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> omega
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only; unfold uaux; omega
  have hsat : (unrollCNF L R n reset assume goal).eval τ = true := by
    rw [unrollCNF, eval_toCNF]
    have h2 := satB_congr hbelow (σ := σ) (τ := τ) fun v hv => (hτ v hv).symm
    rw [hrest] at h2
    simp only [satB] at hsatG h2
    simp only [List.all_append, hsatG, Bool.true_and]
    exact h2.symm
  have := hunsat τ
  rw [hsat] at this
  exact absurd this (by decide)

/-- The two checks of k-induction: the base (`k` steps from the reset states `reset`, proof
`pb`) and the step (`k + 1` steps from any states, proof `ps`). -/
def seqOk (L R : Circuit) (k : ℕ) (reset : List Bool × List Bool)
    (pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  unrollOk L R k (some reset) [] (List.range k) pb &&
    unrollOk L R (k + 1) none (List.range k) [k] ps

/-- **Two netlists that pass k-induction do the same after reset**: for every input sequence,
runs of the two netlists started in their reset states give the same outputs at every clock
step. -/
theorem seq_equivalent {L R : Circuit} {k : ℕ} {reset : List Bool × List Bool}
    {pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction} (h : seqOk L R k reset pb ps = true)
    {x wL wR : ℕ → ℕ → Bool} (hL : L.Steps x wL) (hR : R.Steps x wR)
    (h0L : ∀ j < L.nFF, wL 0 (L.nIn + j) = reset.1.getD j false)
    (h0R : ∀ j < R.nFF, wR 0 (R.nIn + j) = reset.2.getD j false) :
    ∀ t, L.outs.map (wL t) = R.outs.map (wR t) := by
  simp only [seqOk, Bool.and_eq_true] at h
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases htk : t < k
    · refine unroll_sound h.1 hL hR (fun r hr => ?_) (by simp) t (by simpa using htk)
      cases hr
      exact ⟨h0L, h0R⟩
    · obtain ⟨m, rfl⟩ : ∃ m, t = k + m := ⟨t - k, by omega⟩
      have := unroll_sound h.2 (hL.shift m) (hR.shift m) (by simp)
        (fun s hs => ih (s + m) (by simp at hs; omega)) k (by simp)
      simpa using this

end Netlist

end Englib
