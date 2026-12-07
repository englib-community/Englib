/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Electronics.Netlist
import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Two netlists do the same, for every input: a SAT proof, checked

Listing a truth table works for a few inputs only: 30 inputs give a billion rows. For larger
circuits, the question "do these two netlists ever give different outputs?" is turned into a
formula (a *miter*): one variable per net of each circuit, clauses that say each gate does its
job, and a clause that says some output differs. If the circuits always agree, the formula has
no solution. A SAT solver (for example CaDiCaL) finds that out and writes a proof in the LRAT
format; Lean's own LRAT checker, proved correct in Lean's standard library
(`Std.Tactic.BVDecide.LRAT.check_sound`), checks the proof. The solver is not trusted.

The formula is built here, in Lean, from the two netlists: the certificate gives only the
netlists and the proof.

## Main definitions

* `Netlist.gateClauses`: the clauses that say a gate does its job.
* `Netlist.miter`: the formula for two netlists.
* `Netlist.equivOk`: the check.

## Main statements

* `Netlist.gate_sat`: values that obey a gate satisfy its clauses.
* `Netlist.equivalent`: **if the check passes, the two netlists give the same outputs and the
  same next state for every input and state**, whatever values the nets take that obey every
  gate.

## Implementation notes

AND, NAND, OR and NOR gates give `k + 1` clauses for `k` inputs. XOR, XNOR and MUX gates
give one clause per row of their table (`2^k`), so a very wide XOR makes the formula large.

The two netlists must have the same inputs, the same number of flip-flops and the same number
of outputs. For circuits with flip-flops, this compares what each circuit does in one clock
step, with the flip-flops paired one to one.

## Tags

equivalence checking, miter, SAT, LRAT, netlist, logic
-/

open Std.Sat

namespace Englib

namespace Netlist

/-- A formula from lists of literals (`(v, true)`: variable `v`; `(v, false)`: its negation). -/
def toCNF (l : List (List (ℕ × Bool))) : CNF ℕ := ⟨(l.map CNF.Clause.ofLiterals).toArray⟩

/-- The value of `toCNF l` is that of the list of clauses. -/
theorem eval_toCNF (σ : ℕ → Bool) (l : List (List (ℕ × Bool))) :
    (toCNF l).eval σ = l.all fun c => c.any fun p => σ p.1 == p.2 := by
  simp [toCNF, CNF.eval, CNF.Clause.eval, Function.comp_def, CNF.Clause.literals_ofLiterals]

/-- The clauses that say variable `y` is `op` of the variables `xs`, one per row of the gate's
table: for each combination `a` of the inputs, "the inputs are not `a`, or `y` is `op a`".
`2^k` clauses for `k` inputs. -/
def tableClauses (op : Op) (xs : List ℕ) (y : ℕ) : List (List (ℕ × Bool)) :=
  (Circuit.allBits xs.length).map fun a =>
    (xs.zip a).map (fun p => (p.1, !p.2)) ++ [(y, op.eval a)]

/-- The clauses that say `y = p` exactly when every `x` in `xs` is 1 (an AND gate for
`p = true`, a NAND gate for `p = false`): "some `x` is 0, or `y = p`", and for each `x`,
"`y ≠ p`, or `x` is 1". `k + 1` clauses for `k` inputs. -/
def andClauses (xs : List ℕ) (y : ℕ) (p : Bool) : List (List (ℕ × Bool)) :=
  (xs.map (·, false) ++ [(y, p)]) :: xs.map fun x => [(y, !p), (x, true)]

/-- The clauses that say `y = p` exactly when some `x` in `xs` is 1 (an OR gate for
`p = true`, a NOR gate for `p = false`): "`y ≠ p`, or some `x` is 1", and for each `x`,
"`x` is 0, or `y = p`". `k + 1` clauses for `k` inputs. -/
def orClauses (xs : List ℕ) (y : ℕ) (p : Bool) : List (List (ℕ × Bool)) :=
  ((y, !p) :: xs.map (·, true)) :: xs.map fun x => [(x, false), (y, p)]

/-- The clauses that say variable `y` is `op` of the variables `xs`. AND, NAND, OR and NOR
gates take `k + 1` clauses for `k` inputs; the other gates one clause per row of their
table. -/
def gateClauses (op : Op) (xs : List ℕ) (y : ℕ) : List (List (ℕ × Bool)) :=
  match op with
  | .and => andClauses xs y true
  | .nand => andClauses xs y false
  | .or => orClauses xs y true
  | .nor => orClauses xs y false
  | op => tableClauses op xs y

/-- Every list in `allBits k` has `k` bits. -/
theorem length_of_mem_allBits : ∀ {k : ℕ} {a : List Bool}, a ∈ Circuit.allBits k → a.length = k
  | 0, a, h => by simp [Circuit.allBits] at h; simp [h]
  | k + 1, a, h => by
    simp only [Circuit.allBits, List.mem_flatMap, List.mem_map] at h
    obtain ⟨b, -, l, hl, rfl⟩ := h
    simp [length_of_mem_allBits hl]

/-- If the values of `xs` are not `a` (same length), some literal "`x` is not `a`'s bit" is
true. -/
theorem zip_any_of_ne (σ : ℕ → Bool) :
    ∀ (xs : List ℕ) (a : List Bool), xs.length = a.length → xs.map σ ≠ a →
      ((xs.zip a).map (fun p => (p.1, !p.2))).any (fun p => σ p.1 == p.2) = true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, b :: a, hl, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.any_cons, Bool.or_eq_true]
    by_cases hx : σ x = b
    · right
      refine zip_any_of_ne σ xs a (by simpa using hl) fun h' => h ?_
      simp [hx, h']
    · left
      cases b <;> simp_all

/-- Values that obey a gate satisfy the clauses of its table. -/
theorem table_sat (σ : ℕ → Bool) (op : Op) (xs : List ℕ) (y : ℕ)
    (h : σ y = op.eval (xs.map σ)) :
    (tableClauses op xs y).all (fun c => c.any fun p => σ p.1 == p.2) = true := by
  simp only [tableClauses, List.all_map, List.all_eq_true, Function.comp_apply]
  intro a ha
  have hl := length_of_mem_allBits ha
  by_cases he : xs.map σ = a
  · simp [List.any_append, h, he]
  · simp [List.any_append, zip_any_of_ne σ xs a hl.symm he]

/-- Values with `y = p` exactly when all of `xs` are 1 satisfy `andClauses`. -/
theorem and_sat (σ : ℕ → Bool) (xs : List ℕ) (y : ℕ) (p : Bool)
    (h : σ y = (p == (xs.map σ).all id)) :
    (andClauses xs y p).all (fun c => c.any fun q => σ q.1 == q.2) = true := by
  by_cases ha : (xs.map σ).all id = true
  · have hx : ∀ x ∈ xs, σ x = true := by simpa using ha
    simp only [ha] at h
    cases p <;> simp_all [andClauses]
  · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ xs, σ x = false := by simpa using ha
    simp only [Bool.not_eq_true] at ha
    simp only [ha] at h
    cases p <;> simp_all [andClauses]

/-- Values with `y = p` exactly when some of `xs` is 1 satisfy `orClauses`. -/
theorem or_sat (σ : ℕ → Bool) (xs : List ℕ) (y : ℕ) (p : Bool)
    (h : σ y = (p == (xs.map σ).any id)) :
    (orClauses xs y p).all (fun c => c.any fun q => σ q.1 == q.2) = true := by
  by_cases ha : (xs.map σ).any id = true
  · obtain ⟨x, hx, hx1⟩ : ∃ x ∈ xs, σ x = true := by simpa using ha
    simp only [ha] at h
    cases p <;> simp_all [orClauses]
  · have hx : ∀ x ∈ xs, σ x = false := by simpa using ha
    simp only [Bool.not_eq_true] at ha
    simp only [ha] at h
    cases p <;> simp_all [orClauses]

/-- **Values that obey a gate satisfy its clauses.** -/
theorem gate_sat (σ : ℕ → Bool) (op : Op) (xs : List ℕ) (y : ℕ)
    (h : σ y = op.eval (xs.map σ)) :
    (gateClauses op xs y).all (fun c => c.any fun p => σ p.1 == p.2) = true := by
  cases op with
  | and => exact and_sat σ xs y true (by simpa [Op.eval] using h)
  | nand => exact and_sat σ xs y false (by simpa [Op.eval] using h)
  | or => exact or_sat σ xs y true (by simpa [Op.eval] using h)
  | nor => exact or_sat σ xs y false (by simpa [Op.eval] using h)
  | _ => exact table_sat σ _ xs y h

/-! ### The miter -/

variable (L R : Circuit)

/-- The variable of net `i` of `R`: the inputs and the state are shared with `L`; the gates of
`R` come after all the nets of `L`. -/
def rvar (i : ℕ) : ℕ := if i < R.base then i else L.size + (i - R.base)

/-- The pairs of nets to compare: outputs, then flip-flop inputs (the next state). -/
def pairs : List (ℕ × ℕ) := (L.outs ++ L.ffD).zip (R.outs ++ R.ffD)

/-- The first variable after the nets of both netlists: the "differ" variables start here. -/
def top : ℕ := L.size + R.gates.length

/-- The clauses of one netlist's gates, with the variable of each net given by `var`. -/
def netClauses (C : Circuit) (var : ℕ → ℕ) : List (List (ℕ × Bool)) :=
  (List.range C.gates.length).flatMap fun k =>
    gateClauses (C.gates.getD k default).1 ((C.gates.getD k default).2.map var)
      (var (C.base + k))

/-- The miter: both netlists' gates; for each pair `k`, a variable `top + k` that is the XOR of
the two nets; and a clause saying that one of these variables is true (some output differs). -/
def miter : CNF ℕ :=
  toCNF (netClauses L id ++ netClauses R (rvar L R) ++
    ((List.range (pairs L R).length).flatMap fun k =>
      gateClauses .xor [((pairs L R).getD k (0, 0)).1, rvar L R ((pairs L R).getD k (0, 0)).2]
        (top L R + k)) ++
    [(List.range (pairs L R).length).map fun k => (top L R + k, true)])

/-- The check: both netlists are well formed and alike in shape, and `proof` is an LRAT proof
that the miter has no solution. -/
def equivOk (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  L.orderedB && R.orderedB && L.nIn == R.nIn && L.nFF == R.nFF &&
    (L.outs.length == R.outs.length) && Std.Tactic.BVDecide.LRAT.check proof (miter L R)

variable {L R}

/-- Net values of the two netlists as one assignment of the miter's variables. -/
def assign (wL wR : ℕ → Bool) (v : ℕ) : Bool :=
  if v < L.size then wL v
  else if v < top L R then wR (R.base + (v - L.size))
  else
    let p := (pairs L R).getD (v - top L R) (0, 0)
    xor (wL p.1) (wR p.2)

/-- Two lists that agree pair by pair map to the same values. -/
theorem map_eq_of_zip {f g : ℕ → Bool} :
    ∀ (l1 l2 : List ℕ), l1.length = l2.length → (∀ p ∈ l1.zip l2, f p.1 = g p.2) →
      l1.map f = l2.map g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, hp => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hp (a, b) (by simp), map_eq_of_zip l1 l2 (by simpa using h)
      fun p hq => hp p (by simp [hq])⟩

/-- What `orderedB` gives about the shape of a netlist. -/
theorem ordered_facts {C : Circuit} (h : C.orderedB = true) :
    C.ffD.length = C.nFF ∧ (∀ k < C.gates.length, ∀ i ∈ (C.gates.getD k default).2,
      i < C.base + k) ∧ (∀ i ∈ C.ffD, i < C.size) ∧ ∀ i ∈ C.outs, i < C.size := by
  simp only [Circuit.orderedB, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **Two netlists that pass the check do the same**: for every input and state, and any values
on the nets that obey every gate of each netlist, the outputs and the next state agree. -/
theorem equivalent {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : equivOk L R proof = true) {x st wL wR : ℕ → Bool} (hL : L.Consistent x st wL)
    (hR : R.Consistent x st wR) : (L.outs ++ L.ffD).map wL = (R.outs ++ R.ffD).map wR := by
  simp only [equivOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hoL, hoR⟩, hin⟩, hff⟩, hout⟩, hchk⟩ := h
  have hunsat := Std.Tactic.BVDecide.LRAT.check_sound proof (miter L R) hchk
  have fL := ordered_facts hoL
  have fR := ordered_facts hoR
  have hbase : L.base = R.base := by simp [Circuit.base, hin, hff]
  have hlen : (L.outs ++ L.ffD).length = (R.outs ++ R.ffD).length := by
    simp [hout, fL.1, fR.1, hff]
  -- The assignment, on the nets of each netlist.
  set σ := assign (L := L) (R := R) wL wR with hσ
  have hLs : ∀ i < L.size, σ i = wL i := fun i hi => by simp [hσ, assign, hi]
  have hRs : ∀ i < R.size, σ (rvar L R i) = wR i := by
    intro i hi
    unfold rvar
    by_cases hb : i < R.base
    · have hiL : i < L.size := by unfold Circuit.size; omega
      simp only [hb, ↓reduceIte, hLs i hiL]
      by_cases h1 : i < R.nIn
      · rw [hL.1 i (by omega), hR.1 i h1]
      · obtain ⟨j, rfl⟩ : ∃ j, i = R.nIn + j := ⟨i - R.nIn, by omega⟩
        have hj : j < R.nFF := by unfold Circuit.base at hb; omega
        rw [← hin, hL.2.1 j (by omega), hin, hR.2.1 j hj]
    · simp only [hb, ↓reduceIte]
      have h1 : ¬ L.size + (i - R.base) < L.size := by omega
      have h2 : L.size + (i - R.base) < top L R := by
        unfold top; unfold Circuit.size at hi; omega
      simp only [hσ, assign, h1, h2, ↓reduceIte]
      congr 1; omega
  by_contra hne
  -- Some pair differs.
  have hex : ∃ p ∈ pairs L R, wL p.1 ≠ wR p.2 := by
    by_contra hall
    exact hne (map_eq_of_zip _ _ hlen fun p hp => by
      by_contra hd
      exact hall ⟨p, hp, hd⟩)
  obtain ⟨p, hp, hdiff⟩ := hex
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
  have hgk : (pairs L R).getD k (0, 0) = (pairs L R)[k] := by simp [hk]
  -- The assignment satisfies the miter: a contradiction.
  have hsat : (miter L R).eval σ = true := by
    rw [miter, eval_toCNF]
    simp only [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [netClauses, List.all_flatMap, List.all_eq_true, List.mem_range]
      intro j hj
      refine List.all_eq_true.1 (gate_sat σ _ _ _ ?_)
      have hy : L.base + j < L.size := by unfold Circuit.size; omega
      rw [List.map_id_fun, id, hLs _ hy, hL.2.2 j hj]
      congr 1
      refine List.map_congr_left fun i hi => (hLs i ?_).symm
      have := fL.2.1 j hj i hi; unfold Circuit.size; omega
    · simp only [netClauses, List.all_flatMap, List.all_eq_true, List.mem_range]
      intro j hj
      refine List.all_eq_true.1 (gate_sat σ _ _ _ ?_)
      have hy : R.base + j < R.size := by unfold Circuit.size; omega
      rw [hRs _ hy, hR.2.2 j hj, List.map_map]
      congr 1
      refine List.map_congr_left fun i hi => (hRs i ?_).symm
      have := fR.2.1 j hj i hi; unfold Circuit.size; omega
    · simp only [List.all_flatMap, List.all_eq_true, List.mem_range]
      intro j hj
      refine List.all_eq_true.1 (gate_sat σ _ _ _ ?_)
      have hp := List.getElem_mem (l := pairs L R) hj
      have hp' : (pairs L R).getD j (0, 0) = (pairs L R)[j] := by simp [hj]
      rw [hp']
      obtain ⟨ha, hb⟩ := List.of_mem_zip hp
      have haL : (pairs L R)[j].1 < L.size := by
        rcases List.mem_append.1 ha with h | h
        · exact fL.2.2.2 _ h
        · exact fL.2.2.1 _ h
      have hbR : (pairs L R)[j].2 < R.size := by
        rcases List.mem_append.1 hb with h | h
        · exact fR.2.2.2 _ h
        · exact fR.2.2.1 _ h
      have h1 : ¬ top L R + j < L.size := by unfold top; omega
      have h2 : ¬ top L R + j < top L R := by omega
      simp only [List.map_cons, List.map_nil, Op.eval, List.foldl_cons, List.foldl_nil,
        Bool.false_xor, hLs _ haL, hRs _ hbR]
      simp only [hσ, assign, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hp']
    · simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
        beq_iff_eq]
      refine ⟨k, hk, ?_⟩
      have h1 : ¬ top L R + k < L.size := by unfold top; omega
      have h2 : ¬ top L R + k < top L R := by omega
      simp only [hσ, assign, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hgk]
      revert hdiff
      cases wL (pairs L R)[k].1 <;> cases wR (pairs L R)[k].2 <;> simp
  have := hunsat σ
  rw [hsat] at this
  exact absurd this (by decide)

end Netlist

end Englib
