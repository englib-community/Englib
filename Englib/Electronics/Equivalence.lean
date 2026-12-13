/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Netlist
public import Std.Tactic.BVDecide.LRAT.Checker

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
* `Netlist.encGates`: the same, with wide XOR gates as chains through helper variables.
* `Netlist.miter`: the formula for two netlists.
* `Netlist.equivOk`: the check.

## Main statements

* `Netlist.gate_sat`: values that obey a gate satisfy its clauses.
* `Netlist.equivalent`: **if the check passes, the two netlists give the same outputs and the
  same next state for every input and state**, whatever values the nets take that obey every
  gate.

## Implementation notes

AND, NAND, OR and NOR gates give `k + 1` clauses for `k` inputs. XOR and XNOR gates with three
inputs or more become chains of 2-input XORs through `k - 2` helper variables (about `4 k`
clauses; `encGates_ok` proves helper values can always be found). Every gate's size stays
linear in its number of inputs; a MUX has three inputs.

The two netlists must have the same inputs, the same number of flip-flops and the same number
of outputs. For circuits with flip-flops, this compares what each circuit does in one clock
step, with the flip-flops paired one to one.

## Tags

equivalence checking, miter, SAT, LRAT, netlist, logic

## Summary

- Contents: equivalence of two netlists
- Results: **the same outputs and next state for every input and state**, from a SAT solver's proof
  checked by Lean's verified LRAT checker

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

open Std.Sat

namespace Englib

namespace Netlist

/-- A formula from lists of literals (`(v, true)`: variable `v`; `(v, false)`: its negation). -/
def toCNF (l : List (List (ℕ × Bool))) : CNF ℕ := ⟨(l.map CNF.Clause.ofLiterals).toArray⟩

/-- A clause is true when one of its literals is true. (Lean core hides the body of
`CNF.Clause.eval`; this follows from its lemmas for the empty clause and for adding a literal.) -/
theorem clause_eval_eq (σ : ℕ → Bool) (c : CNF.Clause ℕ) :
    c.eval σ = c.literals.any fun p => σ p.1 == p.2 := by
  induction c using CNF.Clause.inductionOn with
  | empty => simp [CNF.Clause.literals_empty]
  | add c atom pol ih => simp [CNF.Clause.literals_add, ih, Bool.or_comm]

/-- The value of `toCNF l` is that of the list of clauses. -/
theorem eval_toCNF (σ : ℕ → Bool) (l : List (List (ℕ × Bool))) :
    (toCNF l).eval σ = l.all fun c => c.any fun p => σ p.1 == p.2 := by
  simp [toCNF, CNF.eval, clause_eval_eq, Function.comp_def, CNF.Clause.literals_ofLiterals]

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

/-! ### Helper variables: wide XOR gates as chains -/

/-- An assignment satisfies a list of clauses. -/
def satB (σ : ℕ → Bool) (l : List (List (ℕ × Bool))) : Bool :=
  l.all fun c => c.any fun p => σ p.1 == p.2

/-- Every variable of the clauses is below `m`. -/
def Below (m : ℕ) (l : List (List (ℕ × Bool))) : Prop := ∀ c ∈ l, ∀ p ∈ c, p.1 < m

/-- Clauses whose variables are below `m` have the same value under two assignments that agree
below `m`. -/
theorem satB_congr {m : ℕ} {l : List (List (ℕ × Bool))} (hb : Below m l) {σ τ : ℕ → Bool}
    (h : ∀ v < m, σ v = τ v) : satB σ l = satB τ l := by
  unfold satB
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · intro H c hc
    obtain ⟨p, hp, e⟩ := H c hc
    exact ⟨p, hp, by rw [← h _ (hb c hc p hp)]; exact e⟩
  · intro H c hc
    obtain ⟨p, hp, e⟩ := H c hc
    exact ⟨p, hp, by rw [h _ (hb c hc p hp)]; exact e⟩

/-- `satB` of two lists. -/
theorem satB_append (σ : ℕ → Bool) (a b : List (List (ℕ × Bool))) :
    satB σ (a ++ b) = (satB σ a && satB σ b) := by
  simp [satB, List.all_append]

/-- `Below` for two lists. -/
theorem below_append {m : ℕ} {a b : List (List (ℕ × Bool))} (ha : Below m a) (hb : Below m b) :
    Below m (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

/-- `Below` for a larger bound. -/
theorem Below.mono {m m' : ℕ} {l : List (List (ℕ × Bool))} (h : Below m l) (hm : m ≤ m') :
    Below m' l := fun c hc p hp => Nat.lt_of_lt_of_le (h c hc p hp) hm

/-- The variables of a gate's table clauses are its output and its inputs. -/
theorem table_below {m : ℕ} (op : Op) {xs : List ℕ} {y : ℕ} (hxs : ∀ x ∈ xs, x < m)
    (hy : y < m) : Below m (tableClauses op xs y) := by
  intro c hc p hp
  simp only [tableClauses, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with ⟨q, hq, rfl⟩ | rfl
  · exact hxs _ (List.of_mem_zip hq).1
  · exact hy

/-- The variables of a gate's clauses are its output and its inputs. -/
theorem gate_below {m : ℕ} (op : Op) {xs : List ℕ} {y : ℕ} (hxs : ∀ x ∈ xs, x < m)
    (hy : y < m) : Below m (gateClauses op xs y) := by
  intro c hc p hp
  have htab : ∀ op', c ∈ tableClauses op' xs y → p.1 < m :=
    fun op' h => table_below op' hxs hy c h p hp
  have hand : ∀ b, c ∈ andClauses xs y b → p.1 < m := by
    intro b h
    simp only [andClauses, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨x, hx, rfl⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨x, hx, rfl⟩ | rfl
      · exact hxs _ hx
      · exact hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hy
      · exact hxs _ hx
  have hor : ∀ b, c ∈ orClauses xs y b → p.1 < m := by
    intro b h
    simp only [orClauses, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨x, hx, rfl⟩
    · simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨x, hx, rfl⟩
      · exact hy
      · exact hxs _ hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hxs _ hx
      · exact hy
  cases op <;> simp only [gateClauses] at hc
  all_goals first | exact hand _ hc | exact hor _ hc | exact htab _ hc

/-- A chain of 2-input XOR gates that computes `y` as `op` (XOR or XNOR) of `acc` and `rest`:
`f, f + 1, …` hold the XOR of `acc` and the first one, two, … of `rest`; the last step gives
`y`. It uses `rest.length - 1` helper variables, from `f`. -/
def chain (op : Op) (y : ℕ) : ℕ → List ℕ → ℕ → List (List (ℕ × Bool))
  | acc, [], _ => tableClauses op [acc] y
  | acc, [x], _ => tableClauses op [acc, x] y
  | acc, x :: x' :: r, f => tableClauses .xor [acc, x] f ++ chain op y f (x' :: r) (f + 1)

/-- XOR and XNOR of a list: the first two may be replaced by their XOR. -/
theorem eval_xor_step {op : Op} (hop : op = .xor ∨ op = .xnor) (a b : Bool) (r : List Bool) :
    op.eval (a :: b :: r) = op.eval (xor a b :: r) := by
  rcases hop with rfl | rfl <;> simp [Op.eval]

/-- The variables of a chain are below the bound. -/
theorem chain_below {op : Op} {y m : ℕ} :
    ∀ (rest : List ℕ) (acc f : ℕ), acc < f → (∀ x ∈ rest, x < f) → y < f →
      f + (rest.length - 1) ≤ m → Below m (chain op y acc rest f)
  | [], acc, f, ha, _, hy, hm => by
    simp only [List.length_nil, Nat.zero_sub, Nat.add_zero] at hm
    exact table_below op (by simp; omega) (by omega)
  | [x], acc, f, ha, hx, hy, hm => by
    simp only [List.length_singleton, Nat.sub_self, Nat.add_zero] at hm
    have := hx x (by simp)
    exact table_below op (by simp; omega) (by omega)
  | x :: x' :: r, acc, f, ha, hx, hy, hm => by
    simp only [List.length_cons] at hm
    have := hx x (by simp)
    exact below_append (table_below .xor (by simp; omega) (by omega))
      (chain_below (x' :: r) f (f + 1) (by omega)
        (fun z hz => Nat.lt_succ_of_lt (hx z (List.mem_cons_of_mem _ hz))) (by omega)
        (by simp; omega))

/-- **Helper values exist**: if `y` is `op` of `acc` and `rest`, the helper variables of the
chain (from `f` on) can be given values that satisfy it, without changing any variable below
`f`. -/
theorem chain_ok {op : Op} (hop : op = .xor ∨ op = .xnor) {y : ℕ} :
    ∀ (rest : List ℕ) (acc f : ℕ) (σ : ℕ → Bool), acc < f → (∀ x ∈ rest, x < f) → y < f →
      σ y = op.eval ((acc :: rest).map σ) →
      ∃ τ : ℕ → Bool, (∀ v < f, τ v = σ v) ∧ satB τ (chain op y acc rest f) = true
  | [], acc, f, σ, _, _, _, h => ⟨σ, fun _ _ => rfl, by
      simp only [chain]; exact table_sat σ op _ y h⟩
  | [x], acc, f, σ, _, _, _, h => ⟨σ, fun _ _ => rfl, by
      simp only [chain]; exact table_sat σ op _ y h⟩
  | x :: x' :: r, acc, f, σ, ha, hx, hy, h => by
    have hxf := hx x (by simp)
    set σ1 : ℕ → Bool := fun v => if v = f then xor (σ acc) (σ x) else σ v with hσ1
    have h1 : ∀ v < f, σ1 v = σ v := fun v hv => by simp [hσ1, Nat.ne_of_lt hv]
    obtain ⟨τ, hτ, hsat⟩ := chain_ok hop (x' :: r) f (f + 1) σ1 (Nat.lt_succ_self f)
      (fun z hz => Nat.lt_succ_of_lt (hx z (List.mem_cons_of_mem _ hz)))
      (Nat.lt_succ_of_lt hy) (by
        rw [h1 y hy, h, List.map_cons, List.map_cons, eval_xor_step hop, List.map_cons]
        congr 2
        · simp [hσ1]
        · change List.map σ (x' :: r) = List.map σ1 (x' :: r)
          refine List.map_congr_left fun z hz => (h1 z (hx z ?_)).symm
          simp_all)
    refine ⟨τ, fun v hv => by rw [hτ v (by omega), h1 v hv], ?_⟩
    have hb : Below (f + 1) (tableClauses .xor [acc, x] f) :=
      table_below .xor (by simp; omega) (by omega)
    have := satB_congr hb (σ := σ1) (τ := τ) fun v hv => (hτ v hv).symm
    simp only [chain]
    rw [satB_append, hsat, Bool.and_true, ← this]
    refine table_sat σ1 .xor _ f ?_
    simp [hσ1, Nat.ne_of_lt ha, Nat.ne_of_lt hxf, Op.eval]

/-- The number of helper variables a gate takes: `k - 2` for an XOR or XNOR gate with `k`
inputs, none for the others. -/
def auxN : Op → List ℕ → ℕ
  | .xor, xs => xs.length - 2
  | .xnor, xs => xs.length - 2
  | _, _ => 0

/-- The clauses of a gate, with helper variables from `f`: XOR and XNOR gates with three
inputs or more become chains (about `4 k` clauses instead of `2^k`); the others as in
`gateClauses`. -/
def gateEnc (op : Op) (xs : List ℕ) (y f : ℕ) : List (List (ℕ × Bool)) :=
  match op, xs with
  | .xor, x :: x' :: x'' :: r => chain .xor y x (x' :: x'' :: r) f
  | .xnor, x :: x' :: x'' :: r => chain .xnor y x (x' :: x'' :: r) f
  | op, xs => gateClauses op xs y

/-- A gate's clauses with helper variables: they can be satisfied without changing anything
below `f`, and use no variable from `f + auxN` on. -/
theorem gateEnc_ok {op : Op} {xs : List ℕ} {y f : ℕ} {σ : ℕ → Bool} (hxs : ∀ x ∈ xs, x < f)
    (hy : y < f) (h : σ y = op.eval (xs.map σ)) :
    (∃ τ : ℕ → Bool, (∀ v < f, τ v = σ v) ∧ satB τ (gateEnc op xs y f) = true) ∧
      Below (f + auxN op xs) (gateEnc op xs y f) := by
  unfold gateEnc
  split
  · rename_i x x' x'' r
    refine ⟨chain_ok (Or.inl rfl) _ x f σ (hxs x (by simp)) (fun z hz => hxs z (by simp_all))
      hy h, chain_below _ x f (hxs x (by simp)) (fun z hz => hxs z (by simp_all)) hy ?_⟩
    simp [auxN]
  · rename_i x x' x'' r
    refine ⟨chain_ok (Or.inr rfl) _ x f σ (hxs x (by simp)) (fun z hz => hxs z (by simp_all))
      hy h, chain_below _ x f (hxs x (by simp)) (fun z hz => hxs z (by simp_all)) hy ?_⟩
    simp [auxN]
  · exact ⟨⟨σ, fun _ _ => rfl, gate_sat σ op xs y h⟩,
      (gate_below op hxs hy).mono (Nat.le_add_right _ _)⟩

/-- The clauses of a list of gates `(op, inputs, output)`, with helper variables from `f` on,
each gate after the previous one's. -/
def encGates : List (Op × List ℕ × ℕ) → ℕ → List (List (ℕ × Bool))
  | [], _ => []
  | (op, xs, y) :: r, f => gateEnc op xs y f ++ encGates r (f + auxN op xs)

/-- **Values that obey the gates satisfy their clauses**, once the helper variables (from `f`
on) are given suitable values; nothing below `f` changes. -/
theorem encGates_ok : ∀ (G : List (Op × List ℕ × ℕ)) (f : ℕ) (σ : ℕ → Bool),
    (∀ e ∈ G, (∀ x ∈ e.2.1, x < f) ∧ e.2.2 < f ∧ σ e.2.2 = e.1.eval (e.2.1.map σ)) →
      ∃ τ : ℕ → Bool, (∀ v < f, τ v = σ v) ∧ satB τ (encGates G f) = true
  | [], f, σ, _ => ⟨σ, fun _ _ => rfl, rfl⟩
  | (op, xs, y) :: r, f, σ, h => by
    obtain ⟨hxs, hy, hv⟩ := h _ List.mem_cons_self
    obtain ⟨⟨τ1, hτ1, hs1⟩, hb⟩ := gateEnc_ok hxs hy hv
    obtain ⟨τ2, hτ2, hs2⟩ := encGates_ok r (f + auxN op xs) τ1 fun e he => by
      obtain ⟨a, b, c⟩ := h e (List.mem_cons_of_mem _ he)
      refine ⟨fun x hx => by have := a x hx; omega, by omega, ?_⟩
      rw [hτ1 _ b, c]
      congr 1
      exact List.map_congr_left fun x hx => (hτ1 x (a x hx)).symm
    refine ⟨τ2, fun v hv => by rw [hτ2 v (by omega), hτ1 v hv], ?_⟩
    have := satB_congr hb (σ := τ1) (τ := τ2) fun v hv => (hτ2 v hv).symm
    simp only [encGates]
    rw [satB_append, hs2, Bool.and_true, ← this]
    exact hs1

/-! ### The miter -/

variable (L R : Circuit)

/-- The variable of net `i` of `R`: the inputs and the state are shared with `L`; the gates of
`R` come after all the nets of `L`. -/
def rvar (i : ℕ) : ℕ := if i < R.base then i else L.size + (i - R.base)

/-- The pairs of nets to compare: outputs, then flip-flop inputs (the next state). -/
def pairs : List (ℕ × ℕ) := (L.outs ++ L.ffD).zip (R.outs ++ R.ffD)

/-- The first variable after the nets of both netlists: the "differ" variables start here. -/
def top : ℕ := L.size + R.gates.length

/-- The first helper variable (for wide XOR gates): after the "differ" variables. -/
def auxBase : ℕ := top L R + (pairs L R).length

/-- The gates of a netlist as `(op, input variables, output variable)`, with the variable of
each net given by `var`. -/
def trips (C : Circuit) (var : ℕ → ℕ) : List (Op × List ℕ × ℕ) :=
  C.gates.zipIdx.map fun e => (e.1.1, e.1.2.map var, var (C.base + e.2))

/-- The miter: both netlists' gates (helper variables from `auxBase`); for each pair `k`, a
variable `top + k` that is the XOR of the two nets; and a clause saying that one of these
variables is true (some output differs). -/
def miter : CNF ℕ :=
  toCNF (encGates (trips L id ++ trips R (rvar L R)) (auxBase L R) ++
    ((pairs L R).zipIdx.flatMap fun e =>
      tableClauses .xor [e.1.1, rvar L R e.1.2] (top L R + e.2)) ++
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
  -- The gates of both netlists obey their gates under σ.
  have hgates : ∀ e ∈ trips L id ++ trips R (rvar L R),
      (∀ x ∈ e.2.1, x < auxBase L R) ∧ e.2.2 < auxBase L R ∧
        σ e.2.2 = e.1.eval (e.2.1.map σ) := by
    intro e he
    have htop : top L R ≤ auxBase L R := Nat.le_add_right _ _
    rcases List.mem_append.1 he with he | he
    · simp only [trips, List.mem_map] at he
      obtain ⟨⟨g, k⟩, hm, rfl⟩ := he
      obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
      have hg : L.gates.getD k default = g := by simp only at hgk; rw [← hgk]; simp [hk]
      have hy : L.base + k < L.size := by unfold Circuit.size; omega
      have hLt : L.size ≤ top L R := Nat.le_add_right _ _
      refine ⟨fun x hx => ?_, by simp; omega, ?_⟩
      · simp only [List.map_id_fun, id] at hx
        have := fL.2.1 k hk x (by rw [hg]; exact hx); unfold Circuit.size at hLt; omega
      · simp only [id, List.map_id_fun]
        rw [hLs _ hy, hL.2.2 k hk, hg]
        congr 1
        refine List.map_congr_left fun i hi => (hLs i ?_).symm
        have := fL.2.1 k hk i (by rw [hg]; exact hi); unfold Circuit.size; omega
    · simp only [trips, List.mem_map] at he
      obtain ⟨⟨g, k⟩, hm, rfl⟩ := he
      obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
      have hg : R.gates.getD k default = g := by simp only at hgk; rw [← hgk]; simp [hk]
      have hy : R.base + k < R.size := by unfold Circuit.size; omega
      have hrv : ∀ i < R.size, rvar L R i < top L R := by
        intro i hi
        unfold rvar top
        split
        · unfold Circuit.size; omega
        · unfold Circuit.size at hi; omega
      refine ⟨fun x hx => ?_, Nat.lt_of_lt_of_le (hrv _ hy) htop, ?_⟩
      · simp only [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have := fR.2.1 k hk i (by rw [hg]; exact hi)
        exact Nat.lt_of_lt_of_le (hrv i (by unfold Circuit.size; omega)) htop
      · rw [hRs _ hy, hR.2.2 k hk, hg, List.map_map]
        congr 1
        refine List.map_congr_left fun i hi => (hRs i ?_).symm
        have := fR.2.1 k hk i (by rw [hg]; exact hi); unfold Circuit.size; omega
  obtain ⟨τ, hτ, hsatG⟩ := encGates_ok _ (auxBase L R) σ hgates
  -- The rest of the miter: the "differ" variables and the last clause, under σ, so under τ.
  have hrest : satB σ (((pairs L R).zipIdx.flatMap fun e =>
      tableClauses .xor [e.1.1, rvar L R e.1.2] (top L R + e.2)) ++
      [(List.range (pairs L R).length).map fun k => (top L R + k, true)]) = true := by
    simp only [satB, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true]
    refine ⟨?_, ?_⟩
    · simp only [List.all_flatMap, List.all_eq_true]
      intro e he
      obtain ⟨-, hj, he1⟩ := List.mem_zipIdx he
      simp only [Nat.sub_zero, Nat.zero_add] at hj he1
      obtain ⟨⟨a, b⟩, j⟩ := e
      simp only at hj he1 ⊢
      refine List.all_eq_true.1 (table_sat σ _ _ _ ?_)
      have hp := List.getElem_mem (l := pairs L R) hj
      rw [← he1] at hp
      obtain ⟨ha, hb⟩ := List.of_mem_zip hp
      have haL : a < L.size := by
        rcases List.mem_append.1 ha with h | h
        · exact fL.2.2.2 _ h
        · exact fL.2.2.1 _ h
      have hbR : b < R.size := by
        rcases List.mem_append.1 hb with h | h
        · exact fR.2.2.2 _ h
        · exact fR.2.2.1 _ h
      have h1 : ¬ top L R + j < L.size := by unfold top; omega
      have h2 : ¬ top L R + j < top L R := by omega
      have hgj : (pairs L R).getD j (0, 0) = (a, b) := by simp [hj, ← he1]
      simp only [List.map_cons, List.map_nil, Op.eval, List.foldl_cons, List.foldl_nil,
        Bool.false_xor, hLs _ haL, hRs _ hbR]
      simp only [hσ, assign, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hgj]
    · simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
        beq_iff_eq]
      refine ⟨k, hk, ?_⟩
      have h1 : ¬ top L R + k < L.size := by unfold top; omega
      have h2 : ¬ top L R + k < top L R := by omega
      simp only [hσ, assign, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, hgk]
      revert hdiff
      cases wL (pairs L R)[k].1 <;> cases wR (pairs L R)[k].2 <;> simp
  have hbelow : Below (auxBase L R) (((pairs L R).zipIdx.flatMap fun e =>
      tableClauses .xor [e.1.1, rvar L R e.1.2] (top L R + e.2)) ++
      [(List.range (pairs L R).length).map fun k => (top L R + k, true)]) := by
    refine below_append (fun c hc => ?_) (fun c hc p hp => ?_)
    · simp only [List.mem_flatMap] at hc
      obtain ⟨e, he, hc⟩ := hc
      obtain ⟨-, hj, he1⟩ := List.mem_zipIdx he
      simp only [Nat.sub_zero, Nat.zero_add] at hj he1
      have hp := List.getElem_mem (l := pairs L R) hj
      rw [← he1] at hp
      obtain ⟨ha, hb⟩ := List.of_mem_zip hp
      have haL : e.1.1 < L.size := by
        rcases List.mem_append.1 ha with h | h
        · exact fL.2.2.2 _ h
        · exact fL.2.2.1 _ h
      have hbR : rvar L R e.1.2 < top L R := by
        have : e.1.2 < R.size := by
          rcases List.mem_append.1 hb with h | h
          · exact fR.2.2.2 _ h
          · exact fR.2.2.1 _ h
        unfold rvar top
        split
        · unfold Circuit.size; omega
        · unfold Circuit.size at this; omega
      refine gate_below .xor (fun x hx => ?_) (by unfold auxBase; omega) c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold auxBase top at *
      rcases hx with rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      unfold auxBase; simp; omega
  have hsat : (miter L R).eval τ = true := by
    rw [miter, eval_toCNF]
    have h2 := satB_congr hbelow (σ := σ) (τ := τ) fun v hv => (hτ v hv).symm
    rw [hrest] at h2
    simp only [satB] at hsatG h2
    simp only [List.append_assoc, List.all_append, hsatG, Bool.true_and]
    simpa [List.all_append] using h2.symm
  have := hunsat τ
  rw [hsat] at this
  exact absurd this (by decide)

end Netlist

end Englib
