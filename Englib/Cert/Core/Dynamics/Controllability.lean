/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Dynamics.Controllability

/-!
# Controllability certificates (JSON)

A `controllability` certificate gives a discrete-time system `x (k+1) = A x k + B u k`,
`y k = C x k` and asks whether the inputs can steer it and the sensors can see it.

```json
{ "kind": "controllability", "states": ["position", "speed"],
  "A": [[...]], "B": [[...]], "C": [[...]] }
```

`B` (optional) asks for controllability, `C` (optional) for observability; at least one is
needed. `states` (optional) names the states for the messages.

The checker finds the answer itself (exact Gaussian elimination, untrusted) and Lean checks it:
* controllable: the input formula `Σ A^k B K k = I` (`StateSpace.InputFormula`);
* not controllable: a direction `w` with `w A^k B = 0`, refused with the combination of states
  that the inputs can never move (`StateSpace.stuck`);
* observable: the state formula `Σ L k C A^k = I` (`StateSpace.StateFormula`);
* not observable: a direction `v` with `C A^k v = 0`, refused with the two starting states the
  sensors cannot tell apart (`StateSpace.same_outputs`).

## Main definitions

* `Cert.ControllabilityLit`, `Cert.VerifiedControllability`, `Cert.verifyControllabilityJson`.
* `Cert.toM`, `Cert.mulA`: matrices stored as arrays, with `toM_mulA` linking them to Mathlib's.

## Main statements

* `Cert.VerifiedControllability.reach`, `Cert.VerifiedControllability.recover`.

## Tags

certificate, JSON, controllability, observability, state space
-/

@[expose] public section

open Englib.Run Matrix Finset

namespace Englib.Cert

section Generic

variable {α : Type} [CommRing α] [DecidableEq α]

/-- A matrix stored as an array of rows, read as a Mathlib matrix (missing entries are 0). -/
def toM {r c : ℕ} (a : Array (Array α)) : Matrix (Fin r) (Fin c) α :=
  Matrix.of fun i j => (a.getD i.val #[]).getD j.val 0

/-- The product of two stored matrices (`r × k` times `k × c`), computed with plain loops. -/
def mulA (r k c : ℕ) (a b : Array (Array α)) : Array (Array α) :=
  Array.ofFn fun i : Fin r => Array.ofFn fun j : Fin c =>
    ((List.finRange k).map fun l =>
      (toM (r := r) (c := k) a) i l * (toM (r := k) (c := c) b) l j).sum

/-- Reading an array made by `Array.ofFn` gives the function's value. -/
theorem getD_ofFn {β : Type} {r : ℕ} (f : Fin r → β) (i : Fin r) (d : β) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD]

omit [DecidableEq α] in
/-- **The stored product is the matrix product.** -/
theorem toM_mulA (r k c : ℕ) (a b : Array (Array α)) :
    (toM (mulA r k c a b) : Matrix (Fin r) (Fin c) α) =
      toM (r := r) (c := k) a * toM (r := k) (c := c) b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  simp only [toM, mulA, Matrix.of_apply, getD_ofFn]

/-- Two stored matrices agree on the `r × c` block (plain loops). -/
def eqA (r c : ℕ) (a b : Array (Array α)) : Bool :=
  (List.finRange r).all fun i => (List.finRange c).all fun j =>
    decide ((toM (r := r) (c := c) a) i j = (toM (r := r) (c := c) b) i j)

theorem toM_eq_of_eqA {r c : ℕ} {a b : Array (Array α)} (h : eqA r c a b = true) :
    (toM a : Matrix (Fin r) (Fin c) α) = toM b := by
  ext i j
  simp only [eqA, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h i j

/-- `Σ_{k<n} X k Y k` is the `c × c` identity (plain loops; `X k` is `c × s`, `Y k` is
`s × c`). -/
def sumIsId (n c s : ℕ) (X Y : Array (Array (Array α))) : Bool :=
  (List.finRange c).all fun i => (List.finRange c).all fun j =>
    decide (((List.range n).map fun k =>
      ((List.finRange s).map fun l =>
        (toM (r := c) (c := s) (X.getD k #[])) i l *
          (toM (r := s) (c := c) (Y.getD k #[])) l j).sum).sum =
      if i = j then 1 else 0)

/-- **The sum check is the matrix identity.** -/
theorem sum_eq_one_of_sumIsId {n s c : ℕ} {X Y : Array (Array (Array α))}
    (h : sumIsId n c s X Y = true) :
    ∑ k ∈ range n, (toM (X.getD k #[]) : Matrix (Fin c) (Fin s) α) *
      (toM (Y.getD k #[]) : Matrix (Fin s) (Fin c) α) = 1 := by
  ext i j
  simp only [sumIsId, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  rw [Matrix.sum_apply, Matrix.one_apply, ← h i j, Finset.sum_eq_multiset_sum, Finset.range_val,
    Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  congr 1

/-! ### Powers: `A^k B` and `C A^k` -/

/-- `P 0 = B` and `P (k+1) = A P k` for `k + 1 < n` (`P k` is `n × m`). -/
def ctrlChainB (n m : ℕ) (A B : Array (Array α)) (P : Array (Array (Array α))) : Bool :=
  eqA n m (P.getD 0 #[]) B &&
    (List.range n).all fun k => !decide (k + 1 < n) ||
      eqA n m (P.getD (k + 1) #[]) (mulA n n m A (P.getD k #[]))

/-- **The chain gives the powers**: `P k = A^k B` for `k < n`. -/
theorem ctrlChain_pow {n m : ℕ} {A B : Array (Array α)} {P : Array (Array (Array α))}
    (h : ctrlChainB n m A B P = true) :
    ∀ k < n, (toM (P.getD k #[]) : Matrix (Fin n) (Fin m) α) =
      (toM A : Matrix (Fin n) (Fin n) α) ^ k * toM B := by
  simp only [ctrlChainB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h0, hs⟩ := h
  intro k
  induction k with
  | zero => intro _; rw [toM_eq_of_eqA h0, pow_zero, Matrix.one_mul]
  | succ k ih =>
    intro hk
    rcases hs k (by omega) with h1 | h1
    · exact absurd hk h1
    · rw [toM_eq_of_eqA h1, toM_mulA, ih (by omega), pow_succ', Matrix.mul_assoc]

/-- `Q 0 = C` and `Q (k+1) = Q k A` for `k + 1 < n` (`Q k` is `p × n`). -/
def obsChainB (n p : ℕ) (A C : Array (Array α)) (Q : Array (Array (Array α))) : Bool :=
  eqA p n (Q.getD 0 #[]) C &&
    (List.range n).all fun k => !decide (k + 1 < n) ||
      eqA p n (Q.getD (k + 1) #[]) (mulA p n n (Q.getD k #[]) A)

/-- **The chain gives the powers**: `Q k = C A^k` for `k < n`. -/
theorem obsChain_pow {n p : ℕ} {A C : Array (Array α)} {Q : Array (Array (Array α))}
    (h : obsChainB n p A C Q = true) :
    ∀ k < n, (toM (Q.getD k #[]) : Matrix (Fin p) (Fin n) α) =
      toM C * (toM A : Matrix (Fin n) (Fin n) α) ^ k := by
  simp only [obsChainB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h0, hs⟩ := h
  intro k
  induction k with
  | zero => intro _; rw [toM_eq_of_eqA h0, pow_zero, Matrix.mul_one]
  | succ k ih =>
    intro hk
    rcases hs k (by omega) with h1 | h1
    · exact absurd hk h1
    · rw [toM_eq_of_eqA h1, toM_mulA, ih (by omega), pow_succ, Matrix.mul_assoc]

/-! ### The four checks -/

/-- **Controllable**: the chain is right and `Σ_{k<n} A^k B K k = I`. -/
def ctrlB (n m : ℕ) (A B : Array (Array α)) (P Ks : Array (Array (Array α))) : Bool :=
  ctrlChainB n m A B P && sumIsId n n m P Ks

theorem inputFormula_of_ctrlB {n m : ℕ} {A B : Array (Array α)} {P Ks : Array (Array (Array α))}
    (h : ctrlB n m A B P Ks = true) :
    StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) α) (toM B : Matrix (Fin n) (Fin m) α)
      (fun k => toM (Ks.getD k #[])) := by
  simp only [ctrlB, Bool.and_eq_true] at h
  have hp := ctrlChain_pow h.1
  rw [StateSpace.InputFormula, ← sum_eq_one_of_sumIsId h.2]
  exact sum_congr rfl fun k hk => by rw [hp k (mem_range.1 hk)]

end Generic

/-- **Observable**: the chain is right and `Σ_{k<n} L k C A^k = I`. -/
def obsB (n p : ℕ) (A C : Array (Array ℚ)) (Q Ls : Array (Array (Array ℚ))) : Bool :=
  obsChainB n p A C Q && sumIsId n n p Ls Q

theorem stateFormula_of_obsB {n p : ℕ} {A C : Array (Array ℚ)} {Q Ls : Array (Array (Array ℚ))}
    (h : obsB n p A C Q Ls = true) :
    StateSpace.StateFormula (toM A : Matrix (Fin n) (Fin n) ℚ) (toM C : Matrix (Fin p) (Fin n) ℚ)
      (fun k => toM (Ls.getD k #[])) := by
  simp only [obsB, Bool.and_eq_true] at h
  have hq := obsChain_pow h.1
  rw [StateSpace.StateFormula, ← sum_eq_one_of_sumIsId h.2]
  exact sum_congr rfl fun k hk => by rw [hq k (mem_range.1 hk)]

/-- A stored vector, read as a Mathlib vector. -/
def toV {n : ℕ} (w : Array ℚ) : Fin n → ℚ := fun i => w.getD i.val 0

/-- **Not controllable**: `w ≠ 0`, the chain is right, and `w P k = 0` for `k < n`. -/
def stuckB (n m : ℕ) (A B : Array (Array ℚ)) (P : Array (Array (Array ℚ))) (w : Array ℚ) :
    Bool :=
  (List.finRange n).any (fun i => decide (toV (n := n) w i ≠ 0)) && ctrlChainB n m A B P &&
    (List.range n).all fun k => (List.finRange m).all fun l =>
      decide (((List.finRange n).map fun i =>
        toV (n := n) w i * (toM (r := n) (c := m) (P.getD k #[])) i l).sum = 0)

theorem stuck_of_stuckB {n m : ℕ} {A B : Array (Array ℚ)} {P : Array (Array (Array ℚ))}
    {w : Array ℚ} (h : stuckB n m A B P w = true) :
    toV (n := n) w ≠ 0 ∧ ∀ k < n, toV w ᵥ* ((toM A : Matrix (Fin n) (Fin n) ℚ) ^ k *
      (toM B : Matrix (Fin n) (Fin m) ℚ)) = 0 := by
  simp only [stuckB, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨i, hi⟩, hc⟩, hz⟩ := h
  refine ⟨fun h0 => hi (by rw [h0]; rfl), fun k hk => ?_⟩
  rw [← ctrlChain_pow hc k hk]
  funext l
  rw [vecMul, dotProduct, ← List.sum_ofFn, List.ofFn_eq_map]
  exact hz k hk l trivial

/-- **Not observable**: `v ≠ 0`, the chain is right, and `Q k v = 0` for `k < n`. -/
def blindB (n p : ℕ) (A C : Array (Array ℚ)) (Q : Array (Array (Array ℚ))) (v : Array ℚ) :
    Bool :=
  (List.finRange n).any (fun i => decide (toV (n := n) v i ≠ 0)) && obsChainB n p A C Q &&
    (List.range n).all fun k => (List.finRange p).all fun l =>
      decide (((List.finRange n).map fun i =>
        (toM (r := p) (c := n) (Q.getD k #[])) l i * toV (n := n) v i).sum = 0)

theorem blind_of_blindB {n p : ℕ} {A C : Array (Array ℚ)} {Q : Array (Array (Array ℚ))}
    {v : Array ℚ} (h : blindB n p A C Q v = true) :
    toV (n := n) v ≠ 0 ∧ ∀ k < n, ((toM C : Matrix (Fin p) (Fin n) ℚ) *
      (toM A : Matrix (Fin n) (Fin n) ℚ) ^ k) *ᵥ toV v = 0 := by
  simp only [blindB, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨i, hi⟩, hc⟩, hz⟩ := h
  refine ⟨fun h0 => hi (by rw [h0]; rfl), fun k hk => ?_⟩
  rw [← obsChain_pow hc k hk]
  funext l
  rw [mulVec, dotProduct, ← List.sum_ofFn, List.ofFn_eq_map]
  exact hz k hk l trivial

/-! ### Finding the answer (untrusted) -/

/-- Exact Gauss–Jordan elimination on `M` (`rows × cols`). Returns either `X` (`cols × rows`)
with `M X = I`, or a row `w ≠ 0` with `w M = 0`. Untrusted: the checks above verify the result. -/
def rightInvOrKernel {α : Type} [CommRing α] [Inv α] [DecidableEq α] (M : Array (Array α))
    (rows cols : ℕ) : Sum (Array α) (Array (Array α)) := Id.run do
  let mut R := M
  let mut E : Array (Array α) := Array.ofFn fun i : Fin rows =>
    Array.ofFn fun j : Fin rows => if i.val = j.val then 1 else 0
  let mut piv : Array (ℕ × ℕ) := #[]
  for c in [0:cols] do
    let r0 := piv.size
    if r0 = rows then break
    let some r := (List.range' r0 (rows - r0)).find? fun r => (R.getD r #[]).getD c 0 ≠ 0
      | continue
    -- swap rows r and r0
    let Rr := R.getD r #[]
    let Er := E.getD r #[]
    R := (R.set! r (R.getD r0 #[])).set! r0 Rr
    E := (E.set! r (E.getD r0 #[])).set! r0 Er
    -- scale the pivot row
    let pv := (R.getD r0 #[]).getD c 0
    let pi := pv⁻¹
    R := R.set! r0 ((R.getD r0 #[]).map (· * pi))
    E := E.set! r0 ((E.getD r0 #[]).map (· * pi))
    let Rp := R.getD r0 #[]
    let Ep := E.getD r0 #[]
    -- clear the column everywhere else
    for i in [0:rows] do
      if i ≠ r0 then
        let f := (R.getD i #[]).getD c 0
        if f ≠ 0 then
          R := R.set! i ((R.getD i #[]).zipWith (fun a b => a - f * b) Rp)
          E := E.set! i ((E.getD i #[]).zipWith (fun a b => a - f * b) Ep)
    piv := piv.push (r0, c)
  if piv.size < rows then return .inl (E.getD piv.size #[])
  let mut X : Array (Array α) := Array.replicate cols (Array.replicate rows 0)
  for (r, c) in piv do X := X.set! c (E.getD r #[])
  return .inr X

/-- `w` as small whole numbers along the same line, the first one positive (for messages). -/
def wholeNumbers (w : Array ℚ) : Array ℤ :=
  let l := w.foldl (fun a q => Nat.lcm a q.den) 1
  let z := w.map fun q => (q * (l : ℚ)).num
  let g := z.foldl (fun a x => Nat.gcd a x.natAbs) 0
  let z := if g = 0 then z else z.map (· / (g : ℤ))
  match z.find? (· ≠ 0) with
  | some f => if f < 0 then z.map (- ·) else z
  | none => z

/-- A combination of states in words, such as `position − 2 speed`. -/
def comboText (names : Array String) (w : Array ℚ) : String := Id.run do
  let z := wholeNumbers w
  let mut out := ""
  for k in [0:z.size] do
    let c := z.getD k 0
    if c = 0 then continue
    let nm := names.getD k s!"x{k + 1}"
    let mag := if c.natAbs = 1 then nm else s!"{c.natAbs} {nm}"
    out := if out.isEmpty then (if c < 0 then s!"−{mag}" else mag)
      else out ++ (if c < 0 then s!" − {mag}" else s!" + {mag}")
  return out

/-- A change of the states in words, such as `position +1, speed −2`. -/
def changeText (names : Array String) (w : Array ℚ) : String :=
  let z := wholeNumbers w
  ", ".intercalate ((List.range z.size).filter (fun k => z.getD k 0 ≠ 0) |>.map fun k =>
    let c := z.getD k 0
    s!"{names.getD k s!"x{k + 1}"} {if c < 0 then "−" else "+"}{c.natAbs}")

/-- How many states a combination involves. -/
def nonzeros (w : Array ℚ) : ℕ := (w.filter (· ≠ 0)).size

/-- The states a combination involves, for the advice. -/
def comboStates (names : Array String) (w : Array ℚ) : String :=
  ", ".intercalate ((List.range w.size).filter (fun k => w.getD k 0 ≠ 0) |>.map fun k =>
    names.getD k s!"x{k + 1}")

/-! ### Checking modulo a prime (fast) -/

/-- The number the fast check works modulo: `2^31 − 1`, a prime (the Mersenne prime M31).
Soundness needs only `modulus > 1` (`StateSpace.inputFormula_of_mod`). Being prime makes the
search succeed whenever the matrix has full rank modulo it; that fails only by rare bad luck
(about `n` chances in `2^31`), and then the checker falls back to exact fractions. It is below
`2^31` so that `s + a b` (all below it) stays a single machine word. -/
def modulus : ℕ := 2147483647

instance : Fact (1 < modulus) := ⟨by norm_num [modulus]⟩

/-- The least common multiple of the denominators of a stored matrix. -/
def denLcm (a : Array (Array ℚ)) : ℕ :=
  a.foldl (fun l row => row.foldl (fun l x => l.lcm x.den) l) 1

/-- `d a` as whole numbers (exact when `d` is a multiple of every denominator). -/
def scaleInt (d : ℕ) (a : Array (Array ℚ)) : Array (Array ℤ) :=
  a.map (·.map fun x => (x * (d : ℚ)).num)

/-- The whole-number matrix `z` is `d a` (plain loops). -/
def scaledB (r c : ℕ) (d : ℚ) (a : Array (Array ℚ)) (z : Array (Array ℤ)) : Bool :=
  (List.finRange r).all fun i => (List.finRange c).all fun j =>
    decide (((toM (r := r) (c := c) z i j : ℤ) : ℚ) = d * toM (r := r) (c := c) a i j)

theorem map_of_scaledB {r c : ℕ} {d : ℚ} {a : Array (Array ℚ)} {z : Array (Array ℤ)}
    (h : scaledB r c d a z = true) :
    (toM z : Matrix (Fin r) (Fin c) ℤ).map (Int.castRingHom ℚ) = d • (toM a) := by
  ext i j
  simp only [scaledB, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  simpa using h i j

/-! Matrices modulo `q` are stored as whole numbers below `q`; the arithmetic uses only plain
whole-number operations (fast in the interpreter). `castM` reads them in `ZMod q`. -/

/-- A stored matrix of whole numbers, read modulo `q`. -/
def castM (q : ℕ) {r c : ℕ} (a : Array (Array ℕ)) : Matrix (Fin r) (Fin c) (ZMod q) :=
  Matrix.of fun i j => ((a.getD i.val #[]).getD j.val 0 : ZMod q)

/-- `Σ_{l<k} f l g l`, reduced modulo `q` at each step. -/
def dotN (q : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun s l => (s + f l * g l) % q) 0

theorem cast_dotN (q : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    ((dotN q f g k : ℕ) : ZMod q) = ∑ l ∈ range k, (f l : ZMod q) * g l := by
  induction k with
  | zero => simp [dotN]
  | succ k ih =>
    rw [dotN, List.range_succ, List.foldl_append, ← dotN, Finset.sum_range_succ, ← ih]
    simp

/-- The product of two stored matrices modulo `q` (`r × k` times `k × c`). -/
def mulN (q r k c : ℕ) (a b : Array (Array ℕ)) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin r => let ai := a.getD i.val #[]
    Array.ofFn fun j : Fin c => dotN q (fun l => ai.getD l 0) (fun l => (b.getD l #[]).getD j 0) k

theorem castM_mulN (q r k c : ℕ) (a b : Array (Array ℕ)) :
    (castM q (mulN q r k c a b) : Matrix (Fin r) (Fin c) (ZMod q)) =
      castM q (r := r) (c := k) a * castM q (r := k) (c := c) b := by
  ext i j
  simp only [castM, mulN, Matrix.of_apply, getD_ofFn, Matrix.mul_apply, cast_dotN]
  exact (Fin.sum_univ_eq_sum_range (fun l => ((a.getD i.val #[]).getD l 0 : ZMod q) *
    ((b.getD l #[]).getD j.val 0 : ZMod q)) k).symm

/-- The sum of two stored `r × c` matrices modulo `q`. -/
def addN (q r c : ℕ) (a b : Array (Array ℕ)) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin r => let ai := a.getD i.val #[]; let bi := b.getD i.val #[]
    Array.ofFn fun j : Fin c => (ai.getD j 0 + bi.getD j 0) % q

theorem castM_addN (q r c : ℕ) (a b : Array (Array ℕ)) :
    (castM q (addN q r c a b) : Matrix (Fin r) (Fin c) (ZMod q)) = castM q a + castM q b := by
  ext i j
  simp [castM, addN]

/-- The zero `r × c` matrix. -/
def zeroN (r c : ℕ) : Array (Array ℕ) := Array.replicate r (Array.replicate c 0)

theorem castM_zeroN (q r c : ℕ) : (castM q (zeroN r c) : Matrix (Fin r) (Fin c) (ZMod q)) = 0 := by
  ext i j
  simp [castM, zeroN, Array.getD]

/-- In one pass, `(A^k B, Σ_{j<k} A^j B K j)` modulo `q`. -/
def accN (q n m : ℕ) (A B : Array (Array ℕ)) (Ks : Array (Array (Array ℕ))) :
    ℕ → Array (Array ℕ) × Array (Array ℕ)
  | 0 => (B, zeroN n n)
  | k + 1 =>
    let PS := accN q n m A B Ks k
    (mulN q n n m A PS.1, addN q n n PS.2 (mulN q n m n PS.1 (Ks.getD k #[])))

theorem accN_spec (q n m : ℕ) (A B : Array (Array ℕ)) (Ks : Array (Array (Array ℕ))) (k : ℕ) :
    (castM q (accN q n m A B Ks k).1 : Matrix (Fin n) (Fin m) (ZMod q)) =
        (castM q A : Matrix (Fin n) (Fin n) (ZMod q)) ^ k * castM q B ∧
      (castM q (accN q n m A B Ks k).2 : Matrix (Fin n) (Fin n) (ZMod q)) =
        ∑ j ∈ range k, (castM q A : Matrix (Fin n) (Fin n) (ZMod q)) ^ j *
          (castM q B : Matrix (Fin n) (Fin m) (ZMod q)) * castM q (Ks.getD j #[]) := by
  induction k with
  | zero => simp [accN, castM_zeroN]
  | succ k ih =>
    simp only [accN, castM_mulN, castM_addN, ih.1, ih.2, Finset.sum_range_succ, pow_succ',
      Matrix.mul_assoc]
    exact ⟨trivial, trivial⟩

/-- The stored `n × n` matrix is the identity (as whole numbers). -/
def isIdN (n : ℕ) (a : Array (Array ℕ)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (a.getD i.val #[]).getD j.val 0 == if i = j then 1 else 0

theorem castM_eq_one_of_isIdN (q : ℕ) {n : ℕ} {a : Array (Array ℕ)} (h : isIdN n a = true) :
    (castM q a : Matrix (Fin n) (Fin n) (ZMod q)) = 1 := by
  ext i j
  simp only [isIdN, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rw [castM, Matrix.of_apply, h i j, Matrix.one_apply]
  split_ifs <;> simp

/-- **The fast check**: `Σ_{k<n} A^k B K k = I` modulo `q`, computed in one pass. -/
def ctrlModB (q n m : ℕ) (A B : Array (Array ℕ)) (Ks : Array (Array (Array ℕ))) : Bool :=
  isIdN n (accN q n m A B Ks n).2

theorem inputFormula_of_ctrlModB (q : ℕ) {n m : ℕ} {A B : Array (Array ℕ)}
    {Ks : Array (Array (Array ℕ))} (h : ctrlModB q n m A B Ks = true) :
    StateSpace.InputFormula (castM q A : Matrix (Fin n) (Fin n) (ZMod q))
      (castM q B : Matrix (Fin n) (Fin m) (ZMod q)) (fun k => castM q (Ks.getD k #[])) := by
  unfold StateSpace.InputFormula
  rw [← (accN_spec q n m A B Ks n).2]
  exact castM_eq_one_of_isIdN q h

/-- A whole-number matrix as remainders modulo `q` (whole numbers below `q`). -/
def natRep (q : ℕ) (z : Array (Array ℤ)) : Array (Array ℕ) :=
  z.map (·.map fun x => (x % (q : ℤ)).toNat)

theorem castM_natRep (q : ℕ) [NeZero q] {r c : ℕ} (z : Array (Array ℤ)) :
    (castM q (natRep q z) : Matrix (Fin r) (Fin c) (ZMod q)) =
      (toM z : Matrix (Fin r) (Fin c) ℤ).map (Int.castRingHom (ZMod q)) := by
  have key : ∀ x : ℤ, (((x % q).toNat : ℕ) : ZMod q) = (x : ZMod q) := fun x => by
    have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, ZMod.intCast_mod]
  ext i j
  simp only [castM, natRep, toM, Matrix.of_apply, Matrix.map_apply, eq_intCast]
  rcases Nat.lt_or_ge i.val z.size with hi | hi
  · simp only [Array.getD, Array.size_map, hi, dite_true]
    rcases Nat.lt_or_ge j.val z[i.val].size with hj | hj
    · simp [hj, key]
    · simp [Nat.not_lt.2 hj]
  · simp [Array.getD, Nat.not_lt.2 hi]

/-- The transpose of a stored `r × c` matrix. -/
def transA (r c : ℕ) {β : Type} [Zero β] (a : Array (Array β)) : Array (Array β) :=
  Array.ofFn fun j : Fin c => Array.ofFn fun i : Fin r => (a.getD i.val #[]).getD j.val 0

theorem toM_transA {β : Type} [CommRing β] (r c : ℕ) (a : Array (Array β)) :
    (toM (transA r c a) : Matrix (Fin c) (Fin r) β) = (toM a : Matrix (Fin r) (Fin c) β)ᵀ := by
  ext j i
  simp only [toM, transA, Matrix.of_apply, Matrix.transpose_apply, getD_ofFn]

/-- **The fast proof of controllability**: the input formula modulo `modulus`, for `d A` and
`d B` as whole numbers, gives an input formula for `A`, `B` over `ℚ`. -/
theorem ctrl_of_mod {n m : ℕ} {A B : Array (Array ℚ)} {d : ℚ} {Az Bz : Array (Array ℤ)}
    {Ks : Array (Array (Array ℕ))} (hA : scaledB n n d A Az = true)
    (hB : scaledB n m d B Bz = true)
    (h : ctrlModB modulus n m (natRep modulus Az) (natRep modulus Bz) Ks = true) :
    ∃ Kf, StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM B : Matrix (Fin n) (Fin m) ℚ) Kf := by
  have : NeZero modulus := ⟨by norm_num [modulus]⟩
  have h1 := inputFormula_of_ctrlModB modulus h
  rw [castM_natRep, castM_natRep] at h1
  obtain ⟨Kf, hK⟩ := StateSpace.inputFormula_of_mod _ _ h1
  rw [map_of_scaledB hA, map_of_scaledB hB] at hK
  exact ⟨_, StateSpace.inputFormula_of_smul d hK⟩

/-- `a⁻¹` modulo a prime `q` (Fermat: `a^(q−2)`), with plain whole numbers. -/
def invModN (q a : ℕ) : ℕ := Id.run do
  let mut r := 1
  let mut b := a % q
  let mut e := q - 2
  while e > 0 do
    if e % 2 = 1 then r := r * b % q
    b := b * b % q
    e := e / 2
  return r

/-- `rightInvOrKernel` modulo the prime `q`, with plain whole numbers below `q` (fast; untrusted,
like the exact one). -/
def rightInvOrKernelN (q : ℕ) (M : Array (Array ℕ)) (rows cols : ℕ) :
    Sum (Array ℕ) (Array (Array ℕ)) := Id.run do
  let mut R := M
  let mut E : Array (Array ℕ) := Array.ofFn fun i : Fin rows =>
    Array.ofFn fun j : Fin rows => if i.val = j.val then 1 else 0
  let mut piv : Array (ℕ × ℕ) := #[]
  for c in [0:cols] do
    let r0 := piv.size
    if r0 = rows then break
    let some r := (List.range' r0 (rows - r0)).find? fun r => (R.getD r #[]).getD c 0 ≠ 0
      | continue
    let Rr := R.getD r #[]
    let Er := E.getD r #[]
    R := (R.set! r (R.getD r0 #[])).set! r0 Rr
    E := (E.set! r (E.getD r0 #[])).set! r0 Er
    let pi := invModN q ((R.getD r0 #[]).getD c 0)
    R := R.set! r0 ((R.getD r0 #[]).map (· * pi % q))
    E := E.set! r0 ((E.getD r0 #[]).map (· * pi % q))
    let Rp := R.getD r0 #[]
    let Ep := E.getD r0 #[]
    for i in [0:rows] do
      if i ≠ r0 then
        let f := (R.getD i #[]).getD c 0
        if f ≠ 0 then
          let g := q - f
          R := R.set! i ((R.getD i #[]).zipWith (fun a b => (a + g * b) % q) Rp)
          E := E.set! i ((E.getD i #[]).zipWith (fun a b => (a + g * b) % q) Ep)
    piv := piv.push (r0, c)
  if piv.size < rows then return .inl (E.getD piv.size #[])
  let mut X : Array (Array ℕ) := Array.replicate cols (Array.replicate rows 0)
  for (r, c) in piv do X := X.set! c (E.getD r #[])
  return .inr X

/-- **Observability from the transposed system**: an input formula for `(Aᵀ, Cᵀ)` gives a
state formula for `(A, C)`. -/
theorem obs_of_transpose {n p : ℕ} {A C : Array (Array ℚ)}
    (h : ∃ Kf, StateSpace.InputFormula (toM (transA n n A) : Matrix (Fin n) (Fin n) ℚ)
      (toM (transA p n C) : Matrix (Fin n) (Fin p) ℚ) Kf) :
    ∃ L, StateSpace.StateFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM C : Matrix (Fin p) (Fin n) ℚ) L := by
  obtain ⟨Kf, hK⟩ := h
  rw [toM_transA, toM_transA] at hK
  exact ⟨_, StateSpace.stateFormula_of_transpose hK⟩

/-- Try the fast proof of controllability for `(A, B)` (`n × n`, `n × m`). `none` when the
matrix is not of full rank modulo `modulus` (then exact fractions decide). -/
def proveCtrlMod (n m : ℕ) (A B : Array (Array ℚ)) :
    Option (PLift (∃ Kf, StateSpace.InputFormula (toM A : Matrix (Fin n) (Fin n) ℚ)
      (toM B : Matrix (Fin n) (Fin m) ℚ) Kf)) :=
  let d := (denLcm A).lcm (denLcm B)
  let Az := scaleInt d A
  let Bz := scaleInt d B
  let An := natRep modulus Az
  let Bn := natRep modulus Bz
  -- the powers A^k B, then the matrix [B, AB, …] (n × nm), modulo the prime
  let P : Array (Array (Array ℕ)) := Id.run do
    let mut P := #[Bn]
    for _ in [1:n] do P := P.push (mulN modulus n n m An (P.getD (P.size - 1) #[]))
    return P
  let M := Array.ofFn fun i : Fin n => Array.ofFn fun c : Fin (n * m) =>
    ((P.getD (c.val / m) #[]).getD i.val #[]).getD (c.val % m) 0
  match rightInvOrKernelN modulus M n (n * m) with
  | .inl _ => none
  | .inr X =>
    let Ks := Array.ofFn fun k : Fin n => Array.ofFn fun l : Fin m =>
      X.getD (k.val * m + l.val) #[]
    if hA : scaledB n n d A Az = true then
      if hB : scaledB n m d B Bz = true then
        if h : ctrlModB modulus n m An Bn Ks = true then some ⟨ctrl_of_mod hA hB h⟩ else none
      else none
    else none

/-! ### The certificate -/

/-- Raw (untrusted) certificate. -/
structure ControllabilityLit where
  /-- Must be `"controllability"`. -/
  kind : String
  /-- Names of the states (optional). -/
  states : Option (Array String) := none
  /-- `A` (`n × n`). -/
  A : Array (Array RatLit)
  /-- `B` (`n × m`): asks for controllability. -/
  B : Option (Array (Array RatLit)) := none
  /-- `C` (`p × n`): asks for observability. -/
  C : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- The proof that the inputs can steer the system. -/
structure CtrlProof (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) where
  /-- Number of inputs. -/
  m : ℕ
  /-- `B`. -/
  B : Matrix (Fin n) (Fin m) ℚ
  /-- **Proof** that an input formula exists. -/
  ok : ∃ K, StateSpace.InputFormula A B K

/-- The proof that the sensors see the whole state. -/
structure ObsProof (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) where
  /-- Number of outputs. -/
  p : ℕ
  /-- `C`. -/
  C : Matrix (Fin p) (Fin n) ℚ
  /-- **Proof** that a state formula exists. -/
  ok : ∃ L, StateSpace.StateFormula A C L

/-- A verified controllability certificate. -/
structure VerifiedControllability where
  /-- Number of states. -/
  n : ℕ
  /-- `A`. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- Controllability, when `B` was given. -/
  ctrl : Option (CtrlProof n A)
  /-- Observability, when `C` was given. -/
  obs : Option (ObsProof n A)
  /-- The report. -/
  text : String

/-- **The inputs bring the system from rest to any state `x` in `n` steps.** -/
theorem VerifiedControllability.reach (V : VerifiedControllability) {P : CtrlProof V.n V.A}
    (_ : V.ctrl = some P) (x : Fin V.n → ℚ) :
    ∃ u, (⟨V.A, P.B, 0, 0⟩ : DLTI ℚ V.n P.m 0).traj 0 u V.n = x :=
  let ⟨_, hK⟩ := P.ok
  StateSpace.controllable (G := ⟨V.A, P.B, 0, 0⟩) hK x

/-- **The first `n` outputs give the starting state** (no input), by a fixed formula. -/
theorem VerifiedControllability.recover (V : VerifiedControllability) {P : ObsProof V.n V.A}
    (_ : V.obs = some P) : ∃ L : ℕ → Matrix (Fin V.n) (Fin P.p) ℚ, ∀ x₀,
      ∑ k ∈ range V.n, L k *ᵥ (⟨V.A, 0, P.C, 0⟩ : DLTI ℚ V.n 0 P.p).outputs x₀ 0 k = x₀ :=
  let ⟨L, hL⟩ := P.ok
  ⟨L, StateSpace.recover (G := ⟨V.A, 0, P.C, 0⟩) hL⟩

/-- Read a stored matrix of literals. -/
def ratRows (a : Array (Array RatLit)) : Array (Array ℚ) := a.map (·.map (·.toRat))

/-- Validate a raw `controllability` certificate. -/
def verifyControllability (c : ControllabilityLit) : Except String VerifiedControllability := do
  unless c.kind = "controllability" do
    throw s!"kind: expected \"controllability\", got \"{c.kind}\""
  let n := c.A.size
  if n = 0 then throw "A: no states"
  checkMatrix "A" c.A n n
  if c.B.isNone && c.C.isNone then throw "give B (to check controllability) or C (observability)"
  let names := c.states.getD #[]
  if c.states.isSome && names.size ≠ n then
    throw s!"states: {names.size} names for {n} states"
  let A := ratRows c.A
  let mut parts : Array String := #[]
  -- controllability
  let ctrl ← match c.B with
    | none => pure none
    | some Bl => do
      let m := (Bl.getD 0 #[]).size
      if m = 0 then throw "B: no inputs (no columns)"
      checkMatrix "B" Bl n m
      let B := ratRows Bl
      match proveCtrlMod n m A B with
      | some ⟨hK⟩ => pure (some ⟨m, toM B, hK⟩)
      | none => do
        -- exact fractions: P k = A^k B
        let mut P : Array (Array (Array ℚ)) := #[B]
        for _ in [1:n] do P := P.push (mulA n n m A (P.getD (P.size - 1) #[]))
        -- the controllability matrix [B, AB, ...], n × nm
        let M := Array.ofFn fun i : Fin n => Array.ofFn fun c : Fin (n * m) =>
          ((P.getD (c.val / m) #[]).getD i.val #[]).getD (c.val % m) 0
        match rightInvOrKernel M n (n * m) with
        | .inl w =>
          if stuckB n m A B P w then
            throw s!"not controllable: the inputs can never change \
              {if nonzeros w = 1 then "" else "the combination "}{comboText names w}. \
              Starting from rest, it stays at 0 whatever the inputs do. Fix: add an input \
              (a column of B) that changes it"
          else throw "controllability: the check does not close (a problem in the checker: please \
            report)"
        | .inr X =>
          let Ks := Array.ofFn fun k : Fin n => Array.ofFn fun l : Fin m =>
            X.getD (k.val * m + l.val) #[]
          if h : ctrlB n m A B P Ks = true then
            pure (some ⟨m, toM B, ⟨_, inputFormula_of_ctrlB h⟩⟩)
          else throw "controllability: the check does not close (a problem in the checker: please \
            report)"
  if ctrl.isSome then
    parts := parts.push s!"controllable: from rest, the inputs reach any state in {n} steps"
  -- observability
  let obs ← match c.C with
    | none => pure none
    | some Cl => do
      let p := Cl.size
      if p = 0 then throw "C: no outputs (no rows)"
      checkMatrix "C" Cl p n
      let C := ratRows Cl
      -- observability of (A, C) is controllability of (Aᵀ, Cᵀ)
      match proveCtrlMod n p (transA n n A) (transA p n C) with
      | some ⟨hK⟩ => pure (some ⟨p, toM C, obs_of_transpose hK⟩)
      | none => do
        let mut Q : Array (Array (Array ℚ)) := #[C]
        for _ in [1:n] do Q := Q.push (mulA p n n (Q.getD (Q.size - 1) #[]) A)
        -- the transposed observability matrix, n × np
        let M := Array.ofFn fun i : Fin n => Array.ofFn fun c : Fin (n * p) =>
          ((Q.getD (c.val / p) #[]).getD (c.val % p) #[]).getD i.val 0
        match rightInvOrKernel M n (n * p) with
        | .inl v =>
          if blindB n p A C Q v then
            throw s!"not observable: the sensors cannot tell apart two starting states that \
              {if nonzeros v = 1 then s!"differ only in {comboStates names v}"
                else s!"differ by this change: {changeText names v}"}. \
              Both give exactly the same outputs forever, whatever the inputs do. Fix: add a \
              sensor (a row of C) that sees {comboStates names v}"
          else throw "observability: the check does not close (a problem in the checker: please \
            report)"
        | .inr X =>
          let Ls := Array.ofFn fun k : Fin n => Array.ofFn fun i : Fin n =>
            Array.ofFn fun l : Fin p => (X.getD (k.val * p + l.val) #[]).getD i.val 0
          if h : obsB n p A C Q Ls = true then
            pure (some ⟨p, toM C, ⟨_, stateFormula_of_obsB h⟩⟩)
          else throw "observability: the check does not close (a problem in the checker: please \
            report)"
  if obs.isSome then
    parts := parts.push s!"observable: the first {n} outputs give the starting state"
  pure ⟨n, toM A, ctrl, obs, "; ".intercalate parts.toList⟩

/-- Parse a JSON string and `verifyControllability` it. -/
def verifyControllabilityJson (s : String) : Except String VerifiedControllability := do
  let j ← Json.parse s
  let c ← fromJson? (α := ControllabilityLit) j
  verifyControllability c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsControllability

open Englib.Run Englib.Cert

/-- Checks `controllability` certificates. -/
def checkControllability : KindCheck := .simple fun contents => do
  let V ← verifyControllabilityJson contents
  pure ("controllability-ok", s!"  ({V.text}; ",
    ["the model (A, B, C) describes the real system", "time is in whole steps (discrete time)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "controllability", check := checkControllability }]

end Englib.Cert.Kinds.CoreDynamicsControllability
