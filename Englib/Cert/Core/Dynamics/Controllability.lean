/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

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
* `Cert.getE`, `Cert.mulA`: matrices stored as arrays (`Meaning` reads them as Mathlib's).
* `Cert.CtrlOk`, `Cert.ObsOk`: the checks that passed, fast (modulo a prime) or exact.

## Main statements

In `Meaning`: `Cert.VerifiedControllability.reach`, `Cert.VerifiedControllability.recover`.

## Tags

certificate, JSON, controllability, observability, state space
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Entry `(i, j)` of a matrix stored as an array of rows (missing entries are 0). -/
def getE {β : Type} [Zero β] (a : Array (Array β)) (i j : Nat) : β := (a.getD i #[]).getD j 0

/-- The product of two stored matrices (`r × k` times `k × c`), computed with plain loops. -/
def mulA (r k c : Nat) (a b : Array (Array Rat)) : Array (Array Rat) :=
  Array.ofFn fun i : Fin r => Array.ofFn fun j : Fin c =>
    ((List.finRange k).map fun l =>
      getE a i.val l.val * getE b l.val j.val).sum

/-- Two stored matrices agree on the `r × c` block (plain loops). -/
def eqA (r c : Nat) (a b : Array (Array Rat)) : Bool :=
  (List.finRange r).all fun i => (List.finRange c).all fun j =>
    decide (getE a i.val j.val = getE b i.val j.val)

/-- `Σ_{k<n} X k Y k` is the `c × c` identity (plain loops; `X k` is `c × s`, `Y k` is
`s × c`). -/
def sumIsId (n c s : Nat) (X Y : Array (Array (Array Rat))) : Bool :=
  (List.finRange c).all fun i => (List.finRange c).all fun j =>
    decide (((List.range n).map fun k =>
      ((List.finRange s).map fun l =>
        getE (X.getD k #[]) i.val l.val *
          getE (Y.getD k #[]) l.val j.val).sum).sum =
      if i = j then 1 else 0)

/-! ### Powers: `A^k B` and `C A^k` -/

/-- `P 0 = B` and `P (k+1) = A P k` for `k + 1 < n` (`P k` is `n × m`). -/
def ctrlChainB (n m : Nat) (A B : Array (Array Rat)) (P : Array (Array (Array Rat))) : Bool :=
  eqA n m (P.getD 0 #[]) B &&
    (List.range n).all fun k => !decide (k + 1 < n) ||
      eqA n m (P.getD (k + 1) #[]) (mulA n n m A (P.getD k #[]))

/-- `Q 0 = C` and `Q (k+1) = Q k A` for `k + 1 < n` (`Q k` is `p × n`). -/
def obsChainB (n p : Nat) (A C : Array (Array Rat)) (Q : Array (Array (Array Rat))) : Bool :=
  eqA p n (Q.getD 0 #[]) C &&
    (List.range n).all fun k => !decide (k + 1 < n) ||
      eqA p n (Q.getD (k + 1) #[]) (mulA p n n (Q.getD k #[]) A)

/-! ### The four checks -/

/-- **Controllable**: the chain is right and `Σ_{k<n} A^k B K k = I`. -/
def ctrlB (n m : Nat) (A B : Array (Array Rat)) (P Ks : Array (Array (Array Rat))) : Bool :=
  ctrlChainB n m A B P && sumIsId n n m P Ks

/-- **Observable**: the chain is right and `Σ_{k<n} L k C A^k = I`. -/
def obsB (n p : Nat) (A C : Array (Array Rat)) (Q Ls : Array (Array (Array Rat))) : Bool :=
  obsChainB n p A C Q && sumIsId n n p Ls Q

/-- A stored vector, read as a Mathlib vector. -/
def toV {n : Nat} (w : Array Rat) : Fin n → Rat := fun i => w.getD i.val 0

/-- **Not controllable**: `w ≠ 0`, the chain is right, and `w P k = 0` for `k < n`. -/
def stuckB (n m : Nat) (A B : Array (Array Rat)) (P : Array (Array (Array Rat))) (w : Array Rat) :
    Bool :=
  (List.finRange n).any (fun i => decide (toV (n := n) w i ≠ 0)) && ctrlChainB n m A B P &&
    (List.range n).all fun k => (List.finRange m).all fun l =>
      decide (((List.finRange n).map fun i =>
        toV (n := n) w i * getE (P.getD k #[]) i.val l.val).sum = 0)

/-- **Not observable**: `v ≠ 0`, the chain is right, and `Q k v = 0` for `k < n`. -/
def blindB (n p : Nat) (A C : Array (Array Rat)) (Q : Array (Array (Array Rat))) (v : Array Rat) :
    Bool :=
  (List.finRange n).any (fun i => decide (toV (n := n) v i ≠ 0)) && obsChainB n p A C Q &&
    (List.range n).all fun k => (List.finRange p).all fun l =>
      decide (((List.finRange n).map fun i =>
        getE (Q.getD k #[]) l.val i.val * toV (n := n) v i).sum = 0)

/-! ### Finding the answer (untrusted) -/

/-- Exact Gauss–Jordan elimination on `M` (`rows × cols`). Returns either `X` (`cols × rows`)
with `M X = I`, or a row `w ≠ 0` with `w M = 0`. Untrusted: the checks above verify the result. -/
def rightInvOrKernel (M : Array (Array Rat))
    (rows cols : Nat) : Sum (Array Rat) (Array (Array Rat)) := Id.run do
  let mut R := M
  let mut E : Array (Array Rat) := Array.ofFn fun i : Fin rows =>
    Array.ofFn fun j : Fin rows => if i.val = j.val then 1 else 0
  let mut piv : Array (Nat × Nat) := #[]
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
  let mut X : Array (Array Rat) := Array.replicate cols (Array.replicate rows 0)
  for (r, c) in piv do X := X.set! c (E.getD r #[])
  return .inr X

/-- `w` as small whole numbers along the same line, the first one positive (for messages). -/
def wholeNumbers (w : Array Rat) : Array Int :=
  let l := w.foldl (fun a q => Nat.lcm a q.den) 1
  let z := w.map fun q => (q * (l : Rat)).num
  let g := z.foldl (fun a x => Nat.gcd a x.natAbs) 0
  let z := if g = 0 then z else z.map (· / (g : Int))
  match z.find? (· ≠ 0) with
  | some f => if f < 0 then z.map (- ·) else z
  | none => z

/-- A combination of states in words, such as `position − 2 speed`. -/
def comboText (names : Array String) (w : Array Rat) : String := Id.run do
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
def changeText (names : Array String) (w : Array Rat) : String :=
  let z := wholeNumbers w
  ", ".intercalate ((List.range z.size).filter (fun k => z.getD k 0 ≠ 0) |>.map fun k =>
    let c := z.getD k 0
    s!"{names.getD k s!"x{k + 1}"} {if c < 0 then "−" else "+"}{c.natAbs}")

/-- How many states a combination involves. -/
def nonzeros (w : Array Rat) : Nat := (w.filter (· ≠ 0)).size

/-- The states a combination involves, for the advice. -/
def comboStates (names : Array String) (w : Array Rat) : String :=
  ", ".intercalate ((List.range w.size).filter (fun k => w.getD k 0 ≠ 0) |>.map fun k =>
    names.getD k s!"x{k + 1}")

/-! ### Checking modulo a prime (fast) -/

/-- The number the fast check works modulo: `2^31 − 1`, a prime (the Mersenne prime M31).
Soundness needs only `modulus > 1` (`StateSpace.inputFormula_of_mod`). Being prime makes the
search succeed whenever the matrix has full rank modulo it; that fails only by rare bad luck
(about `n` chances in `2^31`), and then the checker falls back to exact fractions. It is below
`2^31` so that `s + a b` (all below it) stays a single machine word. -/
def modulus : Nat := 2147483647

/-- The least common multiple of the denominators of a stored matrix. -/
def denLcm (a : Array (Array Rat)) : Nat :=
  a.foldl (fun l row => row.foldl (fun l x => l.lcm x.den) l) 1

/-- `d a` as whole numbers (exact when `d` is a multiple of every denominator). -/
def scaleInt (d : Nat) (a : Array (Array Rat)) : Array (Array Int) :=
  a.map (·.map fun x => (x * (d : Rat)).num)

/-- The whole-number matrix `z` is `d a` (plain loops). -/
def scaledB (r c : Nat) (d : Rat) (a : Array (Array Rat)) (z : Array (Array Int)) : Bool :=
  (List.finRange r).all fun i => (List.finRange c).all fun j =>
    decide (((getE z i.val j.val : Int) : Rat) = d * getE a i.val j.val)

/-! Matrices modulo `q` are stored as whole numbers below `q`; the arithmetic uses only plain
whole-number operations (fast in the interpreter). `castM` reads them in `ZMod q`. -/

/-- `Σ_{l<k} f l g l`, reduced modulo `q` at each step. -/
def dotN (q : Nat) (f g : Nat → Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun s l => (s + f l * g l) % q) 0

/-- The product of two stored matrices modulo `q` (`r × k` times `k × c`). -/
def mulN (q r k c : Nat) (a b : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn fun i : Fin r => let ai := a.getD i.val #[]
    Array.ofFn fun j : Fin c => dotN q (fun l => ai.getD l 0) (fun l => (b.getD l #[]).getD j 0) k

/-- The sum of two stored `r × c` matrices modulo `q`. -/
def addN (q r c : Nat) (a b : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn fun i : Fin r => let ai := a.getD i.val #[]; let bi := b.getD i.val #[]
    Array.ofFn fun j : Fin c => (ai.getD j 0 + bi.getD j 0) % q

/-- The zero `r × c` matrix. -/
def zeroN (r c : Nat) : Array (Array Nat) := Array.replicate r (Array.replicate c 0)

/-- In one pass, `(A^k B, Σ_{j<k} A^j B K j)` modulo `q`. -/
def accN (q n m : Nat) (A B : Array (Array Nat)) (Ks : Array (Array (Array Nat))) :
    Nat → Array (Array Nat) × Array (Array Nat)
  | 0 => (B, zeroN n n)
  | k + 1 =>
    let PS := accN q n m A B Ks k
    (mulN q n n m A PS.1, addN q n n PS.2 (mulN q n m n PS.1 (Ks.getD k #[])))

/-- The stored `n × n` matrix is the identity (as whole numbers). -/
def isIdN (n : Nat) (a : Array (Array Nat)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (a.getD i.val #[]).getD j.val 0 == if i = j then 1 else 0

/-- **The fast check**: `Σ_{k<n} A^k B K k = I` modulo `q`, computed in one pass. -/
def ctrlModB (q n m : Nat) (A B : Array (Array Nat)) (Ks : Array (Array (Array Nat))) : Bool :=
  isIdN n (accN q n m A B Ks n).2

/-- A whole-number matrix as remainders modulo `q` (whole numbers below `q`). -/
def natRep (q : Nat) (z : Array (Array Int)) : Array (Array Nat) :=
  z.map (·.map fun x => (x % (q : Int)).toNat)

/-- The transpose of a stored `r × c` matrix. -/
def transA (r c : Nat) {β : Type} [Zero β] (a : Array (Array β)) : Array (Array β) :=
  Array.ofFn fun j : Fin c => Array.ofFn fun i : Fin r => (a.getD i.val #[]).getD j.val 0

/-- `a⁻¹` modulo a prime `q` (Fermat: `a^(q−2)`), with plain whole numbers. -/
def invModN (q a : Nat) : Nat := Id.run do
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
def rightInvOrKernelN (q : Nat) (M : Array (Array Nat)) (rows cols : Nat) :
    Sum (Array Nat) (Array (Array Nat)) := Id.run do
  let mut R := M
  let mut E : Array (Array Nat) := Array.ofFn fun i : Fin rows =>
    Array.ofFn fun j : Fin rows => if i.val = j.val then 1 else 0
  let mut piv : Array (Nat × Nat) := #[]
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
  let mut X : Array (Array Nat) := Array.replicate cols (Array.replicate rows 0)
  for (r, c) in piv do X := X.set! c (E.getD r #[])
  return .inr X

/-- The fast proof of controllability: `d A` and `d B` as whole numbers pass the input formula
modulo `modulus` (`CtrlModOk.inputFormula`: then `A`, `B` have an input formula over `Rat`). -/
def CtrlModOk (n m : Nat) (A B : Array (Array Rat)) : Prop :=
  ∃ (d : Rat) (Az Bz : Array (Array Int)) (Ks : Array (Array (Array Nat))),
    scaledB n n d A Az = true ∧ scaledB n m d B Bz = true ∧
      ctrlModB modulus n m (natRep modulus Az) (natRep modulus Bz) Ks = true

/-- The inputs can steer `(A, B)`: the fast proof, or the exact one (`P k = A^k B` and
`Σ_{k<n} A^k B K k = I`). `CtrlOk.inputFormula` turns it into an input formula. -/
def CtrlOk (n m : Nat) (A B : Array (Array Rat)) : Prop :=
  CtrlModOk n m A B ∨ ∃ P Ks, ctrlB n m A B P Ks = true

/-- The sensors see the whole state of `(A, C)`: the fast proof for `(Aᵀ, Cᵀ)`, or the exact
one (`Q k = C A^k` and `Σ_{k<n} L k C A^k = I`). `ObsOk.stateFormula` turns it into a state
formula. -/
def ObsOk (n p : Nat) (A C : Array (Array Rat)) : Prop :=
  CtrlModOk n p (transA n n A) (transA p n C) ∨ ∃ Q Ls, obsB n p A C Q Ls = true

/-- Try the fast proof of controllability for `(A, B)` (`n × n`, `n × m`). `none` when the
matrix is not of full rank modulo `modulus` (then exact fractions decide). -/
def proveCtrlMod (n m : Nat) (A B : Array (Array Rat)) :
    Option (PLift (CtrlModOk n m A B)) :=
  let d := (denLcm A).lcm (denLcm B)
  let Az := scaleInt d A
  let Bz := scaleInt d B
  let An := natRep modulus Az
  let Bn := natRep modulus Bz
  -- the powers A^k B, then the matrix [B, AB, …] (n × nm), modulo the prime
  let P : Array (Array (Array Nat)) := Id.run do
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
        if h : ctrlModB modulus n m An Bn Ks = true then some ⟨⟨d, Az, Bz, Ks, hA, hB, h⟩⟩
        else none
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
structure CtrlProof (n : Nat) (A : Array (Array Rat)) where
  /-- Number of inputs. -/
  m : Nat
  /-- `B`, as rows. -/
  B : Array (Array Rat)
  /-- **Proof** that the inputs can steer the system (`CtrlOk.inputFormula`). -/
  ok : CtrlOk n m A B

/-- The proof that the sensors see the whole state. -/
structure ObsProof (n : Nat) (A : Array (Array Rat)) where
  /-- Number of outputs. -/
  p : Nat
  /-- `C`, as rows. -/
  C : Array (Array Rat)
  /-- **Proof** that the sensors see the whole state (`ObsOk.stateFormula`). -/
  ok : ObsOk n p A C

/-- A verified controllability certificate. -/
structure VerifiedControllability where
  /-- Number of states. -/
  n : Nat
  /-- `A`, as rows. -/
  A : Array (Array Rat)
  /-- Controllability, when `B` was given. -/
  ctrl : Option (CtrlProof n A)
  /-- Observability, when `C` was given. -/
  obs : Option (ObsProof n A)
  /-- The report. -/
  text : String

/-- Read a stored matrix of literals. -/
def ratRows (a : Array (Array RatLit)) : Array (Array Rat) := a.map (·.map (·.toRat))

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
      | some ⟨hK⟩ => pure (some ⟨m, B, .inl hK⟩)
      | none => do
        -- exact fractions: P k = A^k B
        let mut P : Array (Array (Array Rat)) := #[B]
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
            pure (some ⟨m, B, .inr ⟨P, Ks, h⟩⟩)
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
      | some ⟨hK⟩ => pure (some ⟨p, C, .inl hK⟩)
      | none => do
        let mut Q : Array (Array (Array Rat)) := #[C]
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
            pure (some ⟨p, C, .inr ⟨Q, Ls, h⟩⟩)
          else throw "observability: the check does not close (a problem in the checker: please \
            report)"
  if obs.isSome then
    parts := parts.push s!"observable: the first {n} outputs give the starting state"
  pure ⟨n, A, ctrl, obs, "; ".intercalate parts.toList⟩

/-- `verifyControllability` of a certificate's JSON value. -/
def verifyControllabilityOfJson (j : Json) : Except String VerifiedControllability := do
  let c ← fromJson? (α := ControllabilityLit) j
  verifyControllability c

/-- Parse a JSON string and `verifyControllability` it. -/
def verifyControllabilityJson (s : String) : Except String VerifiedControllability := do
  let j ← Json.parse s
  verifyControllabilityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsControllability

open Englib.Run Englib.Cert

/-- Checks `controllability` certificates. -/
def checkControllability : KindCheck := .json fun j => do
  let V ← verifyControllabilityOfJson j
  pure ("controllability-ok", s!"  ({V.text}; ",
    ["the model (A, B, C) describes the real system", "time is in whole steps (discrete time)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "controllability", check := checkControllability }]

end Englib.Cert.Kinds.CoreDynamicsControllability
