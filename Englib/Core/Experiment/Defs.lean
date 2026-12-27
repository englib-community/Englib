/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Plans of tests and what they can estimate: definitions

The definitions of `Englib.Core.Experiment` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Experiment

/-- A term of a linear model: the exponent of each factor. `[]` or all zeros is the mean, one `1`
a main effect, two `1` a two-factor interaction, one `2` a quadratic effect. -/
abbrev Term := List Nat

/-- `v` to the power `k`. -/
def powQ (v : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => v * powQ v k

/-- The value of a term at the levels `x` of the factors (a missing level is 0). -/
def Term.val : Term → List Rat → Rat
  | [], _ => 1
  | k :: e, x => powQ (x.headD 0) k * Term.val e x.tail

/-- The table of the terms `ts` at the tests: one row for each test. -/
def table (tests : Array (List Rat)) (ts : Array Term) : Array (Array Rat) :=
  tests.map fun x => ts.map fun t => t.val x

/-- The entry `(i, j)` of a table. -/
def entryQ (T : Array (Array Rat)) (i j : Nat) : Rat := (T.getD i #[]).getD j 0

/-- What is said of one effect of the model. -/
inductive Effect where
  /-- It can be estimated: the estimate is the sum of the measured values times `weights`, which
  are the columns of the model combined with `combo` (so it is the least-squares one); its variance
  is `variance` times that of one test; each neglected term adds its size times its entry of
  `aliases`. -/
  | estimated (combo weights : Array Rat) (variance : Rat) (aliases : Array Rat)
  /-- It cannot be estimated: changing the effects of the model by `change` changes no test. -/
  | confused (change : Array Rat)
  deriving Repr, Inhabited

/-- The check of what is said of the effect number `a`, from the tables `X` of the model and `Z` of
the neglected terms, for `n` tests, `p` effects and `q` neglected terms. -/
def Effect.ok (n p q : Nat) (X Z : Array (Array Rat)) (a : Nat) : Effect → Bool
  | .estimated c w v al =>
    ((List.finRange n).all fun i =>
      decide (w.getD i 0 = MatQ.dot (fun b : Fin p => entryQ X i b) fun b => c.getD b 0)) &&
    ((List.finRange p).all fun b =>
      decide (MatQ.dot (fun i : Fin n => w.getD i 0) (fun i => entryQ X i b) =
        if a = b.val then 1 else 0)) &&
    decide (MatQ.dot (fun i : Fin n => w.getD i 0) (fun i => w.getD i 0) = v) &&
    ((List.finRange q).all fun k =>
      decide (MatQ.dot (fun i : Fin n => w.getD i 0) (fun i => entryQ Z i k) = al.getD k 0))
  | .confused d =>
    decide (d.getD a 0 ≠ 0) &&
    ((List.finRange n).all fun i =>
      decide (MatQ.dot (fun b : Fin p => entryQ X i b) (fun b => d.getD b 0) = 0))

/-! ### Products of distinct factors -/

/-- The product of two columns, test by test. -/
def mulCol (c d : List Rat) : List Rat := c.zipWith (· * ·) d

/-- **The first product of `r` more columns that fails `test`**, over every choice of `r` of the
columns `cs` (each with its number), in the order of the list; `S` and `col` are the numbers and the
product of those already chosen. `none`: every choice passes. -/
def findWord (test : List Nat → List Rat → Bool) :
    Nat → List (Nat × List Rat) → List Nat → List Rat → Option (List Nat)
  | 0, _, S, col => if test S col then none else some S
  | _ + 1, [], _, _ => none
  | r + 1, (j, c) :: cs, S, col =>
    match findWord test r cs (S ++ [j]) (mulCol col c) with
    | some T => some T
    | none => findWord test (r + 1) cs S col

/-- The columns of the factors, one for each of the `k` factors. -/
def columns (k : Nat) (tests : Array (List Rat)) : List (Nat × List Rat) :=
  (List.range k).map fun j => (j, tests.toList.map fun x => x.getD j 0)

/-- The product of the factors `S` (their numbers), as a term with `k` exponents. -/
def wordTerm (k : Nat) (S : List Nat) : Term :=
  (List.range k).map fun j => if j ∈ S then 1 else 0

/-- The term is a product of `m` distinct factors. -/
def Term.isWord (m : Nat) (t : Term) : Bool := t.all (· ≤ 1) && decide (t.sum = m)

/-- The product of the factors `S`, with the column `col`, shifts no estimate of an effect with `m`
factors (but the effect `S` itself). An effect that cannot be estimated is not clear of anything. -/
def clearTest (k m : Nat) (model : Array Term) (effects : Array Effect) (S : List Nat)
    (col : List Rat) : Bool :=
  (List.range model.size).all fun a =>
    let t := model.getD a []
    !t.isWord m || decide (t = wordTerm k S) ||
      match effects.getD a default with
      | .confused _ => false
      | .estimated _ w _ _ => decide ((mulCol w.toList col).sum = 0)

/-- The plan, its linear model, and what is said of both. -/
structure Problem where
  /-- The number of factors. -/
  k : Nat
  /-- The levels of the factors in each test. -/
  tests : Array (List Rat)
  /-- The terms of the model. -/
  model : Array Term
  /-- The terms left out of the model, whose effect on the estimates is given. -/
  neglected : Array Term
  /-- What is said of each effect of the model. -/
  effects : Array Effect
  /-- `(m, r)`: each effect with `m` factors is clear of every product of `r` factors. -/
  clear : List (Nat × Nat)
  /-- The resolution, and as many factors whose product does not sum to 0. -/
  resolution : Option (Nat × List Nat)
  deriving Repr, Inhabited

/-- Every level is `-1` or `1`. -/
def Problem.twoLevel (P : Problem) : Bool :=
  P.tests.all fun x => (List.range P.k).all fun j =>
    decide (x.getD j 0 = 1) || decide (x.getD j 0 = -1)

/-- The first product of `r` factors that shifts an estimate of an effect with `m`. -/
def Problem.notClear (P : Problem) (m r : Nat) : Option (List Nat) :=
  findWord (clearTest P.k m P.model P.effects) r (columns P.k P.tests) []
    (P.tests.toList.map fun _ => 1)

/-- The first product of `r` factors whose sum over the tests is not 0. -/
def Problem.unbalanced (P : Problem) (r : Nat) : Option (List Nat) :=
  findWord (fun _ col => decide (col.sum = 0)) r (columns P.k P.tests) []
    (P.tests.toList.map fun _ => 1)

/-- The sum over the tests of the product of the factors `S`. -/
def Problem.wordSum (P : Problem) (S : List Nat) : Rat :=
  (P.tests.toList.map fun x => (S.map fun j => x.getD j 0).foldr (· * ·) 1).sum

/-- The check of the resolution `R`, shown by the factors `S`. -/
def Problem.resolutionOk (P : Problem) (R : Nat) (S : List Nat) : Bool :=
  P.twoLevel && decide (S.length = R) && decide (S.Nodup) && S.all (· < P.k) &&
    decide (P.wordSum S ≠ 0) &&
    (List.range (R - 1)).all fun r => (P.unbalanced (r + 1)).isNone

/-- Whether everything said of the effects is true. -/
def Problem.effectsOk (P : Problem) : Bool :=
  let X := table P.tests P.model
  let Z := table P.tests P.neglected
  decide (P.effects.size = P.model.size) && (List.range P.model.size).all fun a =>
    (P.effects.getD a default).ok P.tests.size P.model.size P.neglected.size X Z a

/-- **The check.** -/
def Problem.check (P : Problem) : Bool :=
  P.effectsOk && (P.clear.all fun c => (P.notClear c.1 c.2).isNone) &&
    P.resolution.all fun r => P.resolutionOk r.1 r.2

/-! ### Finding the evidence (not trusted) -/

/-- For each effect, the combination that estimates it, or a change that no test sees: from the
Gauss–Jordan elimination of `Xᵀ X`. Not trusted: `Effect.ok` checks what it gives. -/
def solve (p : Nat) (X : Array (Array Rat)) : Array (Bool × Array Rat) := Id.run do
  let mut m : Array (Array Rat) := (Array.range p).map fun a =>
    ((Array.range p).map fun b => X.foldl (fun s r => s + r.getD a 0 * r.getD b 0) 0) ++
      (Array.range p).map fun b => if a = b then 1 else 0
  let mut pivots : Array Nat := #[]
  let mut free : Array Nat := #[]
  for col in [0:p] do
    let r := pivots.size
    match (List.range' r (p - r)).find? fun i => entryQ m i col ≠ 0 with
    | none => free := free.push col
    | some i =>
      let row := m.getD i #[]
      m := m.set! i (m.getD r #[])
      let pv := row.getD col 0
      let row := row.map (· / pv)
      m := m.set! r row
      for i in [0:p] do
        if i ≠ r then
          let f := entryQ m i col
          if f ≠ 0 then
            m := m.set! i ((m.getD i #[]).zipWith (fun x y => x - f * y) row)
      pivots := pivots.push col
  let change (f : Nat) : Array Rat := (Array.range p).map fun b =>
    if b = f then 1 else
      match pivots.findIdx? (· == b) with
      | some r => -entryQ m r f
      | none => 0
  let changes := free.map change
  return (Array.range p).map fun a =>
    match changes.find? fun v => v.getD a 0 ≠ 0 with
    | some v => (false, v)
    | none => (true, (m.getD ((pivots.findIdx? (· == a)).getD 0) #[]).extract p (2 * p))

/-- What the plan gives for each effect of the model. Not trusted. -/
def findEffects (tests : Array (List Rat)) (model neglected : Array Term) : Array Effect :=
  let X := table tests model
  let Z := table tests neglected
  (solve model.size X).map fun (ok, c) =>
    if ok then
      let w := X.map fun r => (r.zipWith (· * ·) c).sum
      let al := (Array.range neglected.size).map fun k =>
        ((w.zip Z).foldl (fun s (v, r) => s + v * r.getD k 0) 0)
      .estimated c w (w.foldl (fun s v => s + v * v) 0) al
    else .confused c

end Experiment

end Englib
