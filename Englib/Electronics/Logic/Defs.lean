/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Logic circuits: definitions

The definitions of `Englib.Electronics.Logic` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Logic

/-- NAND gate. -/
def nand (a b : Bool) : Bool := !(a && b)

/-- NAND gates in order. Wires are numbered: first the inputs, then one per gate. -/
structure Circuit where
  /-- The two wires entering each gate. -/
  gates : List (Nat × Nat)
  /-- Output wires. -/
  outputs : List Nat

namespace Circuit

variable (c : Circuit)

/-- Values of all wires, from those already known. A wire that does not exist counts as off;
`Wired` excludes it. -/
def run : List (Nat × Nat) → List Bool → List Bool
  | [], w => w
  | g :: l, w => run l (w ++ [nand (w.getD g.1 false) (w.getD g.2 false)])

/-- Every gate reads earlier wires. -/
def GatesWired : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | g :: l, n => g.1 < n ∧ g.2 < n ∧ GatesWired l (n + 1)

/-- Decidability of `GatesWired`. -/
def decGatesWired : (l : List (Nat × Nat)) → (n : Nat) → Decidable (GatesWired l n)
  | [], _ => .isTrue trivial
  | _ :: l, n =>
    have := decGatesWired l (n + 1)
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableGatesWired (l : List (Nat × Nat)) (n : Nat) : Decidable (GatesWired l n) :=
  decGatesWired l n

/-- All gates and outputs read existing wires, for `n` inputs. -/
def Wired (n : Nat) : Prop :=
  GatesWired c.gates n ∧ ∀ o ∈ c.outputs, o < n + c.gates.length

instance decidableWired (n : Nat) : Decidable (c.Wired n) := by unfold Wired; infer_instance

/-- Outputs. -/
def eval {n : Nat} (x : Fin n → Bool) : List Bool :=
  let w := run c.gates (List.ofFn x)
  c.outputs.map fun o => w.getD o false

end Circuit

/-- Two circuits with the same inputs. -/
structure Pair where
  /-- Number of inputs. -/
  inputs : Nat
  /-- First circuit. -/
  left : Circuit
  /-- Second circuit. -/
  right : Circuit

/-- The assignment of `n + 1` bits: `b` first, then `x`. -/
def consBit {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else x ⟨i.val - 1, by omega⟩

/-- `P` holds for every assignment of `n` bits, tried one by one (`2 ^ n` of them): the first bit
`false`, then `true`, then the others. -/
def forallFuns : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, P => P fun i => i.elim0
  | n + 1, P => forallFuns n (fun x => P (consBit false x)) &&
      forallFuns n (fun x => P (consBit true x))

namespace Pair

variable (p : Pair)

/-- **Exact check**: every input is tried. -/
def Check : Prop :=
  p.left.Wired p.inputs ∧ p.right.Wired p.inputs ∧
    ∀ x : Fin p.inputs → Bool, p.left.eval x = p.right.eval x

/-- The check as the checker runs it, every input tried (`Pair.checkB_iff`). -/
def checkB : Bool :=
  decide (p.left.Wired p.inputs) && decide (p.right.Wired p.inputs) &&
    forallFuns p.inputs fun x => p.left.eval x == p.right.eval x

variable {p}

end Pair

/-- Sum bit of a full adder. -/
def sumBit (a b c : Bool) : Bool := xor (xor a b) c

/-- Carry bit of a full adder. -/
def carryBit (a b c : Bool) : Bool := (a && b) || (c && (xor a b))

/-- Adder of two numbers, lowest bits first, with a carry: the sum bits and the last carry. -/
def ripple : List (Bool × Bool) → Bool → List Bool × Bool
  | [], c => ([], c)
  | d :: l, c =>
    let r := ripple l (carryBit d.1 d.2 c)
    (sumBit d.1 d.2 c :: r.1, r.2)

/-- Number with the given bits, lowest first. -/
def value : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * value l

end Logic

end Englib

