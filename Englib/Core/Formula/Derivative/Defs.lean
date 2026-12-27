/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Defs

/-!
# Derivatives of formulas: definitions

The definitions of `Englib.Core.Formula.Derivative` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The derivative of a formula with respect to input `k`. A table, the smaller or the greater of
two values and `|a|` have corners, so they get `1 / 0`, which has no range. -/
def diff (k : Nat) : Formula → Formula
  | var i => const (if i = k then 1 else 0)
  | const _ => const 0
  | add a b => add (diff k a) (diff k b)
  | sub a b => sub (diff k a) (diff k b)
  | mul a b => add (mul (diff k a) b) (mul a (diff k b))
  | div a b => div (sub (mul (diff k a) b) (mul a (diff k b))) (pow b 2)
  | neg a => neg (diff k a)
  | pow _ 0 => const 0
  | pow a (n + 1) => mul (mul (const (n + 1)) (pow a n)) (diff k a)
  | sqrt a => div (diff k a) (mul (const 2) (sqrt a))
  | exp a => mul (exp a) (diff k a)
  | log a => div (diff k a) a
  | pi => const 0
  | sin a => mul (cos a) (diff k a)
  | cos a => mul (neg (sin a)) (diff k a)
  | table _ _ => div (const 1) (const 0)
  | table2 _ _ _ => div (const 1) (const 0)
  | curve _ _ => div (const 1) (const 0)
  | curve2 _ _ _ => div (const 1) (const 0)
  | atan a => mul (div (const 1) (add (const 1) (pow a 2))) (diff k a)
  | asin a => mul (div (const 1) (sqrt (sub (const 1) (pow a 2)))) (diff k a)
  | minOf _ _ => div (const 1) (const 0)
  | maxOf _ _ => div (const 1) (const 0)
  | absOf _ => div (const 1) (const 0)

end Formula

end Englib

