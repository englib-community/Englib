/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: integer ranges and integer case tables

Checks of `Englib.Core.IntRange` and of the `integer-ranges` and `integer-cases` checkers.
-/

namespace Englib.Tests.IntRange

open Englib.IntRange Englib.IntRange.Program

/-- `x ∈ [-10, 10]`; node 1 is `x · x`, declared within `[0, 100]`. -/
def square : Program where
  range := #[(-10, 10)]
  ops := #[.var 0, .mul 0 0]
  bound := #[none, some (0, 100)]
  next := #[]

-- the interval of `x · x` is `[-100, 100]`: refused whole, proved when split at 0
#guard !square.check .leaf
#guard square.check (.split 0 (-1) .leaf .leaf)

/-- A counter `n ∈ [0, 9]` whose next value is `(n + 1) % 10`. -/
def counter : Program where
  range := #[(0, 9)]
  ops := #[.var 0, .const 1, .add 0 1, .rem 2 10]
  bound := #[none, none, none, none]
  next := #[(0, 3)]

#guard counter.check .leaf
-- without the remainder, 10 leaves the range
#guard !{ counter with next := #[(0, 2)] }.check .leaf

-- truncation toward zero: -7 / 2 = -3, -7 % 2 = -1
#guard (Op.div 0 2).eval (fun _ => 0) #[-7] = -3
#guard (Op.rem 0 2).eval (fun _ => 0) #[-7] = -1
#guard (Op.shr 0 1).eval (fun _ => 0) #[-7] = -4

/-- Cases over `t ∈ [0, 10]`: `t ≤ 4` and `t ≥ 5`. -/
def table : Table := ⟨#[(0, 10)], #[#[(0, 4)], #[(5, 10)]]⟩

#guard !table.check .leaf
#guard table.check (.split 0 4 .leaf .leaf)
-- an overlap at 4
#guard !(⟨#[(0, 10)], #[#[(0, 4)], #[(4, 10)]]⟩ : Table).check (.split 0 4 .leaf .leaf)
-- a gap at 5
#guard !(⟨#[(0, 10)], #[#[(0, 4)], #[(6, 10)]]⟩ : Table).check (.split 0 4 .leaf .leaf)

/-- The JSON checker: a 16-bit product in 32 bits, and in 16. -/
def json : String := "{\"kind\": \"integer-ranges\",
  \"variables\": [{\"name\": \"e\", \"type\": \"int16\"}],
  \"nodes\": [{\"name\": \"p\", \"op\": \"mul\", \"args\": [\"e\", 12], \"type\": \"int32\"}]}"

#guard (Cert.verifyIntegerRangesJson json).toBool
#guard !(Cert.verifyIntegerRangesJson (json.replace "int32" "int16")).toBool
#guard (Cert.verifyIntegerRangesJson (json.replace "\"mul\"" "\"div\"")).toBool
-- a division by 0 is refused
#guard !(Cert.verifyIntegerRangesJson
  ((json.replace "\"mul\"" "\"div\"").replace "12]" "0]")).toBool

/-- The JSON checker on a table with an enumeration. -/
def cases : String := "{\"kind\": \"integer-cases\",
  \"variables\": [{\"name\": \"m\", \"values\": [\"a\", \"b\", \"c\"]}],
  \"cases\": [{\"when\": [{\"variable\": \"m\", \"high\": \"a\"}]},
              {\"when\": [{\"variable\": \"m\", \"low\": \"b\"}]}],
  \"split\": {\"split\": \"m\", \"at\": \"a\", \"le\": \"leaf\", \"gt\": \"leaf\"}}"

#guard (Cert.verifyIntegerCasesJson cases).toBool
#guard !(Cert.verifyIntegerCasesJson (cases.replace "\"low\": \"b\"" "\"low\": \"c\"")).toBool

end Englib.Tests.IntRange
