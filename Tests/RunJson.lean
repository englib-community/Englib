/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean.Data.Json
import Englib.Run.Json
import Englib.Run.Deriving

/-!
# Tests: the checker's JSON behaves as Lean's

`Englib.Run.Json` is a copy of Lean's JSON that imports no `Lean`, so that the checker stays
small. A certificate must get the same answer from it as from Lean's: the same values, the same
refusals of malformed files with the same messages, and the same messages from derived decoders.
CI also compares the two on every example certificate (through the checker's output).
-/

/-- Lean's and Englib's parsers agree on `s`: the same compact text, or the same error. -/
def sameParse (s : String) : Bool :=
  match Lean.Json.parse s, Englib.Run.Json.parse s with
  | .ok a, .ok b => a.compress == b.compress && a.pretty == b.pretty
  | .error e, .error e' => e == e'
  | _, _ => false

-- Well formed: numbers in every notation, escapes, surrogate pairs, nesting, white space.
#guard sameParse "{\"a\": [1, -2.50, 3e2, 4E-3, -0.0, 1.5e+3], \"b\": {\"c\": null}}"
#guard sameParse "\"tab\\t quote\\\" slash\\/ \\u00e9 \\ud83d\\ude00\""
#guard sameParse " \n\t[true, false, null, \"\", {}, []] \r\n"
#guard sameParse "123456789012345678901234567890.123456789"
-- Arrays of objects, where the parser shares the keys and values equal to those of the element
-- before: objects of the same shape and of different shapes, nested arrays, repeated and
-- changing values, small and large numbers, and a duplicate key after a shared one.
#guard sameParse ("[{\"a\": 1, \"b\": \"x\", \"c\": [0, 255, 256]}, {\"a\": 1, \"b\": \"y\", " ++
  "\"c\": [0, 255, 257]}, {\"b\": \"x\", \"d\": {\"a\": 1}}, {\"a\": 2.5, \"c\": []}, 7]")
#guard sameParse "[[1, 2], [1, 3], [[1]], {\"1\": 1}, \"1\", -1, 1e0, 10e-1, 1.0]"
#guard sameParse "[{\"a\": 1, \"b\": 2}, {\"a\": 1, \"a\": 2}]"
-- Arrays of fractions, kept as numbers: the same text comes back. Then arrays with a number that is
-- written in another way, or with something else.
#guard sameParse "[\"1/2\", \"-3/4\", 5, -7, 0, \"10/3\" , \"0/5\"]"
#guard sameParse ("[[ \"123456789012345678/1234567890123456789\",\n\"-1234567890123456789/2\"], " ++
  "[\"98765432109876543210987654321098765432109876543210/1000000000000000000000000000000000001\"]]")
#guard ["[\"01/2\"]", "[\"1/02\"]", "[\"1/1\"]", "[\"1/0\"]", "[\"-0/5\"]", "[\"1/2\", -0]",
  "[\"1/2\", 0.5]", "[\"1/2\", 1e2]", "[\"1/2\", 01]", "[\"1/2\", \"x\"]", "[\"1/2\", \"3\"]",
  "[\"1/2 \"]", "[\"+1/2\"]", "[\"1/2\", [\"1/3\"]]", "[\"1/2\", null, {\"a\": [\"2/3\"]}]",
  "[\"é\"]",
  "[\"1/2\\u0030\"]", "{\"a\": [\"1/2\"], \"b\": [\"1/2\"]}",
  "[[\"1/2\"], [\"1/2\", 3], [1, 2]]"].all sameParse
#guard ["[\"1/2\"", "[\"1/2\",", "[\"1/2\",]", "[\"1/2\" 3]", "[\"1/", "[\"1", "[\"", "[\"1/2\"] x",
  "[\"1/2\"}"].all sameParse
-- Malformed: each refused with the same message.
#guard ["", "{", "[1,]", "{\"a\": 1, \"a\": 2}", "01", "1.", "-", "\"\\u12\"", "1e", "[1 2]",
  "{\"a\" 1}", "tru", "nul", "\"abc", "1e100001", "[1] x", "{\"a\":}"].all sameParse

/-- A structure decoded the derived way, with an optional field and a nested one. -/
structure Inner where
  /-- A number. -/
  n : Nat
  deriving Englib.Run.FromJson, Englib.Run.ToJson, Lean.FromJson, Lean.ToJson

/-- A structure decoded the derived way. -/
structure Outer where
  /-- A string. -/
  name : String
  /-- An optional integer. -/
  k : Option Int
  /-- A nested structure. -/
  inner : Array Inner
  deriving Englib.Run.FromJson, Englib.Run.ToJson, Lean.FromJson, Lean.ToJson

/-- Lean's and Englib's derived decoders agree on `s`: the same value, or the same error. -/
def sameDecode (s : String) : Bool :=
  match (Lean.Json.parse s >>= Lean.fromJson? (α := Outer)),
      (Englib.Run.Json.parse s >>= Englib.Run.fromJson? (α := Outer)) with
  | .ok a, .ok b => (Lean.toJson a).compress == (Englib.Run.toJson b).compress
  | .error e, .error e' => e == e'
  | _, _ => false

#guard sameDecode "{\"name\": \"x\", \"inner\": [{\"n\": 1}, {\"n\": 2}]}"
#guard sameDecode "{\"name\": \"x\", \"k\": -3, \"inner\": []}"
#guard sameDecode "{\"name\": \"x\", \"k\": null, \"inner\": []}"
-- Decoded from an array of fractions: pairs, strings and integers as from the text.
#guard (Englib.Run.Json.parse "[[0, \"1/2\"], [\"3/4\", 5]]" >>=
  Englib.Run.fromJson? (α := Array (Englib.Run.Json × Englib.Run.Json))).toOption.map
    (·.map fun p => (p.1.compress, p.2.compress)) == some #[("0", "\"1/2\""), ("\"3/4\"", "5")]
#guard (Englib.Run.Json.parse "[\"1/2\", 3]" >>= Englib.Run.fromJson? (α := Array String))
  matches .error "String expected"
#guard (Englib.Run.Json.parse "[\"1/2\", \"3/7\"]" >>=
  Englib.Run.fromJson? (α := Array String)).toOption == some #["1/2", "3/7"]
#guard (Englib.Run.Json.parse "[\"1/2\", 1, 2]" >>= Englib.Run.fromJson? (α := Nat × Nat))
  matches .error _
-- Errors: a missing field, a wrong type, a nested error, a non-integer, a non-object.
#guard ["{\"inner\": []}", "{\"name\": 1, \"inner\": []}",
  "{\"name\": \"x\", \"inner\": [{\"n\": -1}]}", "{\"name\": \"x\", \"k\": 1.5, \"inner\": []}",
  "{\"name\": \"x\", \"inner\": [{\"n\": 90.0}]}", "[]", "{\"name\": \"x\", \"inner\": {}}"].all
  sameDecode
-- The messages a certificate's author sees.
#guard (Englib.Run.Json.parse "{\"name\": 1, \"inner\": []}" >>=
  Englib.Run.fromJson? (α := Outer)) matches .error "Outer.name: String expected"
-- Nesting is bounded: a hostile file cannot use up the stack.
def nested (n : Nat) : String := String.ofList (List.replicate n '[' ++ List.replicate n ']')
#guard (Englib.Run.Json.parse (nested Englib.Run.Json.Parser.maxDepth)) matches .ok _
#guard (Englib.Run.Json.parse (nested (Englib.Run.Json.Parser.maxDepth + 1))) matches .error _
