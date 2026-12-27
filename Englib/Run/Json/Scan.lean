/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init.Data.ByteArray
public import Init.Data.String.Basic

/-!
# A quick look at the top level of a JSON object

`Englib.Run.scanTop` reads the names of the top-level fields of a JSON object and the value of its
`"kind"` field, in one pass over the bytes, without building the JSON tree: the command-line
checker needs only these to choose the checker of a certificate and to report unknown fields,
and the chosen checker then parses the whole file once. It gives up (`none`) on anything it does
not read simply (escapes in a field name or in the kind, malformed text): the caller then parses
the whole file. Its answer only selects a checker and words an error; what is checked comes from
the full parse.
-/

public section

namespace Englib.Run

namespace Scan

/-- The byte at position `i` of the text, read in place. -/
@[inline] def byte (s : String) (i : Nat) (h : i < s.utf8ByteSize) : UInt8 := s.getUTF8Byte ⟨i⟩ h

/-- The byte at position `i` (0 after the end). -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then byte s i h else 0

/-- The text from position `i` to position `j`, if they are positions of characters. -/
def text? (s : String) (i j : Nat) : Option String := do
  let p ← s.pos? ⟨i⟩
  let q ← s.pos? ⟨j⟩
  if p ≤ q then return s.extract p q else none

/-- Whitespace in JSON. -/
@[inline] def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-- The first position at or after `i` that is not whitespace. -/
partial def skipWs (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then (if isWs (byte s i h) then skipWs s (i + 1) else i) else i

/-- After the opening quote at `i - 1`: the position after the closing quote, and whether the
string had an escape. -/
partial def skipStr (s : String) (i : Nat) (esc : Bool := false) : Option (Nat × Bool) :=
  if h : i < s.utf8ByteSize then
    let b := byte s i h
    if b == 34 then some (i + 1, esc)
    else if b == 92 then skipStr s (i + 2) true
    else skipStr s (i + 1) esc
  else none

/-- The position after the value that starts at `i` (a string, an object or array, or a
scalar), or `none` if the text ends first. -/
partial def skipVal (s : String) (i : Nat) : Option Nat :=
  if h : i < s.utf8ByteSize then
    let b := byte s i h
    if b == 34 then (skipStr s (i + 1)).map (·.1)
    else if b == 123 || b == 91 then nest (i + 1) 1
    else scalar i
  else none
where
  /-- Inside objects and arrays, `d` deep. -/
  nest (i d : Nat) : Option Nat :=
    if h : i < s.utf8ByteSize then
      let b := byte s i h
      if b == 34 then (skipStr s (i + 1)).bind fun (j, _) => nest j d
      else if b == 123 || b == 91 then nest (i + 1) (d + 1)
      else if b == 125 || b == 93 then (if d == 1 then some (i + 1) else nest (i + 1) (d - 1))
      else nest (i + 1) d
    else none
  /-- A number, `true`, `false` or `null`. -/
  scalar (i : Nat) : Option Nat :=
    if h : i < s.utf8ByteSize then
      let b := byte s i h
      if b == 44 || b == 125 || b == 93 || isWs b then some i else scalar (i + 1)
    else some i

/-- The fields from position `i` on (just after `{` or `,`), with the kind found so far. -/
partial def fields (s : String) (i : Nat) (keys : Array String) (kind : Option String) :
    Option (Option String × Array String) := do
  let i := skipWs s i
  if h : i < s.utf8ByteSize then
    if byte s i h == 125 && keys.isEmpty then
      return (kind, keys)
    unless byte s i h == 34 do none
    let (j, esc) ← skipStr s (i + 1)
    if esc then none
    let key ← text? s (i + 1) (j - 1)
    let j := skipWs s j
    unless byteAt s j == 58 do none
    let v := skipWs s (j + 1)
    let (after, kind) ← if key == "kind" && byteAt s v == 34 then do
        let (e, esc) ← skipStr s (v + 1)
        if esc then none
        let k ← text? s (v + 1) (e - 1)
        pure (e, some k)
      else do
        let e ← skipVal s v
        -- a kind that is not a string is no kind
        pure (e, if key == "kind" then none else kind)
    let keys := keys.push key
    let a := skipWs s after
    if byteAt s a == 44 then fields s (a + 1) keys kind
    else if byteAt s a == 125 then
      if skipWs s (a + 1) == s.utf8ByteSize then return (kind, keys) else none
    else none
  else none

end Scan

/-- **The top level of a JSON object, quickly**: the value of its `"kind"` field if it is a
plain string (the last one if repeated), and the names of its fields in order; `none` when the
text is not read simply (the caller then parses it in full). -/
def scanTop (s : String) : Option (Option String × Array String) :=
  let i := Scan.skipWs s 0
  if Scan.byteAt s i == 123 then Scan.fields s (i + 1) #[] none else none

end Englib.Run
