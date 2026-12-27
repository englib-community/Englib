/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Marc Huisinga
-/
-- Modified for Englib (2026) from Lean 4 v4.37.1: namespace `Englib.Run`, `Init` and `Std` only.
module

public import Englib.Run.Json.Printer
public import Init.Data.ToString.Macro
import Init.Data.Array.GetLit

set_option autoImplicit true
set_option relaxedAutoImplicit true


public section

namespace Englib.Run

universe u

/-- Types that can be decoded from JSON. `deriving FromJson` (with
`meta import Englib.Run.Deriving`) generates an instance, as Lean's does for its own class. -/
class FromJson (α : Type u) where
  /-- Decode a value, or say why it cannot be decoded. -/
  fromJson? : Json → Except String α

export FromJson (fromJson?)

/-- Types that can be encoded as JSON; `deriving ToJson` generates an instance, as Lean's does for
its own class: a structure becomes an object (an `Option` field whose name ends with `?` is
written without the `?`, and left out when it is `none`), `none` becomes `null`, arrays and lists
become arrays, and a constructor of an inductive type becomes its name or an object keyed by it.
-/
class ToJson (α : Type u) where
  /-- Encode a value. -/
  toJson : α → Json

export ToJson (toJson)

/-- A single number of a `blob` is given as the number or the string it stands for. -/
instance : FromJson Json := ⟨fun j => .ok <| match j with
  | .blob b => if b.shape.isEmpty then j.force else j
  | j => j⟩
instance : ToJson Json := ⟨id⟩

instance : FromJson JsonNumber := ⟨Json.getNum?⟩
instance : ToJson JsonNumber := ⟨Json.num⟩

instance : FromJson Unit :=
  ⟨fun
    | .obj .empty => .ok ()
    | json => .error s!"expected \{} to decode Unit, got {json}"⟩
instance : ToJson Unit := ⟨fun _ => Json.obj {}⟩
instance : FromJson Empty where
  fromJson? j := throw (s!"type Empty has no constructor to match JSON value '{j}'. \
                           This occurs when deserializing a value for type Empty, \
                           e.g. at type Option Empty with code for the 'some' constructor.")

instance : ToJson Empty := ⟨nofun⟩
-- looks like id, but there are coercions happening
instance : FromJson Bool := ⟨Json.getBool?⟩
instance : ToJson Bool := ⟨fun b => b⟩
instance : FromJson Nat := ⟨Json.getNat?⟩
instance : ToJson Nat := ⟨fun n => n⟩
instance : FromJson Int := ⟨Json.getInt?⟩
instance : ToJson Int := ⟨fun n => Json.num n⟩
instance : FromJson String := ⟨Json.getStr?⟩
instance : ToJson String := ⟨fun s => s⟩
instance : FromJson String.Slice := ⟨Except.map String.toSlice ∘ Json.getStr?⟩
instance : ToJson String.Slice := ⟨fun s => s.copy⟩

instance : FromJson System.FilePath := ⟨fun j => System.FilePath.mk <$> Json.getStr? j⟩
instance : ToJson System.FilePath := ⟨fun p => p.toString⟩

/-! The readers and writers of arrays, lists, options, pairs and fields are compiled once for all
element types (`@[nospecialize]`), not once for each type: hundreds of certificate kinds use them,
and the checker must stay small. -/

/-- An array, each element decoded by `f`; fails with "expected JSON array, got '…'" on anything
else. A `blob` is decoded one element at a time, without building its JSON array. -/
@[inline] def readArray (f : Json → Except String α) : Json → Except String (Array α)
  | Json.arr a => a.mapM f
  | Json.blob b =>
    if b.shape.isEmpty then throw s!"expected JSON array, got '{Json.blob b}'"
    else do
      let n := b.length
      let mut out : Array α := Array.mkEmpty n
      for i in [0:n] do
        out := out.push (← f (Json.blob (b.sub i)))
      return out
  | j          => throw s!"expected JSON array, got '{j}'"

/-- An array, each element decoded (`readArray`). -/
@[noinline, nospecialize]
protected def Array.fromJson? [FromJson α] (j : Json) : Except String (Array α) :=
  readArray fromJson? j

instance [FromJson α] : FromJson (Array α) where
  fromJson? := Array.fromJson?

/-- An array, each element encoded. -/
@[noinline, nospecialize]
protected def Array.toJson [ToJson α] (a : Array α) : Json :=
  Json.arr (a.map toJson)

instance [ToJson α] : ToJson (Array α) where
  toJson := Array.toJson

/-- A list, read as an array. -/
@[noinline, nospecialize]
protected def List.fromJson? [FromJson α] (j : Json) : Except String (List α) :=
  (fromJson? j (α := Array α)).map Array.toList

instance [FromJson α] : FromJson (List α) where
  fromJson? := List.fromJson?

/-- A list, written as an array. -/
@[noinline, nospecialize]
protected def List.toJson [ToJson α] (a : List α) : Json :=
  toJson a.toArray

instance [ToJson α] : ToJson (List α) where
  toJson := List.toJson

/-- `null` as `none`, anything else decoded as `some`. -/
@[noinline, nospecialize]
protected def Option.fromJson? [FromJson α] : Json → Except String (Option α)
  | Json.null => Except.ok none
  | j         => some <$> fromJson? j

instance [FromJson α] : FromJson (Option α) where
  fromJson? := Option.fromJson?

/-- `none` as `null`, `some a` as `a`. -/
@[noinline, nospecialize]
protected def Option.toJson [ToJson α] : Option α → Json
  | none   => Json.null
  | some a => toJson a

instance [ToJson α] : ToJson (Option α) where
  toJson := Option.toJson

/-- A pair, from an array of two elements. -/
@[noinline, nospecialize]
protected def Prod.fromJson? {α : Type u} {β : Type v} [FromJson α] [FromJson β] :
    Json → Except String (α × β)
  | Json.arr #[ja, jb] => do
    let ⟨a⟩ : ULift.{v} α := ← (fromJson? ja).map ULift.up
    let ⟨b⟩ : ULift.{u} β := ← (fromJson? jb).map ULift.up
    return (a, b)
  | Json.blob b => do
    unless b.length == 2 do throw s!"expected pair, got '{Json.blob b}'"
    let ⟨a⟩ : ULift.{v} α := ← (fromJson? (Json.blob (b.sub 0))).map ULift.up
    let ⟨c⟩ : ULift.{u} β := ← (fromJson? (Json.blob (b.sub 1))).map ULift.up
    return (a, c)
  | j => throw s!"expected pair, got '{j}'"

instance {α : Type u} {β : Type v} [FromJson α] [FromJson β] : FromJson (α × β) where
  fromJson? := Prod.fromJson?

/-- A pair, as an array of two elements. -/
@[noinline, nospecialize]
protected def Prod.toJson [ToJson α] [ToJson β] : α × β → Json
  | (a, b) => Json.arr #[toJson a, toJson b]

instance [ToJson α] [ToJson β] : ToJson (α × β) where
  toJson := Prod.toJson

/-- A floating-point number; `NaN` and the infinities as strings. -/
protected def Float.toJson (x : Float) : Json :=
  match JsonNumber.fromFloat? x with
  | Sum.inl e => Json.str e
  | Sum.inr n => Json.num n

instance : ToJson Float where
  toJson := Float.toJson

/-- A floating-point number, or one of the strings `NaN`, `Infinity`, `-Infinity`. -/
protected def Float.fromJson? : Json → Except String Float
  | (Json.str "Infinity") => Except.ok (1.0 / 0.0)
  | (Json.str "-Infinity") => Except.ok (-1.0 / 0.0)
  | (Json.str "NaN") => Except.ok (0.0 / 0.0)
  | (Json.num jn) => Except.ok jn.toFloat
  | _ => Except.error "Expected a number or a string 'Infinity', '-Infinity', 'NaN'."

instance : FromJson Float where
  fromJson? := Float.fromJson?

namespace Json

/-- The field `k` of an object, decoded; a missing field is read as `null` (so an `Option` field may
be left out). -/
def getObjValAs? (j : Json) (α : Type u) [FromJson α] (k : String) : Except String α :=
  fromJson? <| j.getObjValD k

/-- The field `k` of an object, decoded; its error starts with `pre` (the name of the structure and
of its field). For `deriving FromJson`. -/
@[noinline, nospecialize]
def getField {α : Type u} [FromJson α] (j : Json) (k pre : String) : Except String α :=
  match fromJson? (j.getObjValD k) with
  | .ok a => .ok a
  | .error e => .error (pre ++ e)

/-- The field `k` when the value is `some`, nothing when it is `none` (for `ToJson`). -/
def opt [ToJson α] (k : String) : Option α → List (String × Json)
  | none   => []
  | some o => [⟨k, toJson o⟩]

/-- Returns the string value or single key name, if any. -/
def getTag? : Json → Option String
  | .str tag => some tag
  | .obj kvs => guard (kvs.size == 1) *> kvs.minKey?
  | _        => none

/-- The last component of a field name, as a string. -/
def fieldString : Lean.Name → String
  | Lean.Name.str _ s => s
  | _ => ""

/--
Parses a JSON-encoded `structure` or `inductive` constructor, assuming the tag has already been
checked and {name}`nFields` is nonzero. Used mostly by `deriving FromJson`.
-/
def parseCtorFields
    (json : Json)
    (tag : String)
    (nFields : Nat)
    (fieldNames? : Option (Array Lean.Name)) : Except String (Array Json) := do
  let payload  ← getObjVal? json tag
  match fieldNames? with
  | some fieldNames =>
    fieldNames.mapM (getObjVal? payload <| fieldString ·)
  | none =>
    if nFields == 1 then
      Except.ok #[payload]
    else
      let fields ← getArr? payload
      if fields.size == nFields then
        Except.ok fields
      else
        Except.error s!"incorrect number of fields: {fields.size} ≟ {nFields}"

end Json
end Englib.Run
