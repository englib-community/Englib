/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Catalogs of standard parts

Engineers do not choose "a beam" or "a resistor": they pick one from a list set by a standard
or a maker, such as the steel profiles IPE 200, IPE 220, …, the metric screws M8, M10, …, or
the resistor values of the E24 series. Such a list is a *catalog*. A design that uses a part
outside its catalog is unusual, and a fix that names a part outside it cannot be bought.

A catalog here is data: named items, in order (smallest first, where that makes sense), and
where the data come from. Like a rule (`RuleRef`), a released catalog never changes: a new
edition is a new version. The data are never written from memory: each catalog says whether
they were checked against the standard itself or copied from a public secondary source that
still needs a review.

## Main definitions

* `CatalogSource`: how the data were obtained (from the standard, or a secondary source).
* `CatalogRef`: the standard or maker, the catalog's name and version, and its source.
* `Catalog α`: named items with data of type `α`.
* `Catalog.find?`: the item with a given name. `Catalog.firstOk`: the first item that passes a
  check.

## Main statements

* `Catalog.mem_of_find?`: a name found is an item of the catalog.
* `Catalog.firstOk_spec`: the item found is in the catalog and passes the check.

## Implementation notes

A proof that a part is an item of a catalog is about the Lean copy of the catalog. It does not
show that the copy is faithful (see `CatalogRef.source`), nor that the part bought matches its
catalog entry.

## Tags

catalog, standard part, preferred values, profile, fastener

## Summary

- Contents: catalogs of standard parts (named items, version, source)
- Results: **a part found by name is in the catalog**
-/

@[expose] public section

namespace Englib

/-- How the data of a catalog were obtained. -/
inductive CatalogSource where
  /-- Checked, value by value, against the standard or the maker's data by a reviewer. -/
  | checked (reviewer : String)
  /-- Copied from a public secondary source (named by its address): still to be checked
  against the standard. -/
  | secondary (address : String)
  deriving DecidableEq, Repr

/-- Where a catalog comes from. -/
structure CatalogRef where
  /-- The standard or the maker's document. -/
  rule : RuleRef
  /-- The catalog's name, such as `E24` or `IPE`. -/
  name : String
  /-- Its version in Englib: a released version never changes. -/
  version : Nat
  /-- How its data were obtained. -/
  source : CatalogSource
  deriving DecidableEq, Repr

/-- A catalog: named items with data of type `α`, in order (smallest first where that makes
sense), and where they come from. -/
structure Catalog (α : Type) where
  /-- Where it comes from. -/
  ref : CatalogRef
  /-- The items: a name, such as `IPE 200`, and its data. -/
  items : List (String × α)

namespace Catalog

variable {α : Type} (c : Catalog α)

/-- The data of the item named `n`, if there is one. -/
def find? (n : String) : Option α := (c.items.find? (·.1 == n)).map (·.2)

/-- The first item (in the catalog's order) whose data pass `ok`. -/
def firstOk (ok : α → Bool) : Option (String × α) := c.items.find? (ok ·.2)

/-- The names of the items. -/
def names : List String := c.items.map (·.1)

variable {c}

/-- **A name found is an item of the catalog**, with the data returned. -/
theorem mem_of_find? {n : String} {a : α} (h : c.find? n = some a) : (n, a) ∈ c.items := by
  unfold find? at h
  cases hf : c.items.find? (·.1 == n) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hn : p.1 = n := by simpa using List.find?_some hf
    obtain ⟨p1, p2⟩ := p
    simp only at hn h
    subst hn h
    exact hm

/-- **The item found is in the catalog and passes the check.** -/
theorem firstOk_spec {ok : α → Bool} {p : String × α} (h : c.firstOk ok = some p) :
    p ∈ c.items ∧ ok p.2 = true :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

end Catalog

end Englib
