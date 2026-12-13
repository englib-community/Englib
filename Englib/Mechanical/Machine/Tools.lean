/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Machine.Fasteners

/-!
# Tools for fasteners, and toolkits

Each bolt or screw is turned with one tool size. A hex bolt or nut needs a spanner (wrench) as
wide as its head across the flats: 16 mm for an M10 (ISO), 17 mm in the older DIN sizes. A
socket-head, button-head or grub screw needs a hex key (Allen key) of its own size.

A design is easier to build and to repair when a small toolkit turns all its fasteners. This
module gives the tool for each fastener and checks a design against a kit.

## Main definitions

* `Tools.Head`: the kind of head: hex (ISO or DIN size), socket, button, grub.
* `Tools.sizes`: the catalog of tool sizes, by thread (M1 to M64).
* `Tools.toolFor`: the tool a fastener needs, written like `spanner 16` or `hex key 8`.
* `Tools.Check`: every fastener's tool is in the kit, and the design needs at most so many
  different tools.

## Main statements

* `Tools.in_kit`, `Tools.few_tools`: what a passed check means.

## Source

The "Spanner (wrench) sizes" table of the Wikipedia page "ISO metric screw thread" (read
2026-12-09), with its columns hex ISO (ISO 4014), hex DIN (DIN 934), socket-head cap screw,
button-head or countersunk cap screw, grub screw. One cell is left out: the socket-head key
for M14 reads 10 mm there, the same as M12, where every other row grows with the thread. The
catalog is `secondary`: still to be checked against the standards.

## Tags

spanner, wrench, hex key, toolkit, assembly, maintenance, catalog

## Summary

- Contents: spanner and hex key sizes for M1–M64 (catalog); toolkits
- Results: **every fastener can be turned with a tool from the kit**

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib.Tools

/-- The kind of head of a fastener, which sets the tool. -/
inductive Head where
  /-- Hex head or hex nut, ISO width across flats. -/
  | hexIso
  /-- Hex head or hex nut, DIN 934 width across flats (older; differs for M10, M12, M14,
  M22). -/
  | hexDin
  /-- Socket-head cap screw: a hex key. -/
  | socket
  /-- Button-head or countersunk cap screw: a hex key. -/
  | button
  /-- Grub (set) screw: a hex key. -/
  | grub
  deriving DecidableEq, Repr

/-- The column of each head in the table. -/
def Head.column : Head → ℕ
  | .hexIso => 0 | .hexDin => 1 | .socket => 2 | .button => 3 | .grub => 4

/-- The tool kind of a head. -/
def Head.tool : Head → String
  | .hexIso | .hexDin => "spanner"
  | _ => "hex key"

/-- A head from its name in a certificate: `hex` (ISO), `hex-din`, `socket`, `button`,
`grub`. -/
def Head.ofName? : String → Option Head
  | "hex" => some .hexIso | "hex-din" => some .hexDin | "socket" => some .socket
  | "button" => some .button | "grub" => some .grub | _ => none

/-- The rows of the table: the tool size (mm) for each head, `none` where the table has none. -/
def rows : List (String × List (Option ℚ)) := [
  ("M1", [none, some (5 / 2), none, none, none]),
  ("M1.2", [none, some 3, none, none, none]),
  ("M1.4", [none, some 3, some (5 / 4), none, some (7 / 10)]),
  ("M1.6", [some (16 / 5), some (16 / 5), some (3 / 2), some (9 / 10), some (7 / 10)]),
  ("M2", [some 4, some 4, some (3 / 2), some (5 / 4), some (9 / 10)]),
  ("M2.5", [some 5, some 5, some 2, some (3 / 2), some (13 / 10)]),
  ("M3", [some (11 / 2), some (11 / 2), some (5 / 2), some 2, some (3 / 2)]),
  ("M3.5", [some 6, some 6, none, none, none]),
  ("M4", [some 7, some 7, some 3, some (5 / 2), some 2]),
  ("M5", [some 8, some 8, some 4, some 3, some (5 / 2)]),
  ("M6", [some 10, some 10, some 5, some 4, some 3]),
  ("M7", [some 11, some 11, none, none, none]),
  ("M8", [some 13, some 13, some 6, some 5, some 4]),
  ("M10", [some 16, some 17, some 8, some 6, some 5]),
  ("M12", [some 18, some 19, some 10, some 8, some 6]),
  ("M14", [some 21, some 22, none, none, none]),
  ("M16", [some 24, some 24, some 14, some 10, some 8]),
  ("M18", [some 27, some 27, some 14, some 12, none]),
  ("M20", [some 30, some 30, some 17, some 12, some 10]),
  ("M22", [some 34, some 32, some 17, some 14, none]),
  ("M24", [some 36, some 36, some 19, some 14, some 12]),
  ("M27", [some 41, some 41, some 19, some 17, some 14]),
  ("M30", [some 46, some 46, some 22, some 17, some 14]),
  ("M33", [some 50, some 50, some 24, none, none]),
  ("M36", [some 55, some 55, some 27, none, none]),
  ("M39", [some 60, some 60, none, none, none]),
  ("M42", [some 65, some 65, some 32, none, none]),
  ("M45", [some 70, some 70, none, none, none]),
  ("M48", [some 75, some 75, some 36, none, none]),
  ("M52", [some 80, some 80, some 36, none, none]),
  ("M56", [some 85, some 85, some 41, none, none]),
  ("M60", [some 90, some 90, none, none, none]),
  ("M64", [some 95, some 95, some 46, none, none])]

/-- **The catalog of tool sizes**, by thread. -/
def sizes : Catalog (List (Option ℚ)) where
  ref :=
    { rule := { issuer := "ISO / DIN", identifier := "ISO 4014, DIN 934, ISO 4762",
                edition := "as quoted", clause := "width across flats, hex socket size",
                jurisdiction := .none, force := .standard }
      name := "tool sizes for metric fasteners"
      version := 1
      source := .secondary "https://en.wikipedia.org/wiki/ISO_metric_screw_thread" }
  items := rows

/-- A size in mm, written like `5.5`. -/
def sizeText (q : ℚ) : String := Fasteners.hundredthsText (q * 100).floor.toNat

/-- **The tool a fastener needs**, written like `spanner 16` or `hex key 8`, if the
catalog has it. -/
def toolFor (thread : String) (h : Head) : Option String := do
  let row ← sizes.find? thread
  let size ← (row[h.column]?).join
  pure s!"{h.tool} {sizeText size}"

/-- **The check**: every fastener's tool is in the kit, and the design needs at most `most`
different tools. -/
def Check {n : ℕ} (need : Fin n → String) (kit : List String) (most : ℕ) : Prop :=
  (∀ i, need i ∈ kit) ∧ ((List.finRange n).map need).dedup.length ≤ most

instance {n : ℕ} (need : Fin n → String) (kit : List String) (most : ℕ) :
    Decidable (Check need kit most) := by
  unfold Check; infer_instance

/-- **Every fastener can be turned with a tool from the kit.** -/
theorem in_kit {n : ℕ} {need : Fin n → String} {kit : List String} {most : ℕ}
    (h : Check need kit most) (i : Fin n) : need i ∈ kit := h.1 i

/-- **The design needs at most `most` different tools.** -/
theorem few_tools {n : ℕ} {need : Fin n → String} {kit : List String} {most : ℕ}
    (h : Check need kit most) : ((List.finRange n).map need).dedup.length ≤ most := h.2

end Englib.Tools
