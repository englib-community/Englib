/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Machine.Tools.Defs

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

/-- **Every fastener can be turned with a tool from the kit.** -/
theorem in_kit {n : Nat} {need : Fin n → String} {kit : List String} {most : Nat}
    (h : Check need kit most) (i : Fin n) : need i ∈ kit := h.1 i

/-- **The design needs at most `most` different tools.** -/
theorem few_tools {n : Nat} {need : Fin n → String} {kit : List String} {most : Nat}
    (h : Check need kit most) : ((List.finRange n).map need).eraseDups.length ≤ most := h.2

end Englib.Tools
