/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Steel.Profiles.Defs
public import Englib.Core.Catalog
public import Mathlib.Data.Rat.Defs

/-!
# Steel profiles: IPE, HEA and HEB beams

Steel beams are bought in standard shapes. The European I-beams *IPE* (narrow flanges) go from
IPE 80 (80 mm high) to IPE 600. The wide-flange *HEA* (light) and *HEB* (medium) go from 100 to
1000. A design names the profile ("IPE 240", "HEB 300"), not its dimensions; a fix proposes
the next profile that passes.

## Main definitions

* `Profiles.Section`: the dimensions and section properties of a profile, in mm.
* `Profiles.ipe`, `Profiles.hea`, `Profiles.heb`: the catalogs, smallest first.
* `Profiles.find?`: a profile of any series, by its name.

## Source

EN 10365 dimensions as listed on
https://eurocodeapplied.com/design/en1993/ipe-hea-heb-hem-design-properties (read
2026-12-09), copied without change and converted to mm only (`× 10⁶ mm⁴` and `× 10³ mm³`
multiplied out). HEA and HEB: the same page with "Profile type" HEA or HEB. The catalogs are
`secondary`: still to be checked against EN 10365.

## Tags

steel profile, IPE, HEA, HEB, I-beam, EN 10365, section properties, catalog

## Summary

- Contents: steel beams: IPE 80–600, HEA and HEB 100–1000 (catalogs)
- Results: catalog data; secondary source, to be checked

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib.Profiles

end Englib.Profiles
