/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Country.Defs
/-!
# Countries and jurisdictions

## Main definitions

* `iso3166Alpha2`: the two-letter country codes of ISO 3166-1.
* `Country`: a code of that list; `Country.parse?` reads one.
* `Jurisdiction`: where a text has legal force.

## Main statements

* `Country.parse?_code`: reading the code of a country gives that country.

## Implementation notes

The country is data, a parameter of rules and certificates: a regulation of
another country is another value, not another type. Codes come from
`iso3166.tab` of the IANA time zone database (public domain), read on
2 December 2026. ISO 3166 changes: a code may be added or withdrawn. Only Lean
core (`Init`) is imported.

## Tags

country, ISO 3166, jurisdiction

## Summary

- Listed as: `Core.Country` (Lean core only)
- Contents: ISO 3166-1 country codes, jurisdictions
- Results: reading a code gives its country
-/

@[expose] public section

namespace Englib

/-- Reading the code of a country gives that country. -/
theorem Country.parse?_code (c : Country) : Country.parse? c.code = some c := by
  unfold Country.parse?
  rw [dite_eq_left c.valid]

end Englib
