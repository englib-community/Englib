/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Catalog
import Mathlib.Data.Rat.Defs

/-!
# Steel profiles: the IPE beams

Steel beams are bought in standard shapes. The European I-beams *IPE* go from IPE 80 (80 mm
high) to IPE 600. A design names the profile ("IPE 240"), not its dimensions; a fix proposes
the next profile that passes.

## Main definitions

* `Profiles.Section`: the dimensions and section properties of a profile, in mm.
* `Profiles.ipe`: the catalog of IPE profiles, smallest first.

## Source

EN 10365 dimensions as listed on
https://eurocodeapplied.com/design/en1993/ipe-hea-heb-hem-design-properties (read
2026-12-09), copied without change and converted to mm only (`× 10⁶ mm⁴` and `× 10³ mm³`
multiplied out). The catalog is `secondary`: still to be checked against EN 10365. HEA and HEB
profiles are not yet included.

## Tags

steel profile, IPE, I-beam, EN 10365, section properties, catalog
-/

namespace Englib.Profiles

/-- Dimensions and section properties of a steel profile (mm, kg/m). -/
structure Section where
  /-- Height `h` (mm). -/
  h : ℚ
  /-- Flange width `b` (mm). -/
  b : ℚ
  /-- Web thickness `tw` (mm). -/
  tw : ℚ
  /-- Flange thickness `tf` (mm). -/
  tf : ℚ
  /-- Root radius `r` (mm). -/
  r : ℚ
  /-- Mass per metre (kg/m). -/
  mass : ℚ
  /-- Area `A` (mm²). -/
  area : ℚ
  /-- Second moment of area about the strong axis `Iy` (mm⁴). -/
  iy : ℚ
  /-- Elastic section modulus about the strong axis `Wel,y` (mm³). -/
  welY : ℚ
  /-- Plastic section modulus about the strong axis `Wpl,y` (mm³). -/
  wplY : ℚ
  /-- Second moment of area about the weak axis `Iz` (mm⁴). -/
  iz : ℚ
  deriving DecidableEq, Repr

/-- A decimal written as text (such as `"0.08489"`) as an exact fraction. -/
def decimal (s : String) : ℚ :=
  match s.splitOn "." with
  | [w] => (w.toNat?.getD 0 : ℚ)
  | [w, f] => (w.toNat?.getD 0 : ℚ) + (f.toNat?.getD 0 : ℚ) / 10 ^ f.length
  | _ => 0

/-- The IPE rows as the source writes them: h, b, tw, tf, r (mm), mass (kg/m), A (mm²),
Iy (× 10⁶ mm⁴), Wel,y (× 10³ mm³), Wpl,y (× 10³ mm³), Iz (× 10⁶ mm⁴). -/
def ipeRows : List (String × String) := [
  ("IPE 80", "80 46 3.8 5.2 5 6.00 764 0.8014 20.03 23.22 0.08489"),
  ("IPE 100", "100 55 4.1 5.7 7 8.10 1032 1.710 34.20 39.41 0.1592"),
  ("IPE 120", "120 64 4.4 6.3 7 10.4 1321 3.178 52.96 60.73 0.2767"),
  ("IPE 140", "140 73 4.7 6.9 7 12.9 1643 5.412 77.32 88.34 0.4492"),
  ("IPE 160", "160 82 5.0 7.4 9 15.8 2009 8.693 108.7 123.9 0.6831"),
  ("IPE 180", "180 91 5.3 8.0 9 18.8 2395 13.17 146.3 166.4 1.009"),
  ("IPE 200", "200 100 5.6 8.5 12 22.4 2848 19.43 194.3 220.6 1.424"),
  ("IPE 220", "220 110 5.9 9.2 12 26.2 3337 27.72 252.0 285.4 2.049"),
  ("IPE 240", "240 120 6.2 9.8 15 30.7 3912 38.92 324.3 366.6 2.836"),
  ("IPE 270", "270 135 6.6 10.2 15 36.1 4595 57.90 428.9 484.0 4.199"),
  ("IPE 300", "300 150 7.1 10.7 15 42.2 5381 83.56 557.1 628.4 6.038"),
  ("IPE 330", "330 160 7.5 11.5 18 49.1 6261 117.7 713.1 804.3 7.881"),
  ("IPE 360", "360 170 8.0 12.7 18 57.1 7273 162.7 903.6 1019 10.43"),
  ("IPE 400", "400 180 8.6 13.5 21 66.3 8446 231.3 1156 1307 13.18"),
  ("IPE 450", "450 190 9.4 14.6 21 77.6 9882 337.4 1500 1702 16.76"),
  ("IPE 500", "500 200 10.2 16.0 21 90.7 11552 482.0 1928 2194 21.42"),
  ("IPE 550", "550 210 11.1 17.2 24 105.5 13442 671.2 2441 2787 26.68"),
  ("IPE 600", "600 220 12.0 19.0 24 122.4 15598 920.8 3069 3512 33.87")]

/-- A row (numbers separated by spaces) as a section, in mm. -/
def ofRow (row : String) : Section :=
  let v := row.splitOn " "
  let x (i : ℕ) := decimal (v.getD i "0")
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7 * 10 ^ 6, x 8 * 10 ^ 3, x 9 * 10 ^ 3, x 10 * 10 ^ 6⟩

/-- **The catalog of IPE profiles**, smallest first. -/
def ipe : Catalog Section where
  ref :=
    { rule := { issuer := "CEN", identifier := "EN 10365", edition := "2017",
                clause := "IPE", jurisdiction := .none, force := .standard }
      name := "IPE"
      version := 1
      source := .secondary
        "https://eurocodeapplied.com/design/en1993/ipe-hea-heb-hem-design-properties" }
  items := ipeRows.map fun (n, v) => (n, ofRow v)

end Englib.Profiles
