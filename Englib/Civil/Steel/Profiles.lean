/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- The HEA rows of the source table, as printed there: `h b tw tf r mass A Iy Wel,y Wpl,y Iz`
(`Iy`, `Iz` in `× 10⁶ mm⁴`; `Wel,y`, `Wpl,y` in `× 10³ mm³`). -/
def heaRows : List (String × String) := [
  ("HEA 100", "96 100 5.0 8.0 12 16.7 2124 3.492 72.76 83.01 1.338"),
  ("HEA 120", "114 120 5.0 8.0 12 19.9 2534 6.062 106.3 119.5 2.309"),
  ("HEA 140", "133 140 5.5 8.5 12 24.7 3142 10.33 155.4 173.5 3.893"),
  ("HEA 160", "152 160 6.0 9.0 15 30.4 3877 16.73 220.1 245.1 6.156"),
  ("HEA 180", "171 180 6.0 9.5 15 35.5 4525 25.10 293.6 324.9 9.246"),
  ("HEA 200", "190 200 6.5 10.0 18 42.3 5383 36.92 388.6 429.5 13.36"),
  ("HEA 220", "210 220 7.0 11.0 18 50.5 6434 54.10 515.2 568.5 19.55"),
  ("HEA 240", "230 240 7.5 12.0 21 60.3 7684 77.63 675.1 744.6 27.69"),
  ("HEA 260", "250 260 7.5 12.5 24 68.2 8682 104.5 836.4 919.8 36.68"),
  ("HEA 280", "270 280 8.0 13.0 24 76.4 9726 136.7 1013 1112 47.63"),
  ("HEA 300", "290 300 8.5 14.0 27 88.3 11253 182.6 1260 1383 63.10"),
  ("HEA 320", "310 300 9.0 15.5 27 97.6 12437 229.3 1479 1628 69.85"),
  ("HEA 340", "330 300 9.5 16.5 27 104.8 13347 276.9 1678 1850 74.36"),
  ("HEA 360", "350 300 10.0 17.5 27 112.1 14276 330.9 1891 2088 78.87"),
  ("HEA 400", "390 300 11.0 19.0 27 124.8 15898 450.7 2311 2562 85.64"),
  ("HEA 450", "440 300 11.5 21.0 27 139.8 17803 637.2 2896 3216 94.65"),
  ("HEA 500", "490 300 12.0 23.0 27 155.1 19754 869.7 3550 3949 103.7"),
  ("HEA 550", "540 300 12.5 24.0 27 166.2 21176 1119 4146 4622 108.2"),
  ("HEA 600", "590 300 13.0 25.0 27 177.8 22646 1412 4787 5350 112.7"),
  ("HEA 650", "640 300 13.5 26.0 27 189.7 24164 1752 5474 6136 117.2"),
  ("HEA 700", "690 300 14.5 27.0 27 204.5 26048 2153 6241 7032 121.8"),
  ("HEA 800", "790 300 15.0 28.0 30 224.4 28583 3034 7682 8699 126.4"),
  ("HEA 900", "890 300 16.0 30.0 30 251.6 32053 4221 9485 10810 135.5"),
  ("HEA 1000", "990 300 16.5 31.0 30 272.3 34685 5538 11190 12820 140.0")]

/-- The HEB rows of the source table, as printed there: `h b tw tf r mass A Iy Wel,y Wpl,y Iz`
(`Iy`, `Iz` in `× 10⁶ mm⁴`; `Wel,y`, `Wpl,y` in `× 10³ mm³`). -/
def hebRows : List (String × String) := [
  ("HEB 100", "100 100 6.0 10.0 12 20.4 2604 4.495 89.91 104.2 1.673"),
  ("HEB 120", "120 120 6.5 11.0 12 26.7 3401 8.644 144.1 165.2 3.175"),
  ("HEB 140", "140 140 7.0 12.0 12 33.7 4296 15.09 215.6 245.4 5.497"),
  ("HEB 160", "160 160 8.0 13.0 15 42.6 5425 24.92 311.5 354.0 8.892"),
  ("HEB 180", "180 180 8.5 14.0 15 51.2 6525 38.31 425.7 481.4 13.63"),
  ("HEB 200", "200 200 9.0 15.0 18 61.3 7808 56.96 569.6 642.5 20.03"),
  ("HEB 220", "220 220 9.5 16.0 18 71.5 9104 80.91 735.5 827.0 28.43"),
  ("HEB 240", "240 240 10.0 17.0 21 83.2 10599 112.6 938.3 1053 39.23"),
  ("HEB 260", "260 260 10.0 17.5 24 93.0 11844 149.2 1148 1283 51.35"),
  ("HEB 280", "280 280 10.5 18.0 24 103.1 13136 192.7 1376 1534 65.95"),
  ("HEB 300", "300 300 11.0 19.0 27 117.0 14908 251.7 1678 1869 85.63"),
  ("HEB 320", "320 300 11.5 20.5 27 126.7 16134 308.2 1926 2149 92.39"),
  ("HEB 340", "340 300 12.0 21.5 27 134.2 17090 366.6 2156 2408 96.90"),
  ("HEB 360", "360 300 12.5 22.5 27 141.8 18063 431.9 2400 2683 101.4"),
  ("HEB 400", "400 300 13.5 24.0 27 155.3 19778 576.8 2884 3232 108.2"),
  ("HEB 450", "450 300 14.0 26.0 27 171.1 21798 798.9 3551 3982 117.2"),
  ("HEB 500", "500 300 14.5 28.0 27 187.3 23864 1072 4287 4815 126.2"),
  ("HEB 550", "550 300 15.0 29.0 27 199.4 25406 1367 4971 5591 130.8"),
  ("HEB 600", "600 300 15.5 30.0 27 211.9 26996 1710 5701 6425 135.3"),
  ("HEB 650", "650 300 16.0 31.0 27 224.8 28634 2106 6480 7320 139.8"),
  ("HEB 700", "700 300 17.0 32.0 27 240.5 30638 2569 7340 8327 144.4"),
  ("HEB 800", "800 300 17.5 33.0 30 262.3 33418 3591 8977 10230 149.0"),
  ("HEB 900", "900 300 18.5 35.0 30 291.5 37128 4941 10980 12580 158.2"),
  ("HEB 1000", "1000 300 19.0 36.0 30 314.0 40005 6447 12890 14860 162.8")]

/-- The source of the three catalogs. -/
def profileSource : CatalogSource :=
  .secondary "https://eurocodeapplied.com/design/en1993/ipe-hea-heb-hem-design-properties"

/-- A catalog of one series of EN 10365 profiles, from its rows. -/
def seriesCatalog (series : String) (rows : List (String × String)) : Catalog Section where
  ref :=
    { rule := { issuer := "CEN", identifier := "EN 10365", edition := "2017",
                clause := series, jurisdiction := .none, force := .standard }
      name := series
      version := 1
      source := profileSource }
  items := rows.map fun (n, v) => (n, ofRow v)

/-- **The catalog of HEA profiles** (wide flange, light), smallest first. -/
def hea : Catalog Section := seriesCatalog "HEA" heaRows

/-- **The catalog of HEB profiles** (wide flange, medium), smallest first. -/
def heb : Catalog Section := seriesCatalog "HEB" hebRows

/-- **The catalog of IPE profiles** (narrow flange), smallest first. -/
def ipe : Catalog Section := seriesCatalog "IPE" ipeRows

/-- The series, each with the prefix of its names (`"IPE "`). -/
def allSeries : List (String × Catalog Section) := [("IPE ", ipe), ("HEA ", hea), ("HEB ", heb)]

/-- The series a profile name belongs to, such as `ipe` for `"IPE 240"`. -/
def seriesOf? (name : String) : Option (Catalog Section) :=
  (allSeries.find? fun (pre, _) => name.startsWith pre).map (·.2)

/-- A profile of any series, by its name. -/
def find? (name : String) : Option Section := (seriesOf? name).bind (·.find? name)

/-- The names of all profiles. -/
def names : List String := allSeries.flatMap fun (_, c) => c.names

end Englib.Profiles
