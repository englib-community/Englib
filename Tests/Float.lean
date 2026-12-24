/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Float.Defs

/-!
# Tests: rounding to nearest in `binary64`

`Englib.Float.Binary.round` against a conforming implementation of IEEE 754: each expected value
is `Fraction(float(x))` in Python (a correctly rounded conversion of the exact fraction `x` to a
double), and `none` where Python's conversion overflows. The cases: decimals with no binary
form, a tie between two doubles, the smallest subnormal number and values around it (ties to
zero and to even), the largest double and the first value that overflows, and 40 fractions at
random exponents (seed 1), each written `a / b · 2^e` across the whole range.
-/

open Englib.Float

/-- `x` rounds to `r` in `binary64`. -/
def rounds64 (x : Rat) (r : Option Rat) : Bool := Binary.binary64.round x == r

#guard rounds64 (1 / 10 * pow2 (0)) (some (3602879701896397 * pow2 (-55)))
#guard rounds64 (1 / 3 * pow2 (0)) (some (6004799503160661 * pow2 (-54)))
#guard rounds64 (-2 / 3 * pow2 (0)) (some (-6004799503160661 * pow2 (-53)))
#guard rounds64 (1 / 1 * pow2 (-1074)) (some (1 * pow2 (-1074)))
#guard rounds64 (1 / 1 * pow2 (-1075)) (some (0 * pow2 (0)))
#guard rounds64 (3 / 1 * pow2 (-1076)) (some (1 * pow2 (-1074)))
#guard rounds64 (3 / 1 * pow2 (-1075)) (some (1 * pow2 (-1073)))
#guard rounds64 (9007199254740991 / 1 * pow2 (-1075)) (some (1 * pow2 (-1022)))
#guard rounds64 (36028797018963965 / 1 * pow2 (969)) (some (9007199254740991 * pow2 (971)))
#guard rounds64 (18014398509481983 / 1 * pow2 (970)) none
#guard rounds64 (17 / 10 * pow2 (1023)) (some (7656119366529843 * pow2 (971)))
#guard rounds64 (123456789123456789 / 1 * pow2 (0)) (some (7716049320216049 * pow2 (4)))
#guard rounds64 (-7 / 1 * pow2 (-1080)) (some (0 * pow2 (0)))
#guard rounds64 (5 / 1 * pow2 (-1076)) (some (1 * pow2 (-1074)))
#guard rounds64 (9007199254740993 / 1 * pow2 (0)) (some (1 * pow2 (53)))
#guard rounds64 (9007199254740995 / 1 * pow2 (0)) (some (2251799813685249 * pow2 (2)))
#guard rounds64 (281730487366133 / 1000000000000 * pow2 (-842))
  (some (4956255148129003 * pow2 (-886)))
#guard rounds64 (-734471141346244 / 10000000 * pow2 (741)) (some (-4928952393652987 * pow2 (715)))
#guard rounds64 (467257345871969 / 1000000 * pow2 (-241)) (some (1959819354820183 * pow2 (-263)))
#guard rounds64 (98554253192844 / 1 * pow2 (496)) (some (24638563298211 * pow2 (498)))
#guard rounds64 (367828683412102 / 1000000000000 * pow2 (-1092)) (some (0 * pow2 (0)))
#guard rounds64 (2925096835672 / 10000 * pow2 (-163)) (some (4907498143298565 * pow2 (-187)))
#guard rounds64 (-931120246124141 / 1 * pow2 (-996)) (some (-931120246124141 * pow2 (-996)))
#guard rounds64 (219155026552797 / 1 * pow2 (461)) (some (219155026552797 * pow2 (461)))
#guard rounds64 (-512260565440519 / 1000000 * pow2 (-982)) (some (-4297153077338861 * pow2 (-1005)))
#guard rounds64 (-500793685034820 / 1000000000000 * pow2 (693))
  (some (-4405027838500611 * pow2 (650)))
#guard rounds64 (116472192352239 / 100000000 * pow2 (-146)) (some (2501221285231439 * pow2 (-177)))
#guard rounds64 (-480135673720192 / 10000000000 * pow2 (-204))
  (some (-1649733613016921 * pow2 (-239)))
#guard rounds64 (34935767759002 / 10000 * pow2 (-1012)) (some (457910095170791 * pow2 (-1029)))
#guard rounds64 (886059366106298 / 100000000 * pow2 (-691)) (some (4756994999676301 * pow2 (-720)))
#guard rounds64 (417176797384071 / 100000000000 * pow2 (114)) (some (573363424452673 * pow2 (77)))
#guard rounds64 (673414267020528 / 100000 * pow2 (951)) (some (1765315096138293 * pow2 (933)))
#guard rounds64 (143279157458009 / 10000000000 * pow2 (-323)) (some (984606872768933 * pow2 (-359)))
#guard rounds64 (-360130174316771 / 1000000000 * pow2 (945)) (some (-3093494641986621 * pow2 (912)))
#guard rounds64 (-114246724368443 / 1000000000 * pow2 (-959))
  (some (-7850975117401423 * pow2 (-995)))
#guard rounds64 (-453398924515396 / 100000000000 * pow2 (555))
  (some (-1246293473814527 * pow2 (517)))
#guard rounds64 (496870896565109 / 100 * pow2 (403)) (some (1271989495206679 * pow2 (395)))
#guard rounds64 (987734696497999 / 100000000000 * pow2 (434)) (some (5430128919786741 * pow2 (395)))
#guard rounds64 (-11547265188487 / 10000000000 * pow2 (982)) (some (-158704404296931 * pow2 (945)))
#guard rounds64 (752896876143125 / 100 * pow2 (510)) (some (30115875045725 * pow2 (508)))
#guard rounds64 (102691494957784 / 100000000000 * pow2 (-979))
  (some (4516419711191359 * pow2 (-1021)))
#guard rounds64 (-902077024903832 / 10000 * pow2 (512)) (some (-5911851990409753 * pow2 (496)))
#guard rounds64 (-616405101345064 / 100 * pow2 (957)) (some (-6311988237773455 * pow2 (947)))
#guard rounds64 (735063761203789 / 1000 * pow2 (-150)) (some (6021642331781439 * pow2 (-163)))
#guard rounds64 (156911307840163 / 100000 * pow2 (347)) (some (3290668630596135 * pow2 (326)))
#guard rounds64 (484419163455467 / 100000000 * pow2 (-1077)) (some (151381 * pow2 (-1072)))
#guard rounds64 (764636206136263 / 100000000000 * pow2 (999)) (some (2101815999163369 * pow2 (961)))
#guard rounds64 (-708956655891736 / 100000000 * pow2 (-259))
  (some (-3806182064170665 * pow2 (-288)))
#guard rounds64 (83341316954298 / 100000 * pow2 (-282)) (some (3495588190666799 * pow2 (-304)))
#guard rounds64 (136529697555188 / 1000000 * pow2 (886)) (some (2290588226298061 * pow2 (862)))
#guard rounds64 (-196579924292097 / 1000000 * pow2 (317)) (some (-6596127702224317 * pow2 (292)))
#guard rounds64 (212542288911272 / 100000000 * pow2 (256)) (some (4564310899454483 * pow2 (225)))
#guard rounds64 (350752002448323 / 1 * pow2 (-160)) (some (350752002448323 * pow2 (-160)))
#guard rounds64 (-600956154597857 / 100000000 * pow2 (-360))
  (some (-3226358787909645 * pow2 (-389)))
#guard rounds64 (-793730497604693 / 1000000000000 * pow2 (-55))
  (some (-1745431822873581 * pow2 (-96)))
#guard rounds64 (895437926612438 / 10000000000 * pow2 (-812))
  (some (6153402576637551 * pow2 (-848)))

-- the directed roundings (`Binary.roundDirRaw`), against the neighbours of `0.1` in binary64
-- (Python's `math.nextafter`)
#guard Binary.binary64.roundDirRaw .towardZero (1 / 10) = 7205759403792793 / 72057594037927936
#guard Binary.binary64.roundDirRaw .towardNegative (1 / 10) =
  7205759403792793 / 72057594037927936
#guard Binary.binary64.roundDirRaw .towardPositive (1 / 10) =
  3602879701896397 / 36028797018963968
#guard Binary.binary64.roundDirRaw .towardZero (-1 / 10) =
  -7205759403792793 / 72057594037927936
#guard Binary.binary64.roundDirRaw .towardNegative (-1 / 10) =
  -3602879701896397 / 36028797018963968
#guard Binary.binary64.roundDirRaw .tiesToEven (1 / 10) = Binary.binary64.roundRaw (1 / 10)
-- below the smallest subnormal number `2^(−1074)`: up gives it, down and toward zero give `0`
#guard Binary.binary64.roundDirRaw .towardPositive (pow2 (-1100)) = pow2 (-1074)
#guard Binary.binary64.roundDirRaw .towardNegative (pow2 (-1100)) = 0
#guard Binary.binary64.roundDirRaw .towardZero (-pow2 (-1100)) = 0
-- exact numbers are kept in every direction
#guard [Dir.tiesToEven, .towardPositive, .towardNegative, .towardZero].all fun d =>
  Binary.binary64.roundDirRaw d (3 / 4) = 3 / 4

-- double rounding (x87 registers, then a store to binary64): `1 + 2^(−53) + 2^(−80)` rounds in
-- `binary64Extended` to the tie `1 + 2^(−53)`, then to the even `1`; rounded once, to
-- `1 + 2^(−52)`. Twice rounded, it is not within the model of binary64, but within `Fmt.twice`.
#guard Binary.binary64.roundRaw (Binary.binary64Extended.roundRaw (1 + pow2 (-53) + pow2 (-80)))
  = 1
#guard Binary.binary64.roundRaw (1 + pow2 (-53) + pow2 (-80)) = 1 + pow2 (-52)
#guard ¬ (qabs (1 - (1 + pow2 (-53) + pow2 (-80))) ≤
  Fmt.binary64.u * qabs (1 + pow2 (-53) + pow2 (-80)) + Fmt.binary64.eta)
#guard qabs (1 - (1 + pow2 (-53) + pow2 (-80))) ≤
  (Binary.binary64Extended.fmt.twice Fmt.binary64).u * qabs (1 + pow2 (-53) + pow2 (-80)) +
    (Binary.binary64Extended.fmt.twice Fmt.binary64).eta
-- flushing to zero: `10^(−40)` is subnormal in binary32 (least normal `2^(−126)`); flushed to
-- `0`, it is not within the model that keeps subnormal numbers, but within `Fmt.flush`
#guard (1 : Rat) / 10 ^ 40 < Binary.binary32.minNormal
#guard ¬ ((1 : Rat) / 10 ^ 40 ≤ Fmt.binary32.u / 10 ^ 40 + Fmt.binary32.eta)
#guard (1 : Rat) / 10 ^ 40 ≤
  (Fmt.binary32.flush Binary.binary32.minNormal).u / 10 ^ 40 +
    (Fmt.binary32.flush Binary.binary32.minNormal).eta
-- the formats of a name
#guard Binary.ofName "binary128" = some ⟨113, 16383⟩
#guard Binary.ofName "binary64Extended" = some ⟨64, 16383⟩
#guard Binary.binary32.minNormal = pow2 (-126)
-- the binary interchange encodings (IEEE 754-2019, clause 3.4); expected values from Python's
-- `Fraction(struct.unpack(...))`
#guard (Binary.binary16.width, Binary.binary32.width, Binary.binary64.width) = (16, 32, 64)
#guard Binary.binary64.decode 0x3FB999999999999A = some (3602879701896397 / 36028797018963968)
#guard Binary.binary64.decode 1 = some (pow2 (-1074))
#guard Binary.binary64.decode 0x7FEFFFFFFFFFFFFF = some Binary.binary64.maxFinite
#guard Binary.binary32.decode 0xC0490FDB = some (-13176795 / 4194304)
#guard Binary.binary32.decode 0x80000000 = some 0
#guard Binary.binary16.decode 0x3C00 = some 1
#guard Binary.binary16.decode 0x7BFF = some 65504
#guard Binary.binary16.decode 0x7C00 = none
#guard Binary.binary16.decode 0xFE00 = none
-- bfloat16 and the 8-bit formats of the OCP 8-bit Floating Point Specification (OFP8),
-- Revision 1.0, Table 2: largest, least normal and least subnormal numbers, NaN and infinity
#guard Binary.bfloat16.decode 0x3F80 = some 1
#guard Binary.bfloat16.decode 0x7F7F = some Binary.bfloat16.maxFinite
#guard Binary.bfloat16.decode 0x7F80 = none
#guard Binary.e5m2.decode 0x7B = some 57344
#guard Binary.e5m2.decode 0x04 = some (pow2 (-14))
#guard Binary.e5m2.decode 0x01 = some (pow2 (-16))
#guard Binary.e5m2.decode 0x7C = none
#guard Binary.decodeE4M3 0x7E = some 448
#guard Binary.decodeE4M3 0xFE = some (-448)
#guard Binary.decodeE4M3 0x7F = none
#guard Binary.decodeE4M3 0x08 = some (pow2 (-6))
#guard Binary.decodeE4M3 0x07 = some (7 * pow2 (-9))
#guard Binary.decodeE4M3 0x01 = some (pow2 (-9))
#guard Binary.decodeE4M3 0x78 = some 256
#guard (Fmt.ofName "e4m3").map (fun F => (F.u, F.eta, F.max)) = some (1 / 16, 1 / 1024, 448)
#guard Fmt.e4m3.max = 448
#guard (Fmt.ofName "bfloat16").map (·.max) = some Binary.bfloat16.maxFinite
