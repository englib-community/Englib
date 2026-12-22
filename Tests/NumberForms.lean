/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic

/-!
# Tests: the three forms of an exact rational in a certificate

`{"num": n, "den": d}`, `"n/d"` and a JSON number, read exactly. Checked when `Tests` is built
(`lake build Tests` or `lake test`).
-/

open Englib.Run Englib.Cert

namespace Englib.Tests

/-- The rational a JSON text gives, if any. -/
def ratOf (s : String) : Option Rat :=
  ((Json.parse s).bind fun j => fromJson? (α := RatLit) j).toOption.map RatLit.toRat

/- A decimal is read exactly as written. -/
#guard ratOf "0.1" == some (1 / 10)
#guard ratOf "-2.5e3" == some (-2500)
#guard ratOf "1.25E-2" == some (1 / 80)
#guard ratOf "7" == some 7
/- The double closest to 0.1, written in full, is a different (exact) number. -/
#guard ratOf "0.1000000000000000055511151231257827021181583404541015625" ==
  some (3602879701896397 / 36028797018963968)
/- Strings `"n/d"` and `"n"`. -/
#guard ratOf "\"3/4\"" == some (3 / 4)
#guard ratOf "\"-7/12\"" == some (-7 / 12)
#guard ratOf "\"5\"" == some 5
#guard ratOf "\"6/8\"" == some (3 / 4)
/- The object form, as before. -/
#guard ratOf "{\"num\": -3, \"den\": 4}" == some (-3 / 4)
/- Refused: other strings, a sign after the slash, too many decimals, other values. -/
#guard ratOf "\"3/-4\"" == none
#guard ratOf "\"0.5\"" == none
#guard ratOf "\" 3/4\"" == none
#guard ratOf "\"1/2/3\"" == none
#guard ratOf "\"\"" == none
#guard ratOf "1e-100001" == none
#guard (ratOf "1e-100000").isSome
#guard ratOf "true" == none
#guard ratOf "{\"num\": 1}" == none
/- A zero denominator is read, and refused later by each checker, as before. -/
#guard (Json.parse "\"1/0\"" |>.bind fun j => fromJson? (α := RatLit) j).toOption ==
  some ⟨1, 0⟩

end Englib.Tests
