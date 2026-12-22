/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: the quick look at the top level of a certificate (`scanTop`)

Checked when `Tests` is built (`lake build Tests` or `lake test`).
-/

open Englib.Run

namespace Englib.Tests

/- The quick look: the kind and the field names; `none` on what it does not read simply. -/
#guard scanTop "{\"kind\": \"evacuation\", \"a\": [1, {\"b\": \"}\"}], \"c\": null}" ==
  some (some "evacuation", #["kind", "a", "c"])
#guard scanTop "{\"a\": 1}" == some (none, #["a"])
#guard scanTop "{\"kind\": \"e\\u0076\"}" == none
#guard scanTop "[1]" == none
#guard scanTop "{\"a\": 1} x" == none

end Englib.Tests
