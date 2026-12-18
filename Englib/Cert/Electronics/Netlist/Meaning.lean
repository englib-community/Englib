/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Netlist
public import Englib.Electronics.Netlist
public import Std.Data.HashMap.Basic

/-!
# Logic-schematic certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.determined`.
* `Cert.fanout_le`.
* `Cert.table_holds`.
* `Cert.complete_holds`.
* `Cert.setup_met`.
* `Cert.outputs_in_time`.
* `Cert.hold_met`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **The inputs and the state fix every net** (no combinational loop). -/
theorem determined {x st w w' : ℕ → Bool} (hw : V.C.Consistent x st w)
    (hw' : V.C.Consistent x st w') : ∀ i < V.C.size, w i = w' i :=
  Netlist.Circuit.determined V.ordered hw hw'

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **Every net feeds at most the fan-out limit.** -/
theorem fanout_le {m : ℕ} (hm : V.maxFanout = some m) {i : ℕ} (hi : i < V.C.size) :
    V.C.fanout i ≤ m :=
  Netlist.Circuit.fanout_le (V.fan m hm) hi

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **Each row of the table holds** for every value on the nets that obeys every gate. -/
theorem table_holds {r : Netlist.Circuit.Row} (hr : r ∈ V.rows) {w : ℕ → Bool}
    (hw : V.C.Consistent (r.x.getD · false) (r.st.getD · false) w) :
    V.C.outs.map w = r.out ∧ V.C.ffD.map w = r.next :=
  Netlist.Circuit.table_holds V.table hr hw

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **A complete table holds for every input**: when `complete`, for any inputs and state of
the right lengths, the table has their row, and the schematic gives that row's outputs and next
state. -/
theorem complete_holds (hc : V.complete = true) {x st : List Bool} (hx : x.length = V.C.nIn)
    (hs : st.length = V.C.nFF) :
    ∃ r ∈ V.rows, r.x = x ∧ r.st = st ∧ ∀ w : ℕ → Bool,
      V.C.Consistent (x.getD · false) (st.getD · false) w →
        V.C.outs.map w = r.out ∧ V.C.ffD.map w = r.next :=
  Netlist.Circuit.complete_holds V.table (V.hcomplete hc) hx hs

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **Set-up time met**: with timing data, for any settling times within the data, every
flip-flop input has settled `setup` before the next clock edge. -/
theorem setup_met {t : VerifiedTiming V.C} (_ht : V.timing = some t) {T : ℕ → ℚ}
    (hT : V.C.Settles t.D T) : ∀ j ∈ V.C.ffD, T j + t.setup ≤ t.period :=
  Netlist.Circuit.setup_met V.ordered t.arrival t.setupOk hT

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **Outputs in time**: with timing data and a required time, every output has settled by
then. -/
theorem outputs_in_time {t : VerifiedTiming V.C} (_ht : V.timing = some t) {q : ℚ}
    (hq : t.required = some q) {T : ℕ → ℚ} (hT : V.C.Settles t.D T) :
    ∀ j ∈ V.C.outs, T j ≤ q :=
  Netlist.Circuit.outputs_in_time V.ordered t.arrival (t.outOk q hq) hT

end Englib.Cert.VerifiedLogicSchematic

namespace Englib.Cert.VerifiedLogicSchematic


variable (V : VerifiedLogicSchematic)

/-- **Hold time met**: with hold data, for any change times the shortest delays allow, no
flip-flop input changes within the hold time after the clock edge. -/
theorem hold_met {t : VerifiedTiming V.C} (_ht : V.timing = some t) {hd : VerifiedHold V.C}
    (_hh : t.holdCheck = some hd) {E : ℕ → ℚ} (hE : V.C.ChangesAfter hd.D E) :
    ∀ j ∈ V.C.ffD, hd.hold ≤ E j :=
  Netlist.Circuit.hold_met V.ordered hd.earlyOk hd.holdOk hE

end Englib.Cert.VerifiedLogicSchematic
