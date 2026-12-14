/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Manufacturing (casting riser, order cost, OEE, box stack)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Riser: moduli 0.025 and 1/30; 1.2 × 0.025 = 0.03. -/
#guard decide (Cert.CastingRiserCheck (1 / 100) (4 / 10) (4 / 1000) (12 / 100) (12 / 10))
#guard !decide (Cert.CastingRiserCheck (1 / 100) (4 / 10) (4 / 1000) (15 / 100) (12 / 10))

/- Order: 12000 × 50 / 800 + 2 × 800 / 2 = 1550. -/
#guard Inventory.cost (12000 : ℚ) 50 2 800 = 1550
#guard decide (Cert.OrderCostCheck 12000 50 2 800 1550)
#guard !decide (Cert.OrderCostCheck 12000 50 2 800 1549)

/- OEE: 0.9 × 0.95 × 0.99 = 0.84645. -/
#guard decide (Cert.EffectivenessCheck (9 / 10) (95 / 100) (99 / 100) (84645 / 100000))
#guard !decide (Cert.EffectivenessCheck (9 / 10) (95 / 100) (99 / 100) (84646 / 100000))

/- Stack: 5 × 5 × 150 = 3750 ≤ 4000; 7 boxes: 4500. -/
#guard decide (Cert.BoxStackCheck 6 150 4000 5)
#guard !decide (Cert.BoxStackCheck 7 150 4000 5)

end Englib.Tests
