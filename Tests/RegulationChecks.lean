/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: transcribed regulations (air quality, drinking water, occupational noise)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Air: PM10 daily limit of the 2026 table, 50 µg/m³ with 35 exceedances allowed. -/
#guard AirQuality.exceedances 50 [60, 50, 30, 51] = 2
#guard (AirQuality.find? .europeanUnion "eu-2024-2881-2026").any fun R =>
  decide (R.Check ⟨.pm10, .day, List.replicate 35 60 ++ [30]⟩)
#guard (AirQuality.find? .europeanUnion "eu-2024-2881-2026").any fun R =>
  !decide (R.Check ⟨.pm10, .day, List.replicate 36 60⟩)
/- NO2 yearly: 25 µg/m³ is within the 2026 value (40), not the 2030 one (20). -/
#guard (AirQuality.find? .europeanUnion "eu-2024-2881-2026").any fun R =>
  decide (R.Check ⟨.no2, .year, [25]⟩)
#guard (AirQuality.find? .europeanUnion "eu-2024-2881-2030").any fun R =>
  !decide (R.Check ⟨.no2, .year, [25]⟩)

/- Water: the combined nitrate and nitrite condition, and lead before and after 2036. -/
#guard (DrinkingWater.find? .europeanUnion "eu-2020-2184").any fun R =>
  decide (R.Check ⟨20261214, false, [(.nitrate, 40), (.nitrite, 1 / 5), (.lead, 8 / 1000)]⟩)
#guard (DrinkingWater.find? .europeanUnion "eu-2020-2184").any fun R =>
  !decide (R.Check ⟨20261214, false, [(.nitrate, 45), (.nitrite, 2 / 5)]⟩)
#guard (DrinkingWater.find? .europeanUnion "eu-2020-2184").any fun R =>
  !decide (R.Check ⟨20360201, false, [(.lead, 8 / 1000)]⟩)
/- Nitrite of 0.2 mg/L is fine at the tap, not ex water treatment works (0.10). -/
#guard (DrinkingWater.find? .europeanUnion "eu-2020-2184").any fun R =>
  !decide (R.Check ⟨20261214, true, [(.nitrite, 1 / 5)]⟩)

/- Noise: 4 h at 90 dBA and 2 h at 95 dBA is a dose of exactly 1. -/
#guard (NoiseExposure.find? .unitedStates "29-cfr-1910-95").any fun R =>
  R.dose [⟨90, 4⟩, ⟨95, 2⟩] = 1 && decide (R.Check [⟨90, 4⟩, ⟨95, 2⟩])
/- 96 dBA is read at the 97 dBA row: 4/8 + 2/3 > 1. -/
#guard (NoiseExposure.find? .unitedStates "29-cfr-1910-95").any fun R =>
  !decide (R.Check [⟨90, 4⟩, ⟨96, 2⟩])
/- Below 80 dBA nothing is counted; 85 dBA counts at the 90 dBA time; 118 dBA is refused. -/
#guard (NoiseExposure.find? .unitedStates "29-cfr-1910-95").any fun R =>
  R.dose [⟨70, 10⟩, ⟨85, 4⟩] = 1 / 2 && !decide (R.Check [⟨118, 1 / 10⟩])

end Englib.Tests
