- Evacuation of a building as a flow over time. `Civil.Evacuation`: spaces and one-way links
  with capacities per step and delays; a schedule that takes everyone to a place of safety by
  step `T` (`Evacuation.Building.Evacuates`); the check `Evacuation.Building.evacBQ`, linear in
  the steps times the size of the building, is sound (`evacuates_of_evacBQ`); the places of
  safety then hold everyone (`Evacuates.evacuated`). New kind `evacuation`. Python: `evacuation`
  (the fewest steps, by maximum flows on the time-expanded network), `evacuation_certificate`;
  example `evacuation.py`.
