- Robust plane frames. `Frame.static_without`: the static theorem for a frame whose removed
  members carry no force. New kind `frame-removal` (alternate load paths): the frame stands
  without each listed member, one static state per scenario. `Civil.Frame.Ductile` (capacity
  design): with `2 γ bending ≤ shear L`, shear never reaches its strength before bending
  (`Frame.shear_le`); at a joint with columns `ρ` times stronger than the beams, the columns use
  at most `γ / ρ` of their strength while the beams yield (`Frame.joint_columns`). New kind
  `frame-ductile`. Python: `removal_scenario`, `frame_removal_certificate`,
  `frame_ductile_certificate`; example `frame_robust.py`.
