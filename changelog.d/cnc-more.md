- `cnc-program` reads more G-code: arcs by their radius (`G2 G3` with `R`, the shorter arc for a positive
  radius and the longer for a negative one; the centre is computed with whole numbers and the arc is widened
  by 2 µm on each side for the rounding; no radius tolerance needed), cutter compensation `G41 G42` (the
  certificate gives the largest distance between the tool axis and the programmed point,
  `machine.cutterCompensationReach`; the tool is then checked wider by it, in a travel smaller by it) and the
  cycles `G73 G84 G85 G86 G89`. The theorem `safe` now says `(c.grown m.grow).Clear` and `Allowed (M.shrink
  m.grow)` for each move. Python: `cutter_compensation_reach`.
- CNC: `G92`, subprograms (`M98 P L`, `O .. M99` after the end of the program), `G74`, and arcs in the planes
  `G18` and `G19` (the checker takes the whole box round the arc: its ends and the extreme points of the circle
  that it passes). `G76` and `G87` stay refused: the controller chooses the direction of the shift.
