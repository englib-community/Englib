- CNC: `G10 L2` (set a work offset), `G90.1` and `G91.1` (centre of an arc by coordinates or from the start), `G64 P Q`;
  the arcs of `G18` and `G19` are held by boxes round each piece of the arc (cut at the extreme points of the circle),
  not by one box.
- CNC: parameters and expressions (`#1 = 10`, `X[#1 * 2 + 5]`, exact fractions, set by a line of their own); `IF`, `WHILE`, `GOTO` stay refused.
