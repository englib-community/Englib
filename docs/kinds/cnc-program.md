# CNC program certificates

| `kind` | Claim |
|---|---|
| `"cnc-program"` | a milling program stays in the travel of the machine, within its limits, and clear of every obstacle, at every point of every move |

A calculation of a toolpath, or a simulation, looks at the machine in small steps or on a grid, and
a short collision can fall between two steps. This certificate speaks of **every** point of every
move. Englib reads the G-code itself (the text is in the certificate), so no translation by another
program is trusted.

Schema: [`schemas/cnc-program.schema.json`](../../schemas/cnc-program.schema.json); definitions:
`Englib/Manufacturing/Cnc/Defs.lean`, `Englib/Manufacturing/Cnc.lean`,
`Englib/Cert/Manufacturing/CncProgram.lean`. Python: `cnc_program_certificate`, `end_mill`,
`box_obstacle`, `polygon_obstacle`; example: `examples/python/cnc_program.py`.

| Field | Meaning |
|---|---|
| `unit` | `"mm"`. Lengths have at most three decimals (whole micrometres); more are refused, never rounded |
| `program` | the text of the program |
| `programSha256` | optional: the SHA-256 of the program file, so that the certificate is tied to it |
| `start` | where the tool tip is before the first line, in the machine's coordinates |
| `offsets` | `{code: "G54", at: [x, y, z]}`: the machine position of each work zero that the program uses |
| `machine` | `travel` (`min`, `max` corners), `maxFeed` (mm/min), `spindle` (`min` when it cuts, `max`) |
| `tools` | `number`, optional `name`, `cylinders`: `radius`, `bottom`, `top` (heights above the tip), `cutting` |
| `obstacles` | `name`, `z` (lowest, highest), `triangles` (corners of the plane), `stock` |

Everything except the program is in the machine's coordinates. A tool is a list of cylinders around
its axis: the cutting part, the holder, and whatever else hangs below the spindle. An obstacle is a
set of triangles of the plane between two heights (a prism). A clamp or a vise is a box (the Python
helper `box_obstacle`), and any convex polygon gives triangles (`polygon_obstacle`). The part to be
protected can be a stack of such obstacles.

## The part of G-code that is read

* Words: a letter and a number, several on a line. Comments `( ... )` and `; ...`, line numbers
  `N`, a program number `O` and lines that start with `%` are ignored.
* Motion `G0` (rapid) and `G1` (cutting, at the feed `F`) with `X Y Z`, absolute (`G90`) or relative
  (`G91`). A motion code stays active.
* `G21` (millimetres) must come before the first motion; `G20` is refused.
* Work offsets `G54` to `G59`; `G54` is active at the start.
* Spindle `S` (whole speed), `M3`, `M4`, `M5`; tools `T` and `M6`.
* No effect: `G17 G40 G49 G80 G94`, `G43 H`, `M0 M1 M7 M8 M9`.
* End: `M2` or `M30`; later lines are not read.

**Everything else is refused**, with its line: `line 9: G2 is not in the subset`. Arcs (`G2 G3`),
canned cycles, cutter compensation (`G41 G42`), returns to home (`G28 G30 G53`), subprograms and
macros come later or never. `G43` is accepted, and the programmed `Z` is taken as the position of
the tool tip: that tool length compensation is right is an assumption (see below).

## What is proved (`VerifiedCncProgram.safe`)

For every move that the program orders, at every place the tool tip may have during the move:

* **Travel.** The tip is inside the travel of the machine.
* **Limits.** A cutting move has a feed within the largest feed, and the spindle turns, at a speed
  within the limits. The spindle never turns faster than its largest speed.
* **Tool.** The tool of the move is in the list.
* **Obstacles.** No cylinder of the tool holds a point of any obstacle: the open cylinder
  (points at less than the radius from the axis) between its two heights is empty of the obstacle.
  Touching is allowed.

A **cutting move** is the straight line. A **rapid move** is not assumed to be straight, because
many machines move each axis on its own: the checker takes the whole box of its two ends (so it may
refuse a rapid move that would be safe along a line). The obstacles of a rapid move are tested by
the boxes of their triangles, so a safe rapid move near a diagonal edge may be refused.
The **heights** of a move are taken together: the tool is taken at its lowest and its highest
position at once. This is exact for vertical and horizontal moves, and a little strict for oblique
ones.

The cutting part of a tool may enter an obstacle marked `"stock": true` when it cuts, and when it
goes **straight up** with a rapid move (to leave the material that it cut). Everything else may not.
A holder never enters the stock.

**How it is proved.** The check of one move and one triangle looks for a direction along which the
move and the triangle are apart: across a side of the triangle, across the move, or between two
corners. The program that wrote the certificate is not trusted: the check is that of the checker,
and the theorem in Lean says that a yes means no point of the obstacle is in the tool. The
triangles of an obstacle are put in a tree of boxes, so a move is compared only with its neighbours,
not with every triangle: a program of a million moves takes seconds.

## What is not proved

* That the controller reads the program as Englib does. The lines read and what each does are
  listed above; a machine that differs (a different default offset, a different meaning of a
  code) breaks the claim, which is why the subset is small and everything else is refused.
* That the machine, the tools, the clamps and the offsets in the certificate are the real ones.
  The tool length, the tool length compensation (`G43`) and the work offsets are assumptions.
* Nothing is said about the part: what is cut, whether it matches the drawing, whether anything
  is left over. The stock and the finished part are obstacles only where they are listed.
* Forces, deflection, chatter, wear, thermal growth, the error of the machine, the dynamics of
  its axes: none of them. A rapid move that is clear is not "safe".

**Inputs refused**: a unit other than `mm`; a number with more than three decimals; a tool listed
twice or with a negative radius; an obstacle with the lowest height above the highest; a triangle
that is not three corners; a program without a move; a code outside the subset.
