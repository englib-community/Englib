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
| `machine` | `travel` (`min`, `max` corners), `maxFeed` (mm/min), `spindle` (`min` when it cuts, `max`); and, when needed: `rapid`, `home`, `home2`, `peckClearance`, `arcTolerance` (see below) |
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
* `G21` (millimetres) or `G20` (inches) must come before the first motion. In inches, each length (`X Y Z I J K R Q F`,
  with at most 4 decimals) is rounded to the nearest micrometre (the feed upwards) and the tool is made 3 µm wider
  and the travel 3 µm smaller (`inchGrow`), which covers the roundings. `G91` is refused in inches, and `G20` after it:
  the roundings of the steps would add up. `Q` in inches must be a whole number of micrometres.
* Work offsets `G54` to `G59`; `G54` is active at the start. `G53` (with `G0` or `G1`, absolute
  coordinates): a move in the machine's coordinates, for this line only.
* Spindle `S` (whole speed), `M3`, `M4`, `M5`; tools `T` and `M6`.
* **Drilling cycles** `G81` (drill), `G82` (drill and dwell; the dwell time is not used) and `G83`
  (peck: `Q` deep at a time), in absolute coordinates (`G90`), with the depth `Z`, the plane of
  return `R`, and `G98` (back to the height where the cycle began, the default) or `G99` (back to
  `R`). Each line with `X` or `Y` drills a hole there, until `G80`, `G0` or `G1`. The checker
  reads each cycle as the moves it stands for: positioning above the hole, down to `R`, the cutting
  move to the depth, the return. A peck of `G83` goes back to `R`, then down again to `peckClearance`
  above the depth already reached: that distance is a parameter of the controller, so the
  certificate gives it (`machine.peckClearance`); without it `G83` is refused.
* **Home**: `G28` and `G30` go through the point given (`G91 G28 Z0` goes through the present
  point), then to the home of the axes named only. The certificate gives the positions: `machine.home`
  and `machine.home2`; without them the code is refused.
* **Arcs** `G2` (clockwise) and `G3` (counter-clockwise) in the plane of `X` and `Y` (`G17`), with
  `X Y` (and `Z`, for a helix: `Z` changes in a straight line) and the centre by `I J`, measured
  from the start. An arc with no `X` and `Y`, or whose end is its start, is a whole circle. The
  controller accepts that the radius at the end of an arc differs a little from the radius at its
  start (the path is then a spiral): the certificate gives how much, `machine.arcTolerance`
  (mm); without it arcs given by `I J` are refused. **The form with a radius `R`**: a positive `R`
  is the shorter arc, a negative one the longer; the centre is computed by the checker from the
  chord and `R` (whole numbers, a square root rounded down, the centre rounded to the micrometre)
  and the arc is widened by 2 µm on each side, which covers that rounding; the tolerance is not
  needed.
* **Arcs in the other planes**: `G18` (`Z` and `X`, centre by `I K`) and `G19` (`Y` and `Z`, centre
  by `J K`), with `R` as well; `G2` is clockwise seen from the positive end of the third axis. The
  checker does not follow the arc but the **boxes** round its pieces: the arc is cut at the extreme
  points of the circle that it passes (at most five pieces), each piece lies in one quarter and has
  the box of its two ends, widened by the difference of the radii of the ends (and, with `R`, 2 µm).
  The boxes must be in the travel and clear of every obstacle, so a tight fit is refused where `G17`
  would be accepted. Cutter compensation and canned cycles are read in
  `G17` only.
* **Cutter compensation** `G41`, `G42` (with `D`), ended by `G40`. The controller offsets the path
  by the radius in its table, and what it adds at corners is not computed here: the certificate
  gives the largest distance in the plane between the tool axis and the programmed point
  (`machine.cutterCompensationReach`, mm); without it `G41` and `G42` are refused. While it is on,
  every cylinder of the tool is wider by that reach and the travel is smaller by it on each side
  in the plane: the tool is safe wherever it really is within the reach.
* More cycles: `G73` (peck with a short retraction in the hole; needs `Q` and
  `peckClearance`), `G84` (tapping), `G85`, `G89` (boring: out at the feed), `G86` (boring: out
  in a rapid move); the spindle direction and the dwell are not used by the checks.
* `G4` (a dwell: its `X` or `P` is a time). `G74` (left-hand tapping, as `G84`).
* `G10 L2 P1..6` sets the work offset `G54` to `G59` (it must be one that the certificate gives); `G90.1`
  and `G91.1` say whether `I J K` are coordinates of the centre or from the start; `G64 P Q` is
  read and has no effect on the moves.
* `G92`: the tool is where the given coordinates say, for the axes named. A later `G54` to `G59` is
  then refused, because controllers differ on whether the shift stays.
* **Subprograms**: after the end (`M2`, `M30`) of the program, `O1000 ... M99` (the `O` word alone
  on its line, `M99` alone on its own); `M98 P1000 L3` calls it three times (`L` is optional). They
  nest 8 deep, a program runs 2 000 000 lines at most, and a call has no other words.
* No effect: `G49 G61 G64 G80 G94`; `G17` (the plane of `X` and `Y`), `G43 H`, `M0 M1 M7 M8 M9`.
* End: `M2` or `M30`; later lines are not read.
* Parameters: a line `#1 = 10` (alone on its line) sets `#1` to `#199` or `#500` to `#999`; a word may then
  be `X#1`, `X-#1` or `X[#1 * 2 + 5]` (`+ - * /` and brackets). The values are exact fractions: one that
  has more than three decimals where it is used (`#1 = 1/3`, then `X#1`) is refused. A parameter is global
  (a subprogram changes it for the caller, except `#1` to `#33` in a macro, below) and one that is not set is refused.
* Control: `GOTO 20`, `IF [#1 LT 5] GOTO 20`, `IF [#1 EQ 1] THEN #2 = 7`, `WHILE [#1 LT 3] DO1` ... `END1`
  (`EQ NE GT LT GE LE`; a line is `N20 ...`; a `GOTO` stays in its program or subprogram). The checker runs
  the program: a loop is run line by line, so a program that runs more than 2 000 000 lines is refused.
* `AND`, `OR`, `XOR` between values (`X[12 AND 10]`, whole numbers that are not negative, bit by bit) and between
  conditions (`IF [[#1 GT 0] AND [#1 LT 5]] GOTO 20`).
* `G65 P9001 A2 B3` calls the subprogram `O9001` as a macro, `L` times if given. The letters of the arguments set the
  local variables (`A` is `#1`, `B` is `#2`, `C` is `#3`, `I` is `#4`, `J` `K` `#5` `#6`, `D` `#7`, `E` `#8`, `F` `#9`,
  `H` `#11`, `M` `#13`, `Q` `#17`, `R` to `W` `#18` to `#23`, `X` `Y` `Z` `#24` to `#26`); `#1` to `#33` are the macro's
  own, and the caller finds its own back after `G65`. `G66` (a modal call) is refused.
* Functions in brackets: `ABS FIX FUP ROUND MOD`, and `SQRT SIN COS TAN ASIN ACOS ATAN` (angles in degrees) where the
  result is a fraction (`SQRT[16]`, `SIN[30]`, `ACOS[0.5]`); `SQRT[2]` is refused.
* Parameters of the controller that may be read: `#5001` to `#5003` (where the previous move ended, in the
  coordinates of the work), `#5021` to `#5023` (in the machine), `#5201` to `#5203` (0), and the offsets `#5221` ...
  (`G54` to `G59`, 20 further for each, three axes). In inches they are in inches. Others (`#3000`, the modal
  ones) are refused.
* `G76` (fine boring) and `G87` (back boring), with `Q` the shift of the tool: the controller chooses its direction
  (a parameter), so the tip is taken **anywhere in the square of side 2 Q** round the axis, at the heights that it covers.

**Everything else is refused**, with its line: `line 9: G88 is not in the subset`. The other cycles, `BIN`,
modal macro calls (`G66`), the other parameters of the controller and the other axes are refused, and may stay so. `G43` is accepted, and the programmed `Z` is taken as the position
of the tool tip: that tool length compensation is right is an assumption (see below).

## What is proved (`VerifiedCncProgram.safe`)

For every move that the program orders, at every place the tool tip may have during the move:

* **Travel.** The tip is inside the travel of the machine.
* **Limits.** A cutting move has a feed within the largest feed, and the spindle turns, at a speed
  within the limits. The spindle never turns faster than its largest speed.
* **Tool.** The tool of the move is in the list.
* **Obstacles.** No cylinder of the tool holds a point of any obstacle: the open cylinder
  (points at less than the radius from the axis) between its two heights is empty of the obstacle.
  Touching is allowed.

A **cutting move** is the straight line. A **rapid move** (`G0`) depends on the controller, which
the certificate states in `machine.rapid`:

| `rapid` | What is assumed | Use |
|---|---|---|
| left out, or `"box"` | nothing: the tool may follow any path in the box of the two ends | the strictest; a safe rapid move near a diagonal edge may be refused |
| `"straight"` | a straight line (linear interpolation of rapid moves) | machines set so |
| `["z", "x", "y"]` | one axis after the other, in this order (any order of the three axes) | a retract first, or a plunge last |

With a stated mode the path is known and each piece is checked like a cutting move. That the
machine really moves like this is an assumption, shown in the evidence of the answer. Without it,
the answer to a refused rapid move says that the box was taken.

**An arc** is covered by the points that the tool may take: around the centre, between the smaller
and the larger of the two distances of its ends from the centre (rounded to whole micrometres), and
in the directions swept from the start to the end (the other way round for a clockwise arc). These
directions are cut at the axes into cones of at most a quarter turn, and each cone, between its two
radii, is held in a trapezoid whose corners are whole numbers: no angle and no square root, only
squares, which the proof uses. A trapezoid that is not clear of the obstacles is cut in two,
again and again where it is needed (up to 128 pieces for a quarter turn). A cutting move with an
arc is checked like one with a line: for the cutting part in stock and for the holder. The
heights of a helix are taken together, from the height of one end to the other, as for an oblique
line.

The **heights** of a piece of path are taken together: the tool is taken at its lowest and its
highest position at once. This is exact for vertical and horizontal pieces, and a little strict for
oblique ones.

The cutting part of a tool may enter an obstacle marked `"stock": true` when it cuts, when it goes
**straight up** with a rapid move (to leave the material that it cut), and when it goes **down
into the hole it has just cut** (the pecks of `G83`). Everything else may not. A holder never
enters the stock.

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
* That the controller moves along the arc as assumed: in the plane of `X` and `Y`, around the
  centre, with a radius between those of its two ends. Arcs were tested against the distance
  computed with trigonometry on random arcs, clockwise and counter-clockwise, from a few degrees
  to whole circles (2,000 arcs: no collision accepted).
* Nothing is said about the part: what is cut, whether it matches the drawing, whether anything
  is left over. The stock and the finished part are obstacles only where they are listed.
* Forces, deflection, chatter, wear, thermal growth, the error of the machine, the dynamics of
  its axes: none of them. A rapid move that is clear is not "safe".

**Inputs refused**: a unit other than `mm`; a number with more than three decimals; a tool listed
twice or with a negative radius; an obstacle with the lowest height above the highest; a triangle
that is not three corners; a program without a move; a code outside the subset.
