# 3D printing program certificates

| `kind` | Claim |
|---|---|
| `"print-program"` | a program for a filament printer stays in the build volume and within the limits of feed, flow of plastic and temperature, and the filament moves only with the nozzle hot, at every point of every move |

A slicer or a simulator looks at the program in small steps. This certificate speaks of **every**
point of every move. Englib reads the G-code itself (the text is in the certificate), so no
translation by another program is trusted.

Without `part`, it says nothing about the part: not the nozzle against the material already printed,
not the overhangs and supports, not the quality. With `part` (below) it also checks the head
against the material that earlier moves printed. Overhangs and supports come later.

Schema: [`schemas/print-program.schema.json`](../../schemas/print-program.schema.json); definitions:
`Englib/Manufacturing/Print/Defs.lean`, `Englib/Manufacturing/Print.lean`,
`Englib/Cert/Manufacturing/PrintProgram.lean`. Python: `print_program_certificate`; example:
`examples/python/print_program.py`.

| Field | Meaning |
|---|---|
| `unit` | `"mm"`. Lengths have at most three decimals (whole micrometres); more are refused, never rounded |
| `program` | the text of the program |
| `programSha256` | optional: the SHA-256 of the program file, so that the certificate is tied to it |
| `start` | where the nozzle is before the first line |
| `home` | where `G28` brings it |
| `part` | optional: `bead` (`width`, `height`, mm) and `head` (`cylinders`: `radius`, `bottom`, `top`, heights above the tip of the nozzle; `travelLift`, mm) |
| `printer` | `volume` (`min`, `max` corners), `maxFeed` (mm/min), `filamentDiameter` (mm), `maxFlow` (mm³/s), `maxHotend`, `maxBed`, `minExtrusionTemp` (degrees), `maxRetraction` (mm of filament) |

## What is proved

* **Volume.** Both ends of every move are in the build volume, so every point of the line is.
* **Feed.** Every feed is at most `maxFeed`.
* **Flow of plastic.** The plastic that a move pushes out of the nozzle, divided by its time, is at
  most `maxFlow`. The checker works with whole numbers and squares only: the section of the
  filament uses `π < 3.15`, which is on the safe side. A move that only puts back the filament
  that an earlier move pulled back pushes no plastic out and is not a flow.
* **Cold nozzle.** The filament does not move (forward or back) until the program has waited
  (`M109`) for `minExtrusionTemp`. A plain `M104` does not count: it only asks.
* **Retraction.** The filament pulled back and not yet put back never exceeds `maxRetraction`.
* **Temperatures.** Every `M104`, `M109`, `M140`, `M190` is between 0 and the limit.

## The head against what is already printed (`part`)

Each move that pushes plastic out (and goes somewhere) leaves a **bead**: the box of its path,
widened by half the stated `width` on every side, from `height` below the lowest end to the highest
end. A box holds the bead whatever the direction of the line, and so it holds more than the bead
(a diagonal line leaves a big box): the check errs on the safe side. The checker draws these boxes
itself from the program, in the order of the moves, and:

* **The plastic fits.** The plastic of a move (its `dNet`, the section of the filament rounded up
  with `π < 3.15`) is at most the volume of a bead of the stated width and height along its path.
  So the stated bead is not smaller than what the program really pushes (and a bead a few
  tenths of a percent wider than the line is needed, for the rounding of `π`).
* **The head is clear.** For move number `j`, no cylinder of the `head` (a radius and the heights
  above the tip) contains a point of a bead of a move before `j`, at any place of the nozzle along
  the move. Touching is allowed: the nozzle sits on the top of the beads that it lays. A move that
  goes sideways without pushing plastic out stays `travelLift` higher: it must have gone up (a
  `Z` hop) first. This is the check that catches the heater block or the gantry hitting a tall
  part that was printed before (printing one object after the other), or a travel that drags the
  nozzle through the last layer.

The heights of a move are taken together (the head at its lowest and highest at once), which is
exact for horizontal and vertical moves and a little strict for oblique ones.

## What each line rests on (`part.rest`)

With `rest` (`bed`, `tolerance`, `overhang`, all in mm; it needs `bead`), every extruding move that
goes sideways (a line) must **rest on something**: either its bottom (lowest height minus the bead
`height`) is at most `tolerance` above the height `bed` of the bed, or each point of the line is
within `overhang`, measured across in the plane, of a line of an earlier move whose top is within
`tolerance` of its bottom. The checker proves it from the program: for each line it keeps the lines
below it that are near, cuts out of its length the part that each of them covers (a rectangle
round the line below, with integer square roots rounded down), and verifies that the pieces cover
the whole line. A line is covered only between the two ends of the line below it (a line that sticks out past the end
of the one below it, along its own direction, by more than a hair is refused). A line that leans
sideways by less than `overhang` on each layer passes; one that leans by
more, a bridge across a gap, an island above nothing, and a first layer too high above the bed are
refused with the first line concerned. The `overhang` is the largest distance that the material
is trusted to bridge, a figure that depends on the plastic, the cooling and the printer: Englib
does not claim a value, and it does not check the quality of the part, only that the program asks
for nothing in the air beyond the figure stated.

## The part of G-code that is read

* Words: a letter and a number, several on a line. Comments `( ... )` and `; ...`, line numbers
  `N`, and lines that start with `%` are ignored.
* Motion `G0` and `G1` with `X Y Z E F`, absolute (`G90`) or relative (`G91`); `E` absolute
  (`M82`) or relative (`M83`), reset by `G92 E`. A feed `F` stays active.
* `G21` (millimetres) must come before the first motion; `G20` is refused.
* `G28` without axes, before anything was extruded: the nozzle goes to `home`. `G4`.
* Temperatures `M104`, `M109` (waits), `M140`, `M190` (waits), each with `S`; `M106`, `M107`.
* Lines without an effect on the checks: `M73`, `M84`, `M117`, `M201`, `M203`, `M204`, `M205`,
  `M900`; `M2` and `M30` end the program.

Anything else is refused with its line, in particular arcs `G2` and `G3`, bed levelling `G29`, the
changes of speed and flow `M220` and `M221`, and several tools. The checker never guesses.

## Assumptions

The firmware reads the program as Englib does; the volume and the limits are those of the real
printer; a wait for a temperature means that the nozzle is at that temperature. A real printer is
not shown to be safe by this check.
