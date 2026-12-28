# 3D printing program certificates

| `kind` | Claim |
|---|---|
| `"print-program"` | a program for a filament printer stays in the build volume and within the limits of feed, flow of plastic and temperature, and the filament moves only with the nozzle hot, at every point of every move |

A slicer or a simulator looks at the program in small steps. This certificate speaks of **every**
point of every move. Englib reads the G-code itself (the text is in the certificate), so no
translation by another program is trusted.

It says nothing about the part: not the nozzle against the material already printed, not the
overhangs and supports, not the quality. Those come later.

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
