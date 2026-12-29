- New kind `print-program`: a program (G-code) for a filament printer stays in the build volume and within
  the limits of feed, flow of plastic (whole numbers and squares only) and temperature, with the filament
  moving only after the wait for a temperature at which the firmware lets it, and the retraction within its
  limit, **at every point of every move**. Englib reads the G-code itself (`G0 G1` with `X Y Z E F`,
  `G28`, `G90 G91 M82 M83 G92 E`, `M104 M109 M140 M190`) and refuses any other line; arcs, levelling and
  speed or flow changes come later. New `Englib.Manufacturing.Print`. Python: `print_program_certificate`.
  With `part` (the bead of plastic and the cylinders of the head), the checker draws the beads that the
  extruding moves leave, in the order of the moves, and proves that each fits in the stated width and height
  and that the head never touches the material printed before it (a lift for moves that go sideways without
  extruding): the heater block hitting a first tower while a second is printed, a travel through the last layer.
  `Englib.Core.Clearance` gives each prism a moment of birth (`born`); and the heights are now open (touching a
  clamp from above is allowed, as the page says).
  With `part.rest`, the checker also proves that every line rests on the bed or on the lines below it
  (within a stated overhang across and a stated gap): a leaning tower passes, a staircase of layers that
  hang in the air, or a first layer above the bed, is refused with its line. Python: `rest=(bed, tolerance,
  overhang)`.
