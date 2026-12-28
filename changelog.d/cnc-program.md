- New kind `cnc-program`: a milling program (G-code: `G0 G1`, offsets, spindle, tools) stays inside the travel of a
  machine, within its feed and spindle limits, and clear of every obstacle (clamps, vise, stock), **at every point
  of every move** and not at sampled steps. Englib reads the G-code itself and refuses any line outside the part
  that it reads (arcs, canned cycles, inches, ... come later). A rapid move is taken as the whole box of its two
  ends. The obstacles are prisms of triangles in a tree of boxes, so a program of a million moves takes seconds.
  New `Englib.Core.Clearance` (a segment or a box against triangles, proved) and `Englib.Manufacturing.Cnc`.
  Python: `cnc_program_certificate`, `end_mill`, `box_obstacle`, `polygon_obstacle`.
