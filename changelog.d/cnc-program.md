- New kind `cnc-program`: a milling program (G-code) stays inside the travel of a machine, within its feed and
  spindle limits, and clear of every obstacle (clamps, vise, stock), **at every point of every move** and not at
  sampled steps. Englib reads the G-code itself and refuses any line outside the part that it reads: `G0 G1`,
  offsets `G54`-`G59` and `G53`, spindle and tools, drilling cycles `G81 G82 G83` (`G98 G99`, `R`, `Q`), `G28`
  and `G30`, `G4`, and arcs `G2` and `G3` in the plane of `X` and `Y` (helices too; the controller's radius
  tolerance is given in the certificate; other cycles and cutter compensation come later). The machine states how it makes rapid
  moves (`"straight"`, one axis after the other, or not known: the whole box of the two ends, the strictest).
  The obstacles are prisms of triangles in one tree of boxes, so a program of a million moves takes seconds.
  New `Englib.Core.Clearance` (a segment, a box or an arc against prisms, proved without angles or square roots) and `Englib.Manufacturing.Cnc`.
  Python: `cnc_program_certificate`, `end_mill`, `box_obstacle`, `polygon_obstacle`.
