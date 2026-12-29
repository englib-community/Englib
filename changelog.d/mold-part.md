- New kind `mold-part`: the surface of a part as a triangle mesh is a closed oriented surface (every directed
  edge once, with its reverse once; the edges are sorted, never compared two by two), and every face is on the
  right side of the plane of parting of a two-part mould, faces the way its half of the mould opens (no
  undercut) and is drafted by at least a stated angle (a sine, rounded up by `draft_sine`), with whole numbers
  only. Not checked: self-intersection, wall thickness, the form of the parting, shrinkage. New
  `Englib.Manufacturing.Mold`. Python: `mold_part_certificate`, `draft_sine`. 1 million triangles take
  4.4 s and 460 MB.
