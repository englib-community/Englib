- `tri-error` scales with the size of the mesh. The check that no two triangles overlap uses a
  uniform grid (`HyperTri.Mesh.sepFast`), and the check for hanging corners a sort and sweep
  (`hangFast`), instead of trying every pair. Both are proved to imply the all-pairs checks
  (`sepOk_of_sepFast`, `hangOk_of_hangFast`), so the claims do not change. The error bound adds
  each triangle's share rounded up to 64 significant bits (`Mesh.eta2Up`, proved at least the
  exact `eta2`), because the exact sum's denominator grew with every triangle. On a mesh of
  10,240 triangles the check takes 88 s instead of 130 s; the overlap check grows linearly
  (about 4.5 s) instead of with the square of the number of triangles.
- The finite element producers (`tri`, `plate`, `brick`) round floats to one common grid of
  decimals (`_grid`) instead of the nearest fraction of small denominator. Their exact balanced
  fluxes then keep short numbers (at most about 60 bits instead of up to 1,530), which makes the
  checks about twice as fast. The certificates of the examples are regenerated.
