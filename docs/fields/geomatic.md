# Geomatic engineering (4013)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Geomatic.Contour` | height between two points (contours) | **a height interpolated between two points lies between their heights** |
| `Geomatic.Curvature` | curvature and refraction correction of a sight | **a longer sight, a larger correction** |
| `Geomatic.Helmert` | moving coordinates between two systems (Helmert) | **the transformation multiplies every distance by the same scale**: shapes are kept |
| `Geomatic.Horizon` | how far the horizon is | **a higher eye sees farther** |
| `Geomatic.Levelling` | closing a levelling loop | **the loop closes exactly** |
| `Geomatic.Mercator` | how maps stretch | **a Mercator map never shrinks**: it enlarges away from the equator, areas by the square |
| `Geomatic.Overlap` | forward overlap of aerial photographs | **flying higher gives more overlap** |
| `Geomatic.Photogrammetry` | aerial photos and drones | **the flying height found gives the pixel size asked** |
| `Geomatic.Position` | position from distances | **three points fix it** |
| `Geomatic.Satellite` | satellite positioning | clock error cancels in differences |
| `Geomatic.Scale` | map scale | **at scale 1 : `S`, lengths grow by `S` and areas by `S²`** |
| `Geomatic.Shoelace` | area of a parcel from its corners (shoelace) | **moving the parcel does not change its area** |
| `Geomatic.SlopeDistance` | reducing a slope distance to the horizontal | **the horizontal distance is `√(s² − h²)`**, never longer than the slope distance |
| `Geomatic.Traverse` | closing a traverse (Bowditch rule) | **after the Bowditch correction, the legs of a traverse sum to zero** |
