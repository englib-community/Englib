# Geomatic engineering (4013)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Geomatic.Position` | position from distances | **three points fix it** |
| `Geomatic.Levelling` | closing a levelling loop | **the loop closes exactly** |
| `Geomatic.Satellite` | satellite positioning | clock error cancels in differences |
| `Geomatic.Photogrammetry` | aerial photos and drones | **the flying height found gives the pixel size asked** |
| `Geomatic.Mercator` | how maps stretch | **a Mercator map never shrinks**: it enlarges away from the equator, areas by the square |
| `Geomatic.Shoelace` | area of a parcel from its corners (shoelace) | **moving the parcel does not change its area** |
| `Geomatic.Helmert` | moving coordinates between two systems (Helmert) | **the transformation multiplies every distance by the same scale**: shapes are kept |
| `Geomatic.Traverse` | closing a traverse (Bowditch rule) | **after the Bowditch correction, the legs of a traverse sum to zero** |
| `Geomatic.Contour` | height between two points (contours) | **a height interpolated between two points lies between their heights** |
| `Geomatic.Scale` | map scale | **at scale 1 : `S`, lengths grow by `S` and areas by `S²`** |
