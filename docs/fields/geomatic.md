# Geomatic engineering (4013)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is the area of a parcel what the survey says?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, parcel_area_certificate

X = [0, 40, 40, 25, 0]
Y = [0, 0, 25, 30, 30]

good = parcel_area_certificate(x=X, y=Y, area=F(2325, 2))
bad = parcel_area_certificate(x=X, y=Y, area=1200)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A parcel with five corners (m). Its area is 1162.5 m²; a stated area of 1200 m² is wrong. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Geomatic.Contour` | height between two points (contours) | **a height interpolated between two points lies between their heights** |
| `Geomatic.Curvature` | curvature and refraction correction of a sight | **a longer sight, a larger correction** |
| `Geomatic.DistanceNetwork` | points near drawing positions, joined by measured distances in 2D or 3D | **linear bounds on the displacements with exact fractions and no square roots** |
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
