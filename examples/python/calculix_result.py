#!/usr/bin/env python3
"""Can you trust this CalculiX result? A proved range from the solver's own result file.

An aluminium block of 40 mm × 20 mm × 10 mm has a hole of 10 mm through its thickness. It makes
1 mW of heat in every mm³. Its left end is held at 20 °C, its right end is cooled by a liquid at
20 °C, and no heat leaves through the other faces.

CalculiX 2.21 solved this model with linear tetrahedra. Two of its files are in ``examples/data``:
the input ``calculix_block.inp`` (mesh, sets, loads) and the result ``calculix_block.frd``. This
program reads the mesh from the first and the temperatures from the second. It does not solve the
problem again.

Results:
* proved: for the true solution of the model, whatever it is, the average temperature of the cooled
  end lies in a range which the checker verifies. The error of the mesh and the rounding of the
  numbers in the file are both inside it.
* refused: the same temperatures as the answer for 20 % more heat.

The mesh has flat faces where the hole is round: the proof is about the solid made of tetrahedra.

Usage:
    python3 calculix_result.py            # build, check, print a summary
    python3 calculix_result.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, faces_between, frd_values, inp_tetrahedra, read_frd,
                         read_fraction, tet_error_certificate, tet_film, tet_goal, tet_spread)

CONDUCTIVITY = F(1, 5)    # W/(mm K)
HEAT = F(1, 1000)         # W/mm³
FILM = F(1, 2000)         # W/(mm² K), the liquid on the right end
COLD = 20                 # °C, the left end and the liquid
MORE = F(6, 5)            # the wrong model: 20 % more heat


def main() -> int:
    data = ENGLIB_HOME / "examples" / "data"
    part = inp_tetrahedra(data / "calculix_block.inp")
    mesh = {"nodes": part["nodes"], "tetrahedra": part["tetrahedra"]}
    U = frd_values(read_frd(data / "calculix_block.frd"), "NDTEMP", part["numbers"],
                   nodes=part["nodes"])
    held, _ = faces_between(part["tetrahedra"], part["nsets"]["LEFT"])
    cooled = part["surfaces"]["COOLED"]
    cert = tet_error_certificate(U=U, a=CONDUCTIVITY, f=HEAT, **mesh,
                                 fixed=[{"faces": held, "value": COLD}],
                                 exchange=tet_film(faces=cooled, film=FILM, outside=COLD, **mesh))
    cert = tet_goal(cert, face_weight=tet_spread(faces=cooled, total=1, **mesh))
    verdict = check([cert])[0]
    lo, hi = (float(read_fraction(cert["goal"][e])) for e in ("lo", "hi"))
    print(f"{len(part['tetrahedra'])} tetrahedra from CalculiX: the average temperature of the "
          f"cooled end is in [{lo:.2f}, {hi:.2f}] °C, {'proved' if verdict.ok else 'REFUSED'}")
    if not verdict.ok:
        print("   ", verdict.error)
    warm = dict(cert, f=str(read_fraction(cert["f"]) * MORE))
    wrong = check([warm])[0]
    print("the same temperatures for 20 % more heat: "
          f"{'accepted (wrong!)' if wrong.ok else 'refused, as it should be'}")
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        for name, c in (("valid_tet_error_calculix_block", cert),
                        ("invalid_tet_error_calculix_more_heat", warm)):
            (folder / f"{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if verdict.ok and not wrong.ok else 1


if __name__ == "__main__":
    sys.exit(main())
