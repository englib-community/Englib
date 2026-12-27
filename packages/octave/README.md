# Englib for Octave

The functions of `matlab/+englib` as an Octave package:

```octave
pkg install "https://github.com/englib-community/Englib/releases/download/vX.Y.Z/englib-octave-X.Y.Z.tar.gz"
pkg load englib
englib.setup                                 % downloads the checker, once
pump = englib.loadProof("englib_proofs/pump.json")
answer = pump.guard(@network);               % runs only inside the proved ranges
```

`python3 packages/stage_matlab.py` builds the archive from this folder and `matlab/` (see
`packages/README.md`), and fills in `englib.yaml`, the entry for the list of Octave packages
(https://gnu-octave.github.io/packages/). `packages/octave/try.sh ARCHIVE` installs the archive in
an empty folder and tests it there.

It needs Octave 7 or later. `englib.solve` and the other checks of ordinary results also need Python
with `pip install "englib-cert[numpy]"`; `englib.require` and stored proofs do not.
