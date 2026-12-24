- **`frame-capacity-design`: span loads, pinned members, axial fuses and sections.**
  - `spanLoads`: uniform loads along members, across and along them.
  - Members with `"pinned": true` have no end moments; free bodies may use them (`pins`).
  - A fuse may be a member's axial force (`"end": "axial"`), through a checked upper bound of
    the length (`Frame.axial_scaled`, `VerifiedFrameCD.axial_fuse`).
  - A demand may be taken at a section inside a member (`"at"`, `Frame.atT`).
  - `VerifiedFrameCD.holds` now takes `Frame.SpanEquilibrium`. For frames without span loads
    or pins, use `holds_of_equilibrium`. Fuses are linear forms (`fuseForm`, was `fuseVar`).
