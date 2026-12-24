- **`capacity-design`: amplified demands and states.**
  - Optional `amplified` groups: demands `D0 + min(k · max(Ω, Ω_min), cap) · D1`, with
    `Ω = min (R − F0) / F` over the group's fuses, the form of the overstrength-amplified
    demands of seismic codes.
  - Optional `states`: the parts are checked at given fuse forces in place of every
    combination.
  - Proved: `Hierarchy.omegaOf_le`, `omegaOf_attained`, `AmpGroup.okB_holds` and
    `Design.states_hold`.
  - `VerifiedCapacityDesign.within_parts` and `fuses_reach` now take the hypothesis that the
    certificate has no `states`.
