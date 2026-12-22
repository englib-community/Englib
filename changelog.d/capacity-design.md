- Capacity design as a hierarchy of strengths. `Core.Reliability.Hierarchy`: fuses with strengths
  and an overstrength factor, protected parts with demands linear in the fuse forces; the check
  `Hierarchy.Design.okB` is sound: every protected part holds whatever the fuses carry up to
  their overstrength (`Design.within_parts`), so the fuses can all reach their strength first
  (`Design.fuses_reach`). The joint check of `frame-ductile` is an instance
  (`Frame.jointDesign_ok`). New kind `capacity-design`. Python: `capacity_design`,
  `capacity_design_certificate`; example `capacity_design.py`.
- Capacity design, exact and with interaction domains: a refused part really fails for some fuse
  forces within the overstrength (`Hierarchy.Design.exists_fails`; the terms of a part list
  their fuses in order, each once); one-sided parts (`"oneSided": true`) make a member's axial
  force and moment stay in a polygon given by its sides (Python: `interaction_parts`).
