- Plane frames: the principle of virtual work and the static theorem of plasticity
  (`Civil.Frame.Plastic`): a state in equilibrium within the linear interaction of axial force
  and bending rules out collapse of the rigid, perfectly plastic frame, for any convex section
  yield set through the same strengths. Every `frame` certificate now proves it
  (`VerifiedFrame.static`). New kind `frame-collapse` brackets the collapse factor of a load
  pattern with a static state and a mechanism; producer `frame_collapse_certificate` (linear
  program, made exact).
