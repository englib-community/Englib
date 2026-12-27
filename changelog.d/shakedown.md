- **Shakedown** (`shakedown`, `Core.Structure.Shakedown`): does a ductile structure settle when its loads
  and temperatures vary again and again in a range? Melan's static theorem is proved for discrete
  structures in real time, with a bound of the total plastic work of every history; Koiter's bound
  too, and that beyond it the plastic flow never ends (verdict `no-shakedown`, bad news). Trusses,
  frames and discretised bodies with linear limits.
- Python: `shakedown_certificate`, `shakedown_factor`, `truss_parts` and `frame_parts`. Examples: two bars
  heated again and again, solved by hand, and a portal frame.
