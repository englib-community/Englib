- **New kind `stress-field`**: the stresses of a finite element result (three dimensions or plane, in NumPy
  files) against von Mises, Tresca, the greatest and least principal stress, or Drucker–Prager, at
  every point and **for every value of the load factors in their ranges**. The answer gives the
  peak, its point and its factors; a refusal gives the worst point and how many are above the limit.
  Python: `stress_field_certificate`, `stress_field_peak`.
