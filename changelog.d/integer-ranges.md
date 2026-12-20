- New kinds `integer-ranges` and `integer-cases` (`Englib.Core.IntRange`). `integer-ranges`: an
  integer computation (add, sub, mul, neg, abs, min, max, division and remainder by a constant
  rounded toward zero, shifts, saturation) keeps every node within its declared type or range
  for every input within its range, by interval evaluation on the pieces of a tree of splits;
  state variables make it a loop whose ranges are an invariant, so no node overflows at any pass
  (theorems `Program.check_sound`, `Program.run_valid`). `integer-cases`: a table of cases over
  integer variables has exactly one case at every point of its domain (`Table.check_sound`).
  Python producers `integer_ranges_certificate`, `integer_cases_certificate`.
