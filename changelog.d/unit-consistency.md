- New kind `unit-consistency` (`Englib.Core.UnitCheck`): every equation of a program has the
  same dimension on both sides, and every coefficient is exactly the conversion its units
  require (times the physical constant the term stands for), or within a stated relative error
  for a rounded literal (theorem `Term.physical`). Units from the SI Brochure, 9th edition,
  version 4.01 (Tables 2, 4, 7 and 8), with exact sizes `q · πᵉ`; certificates may declare
  further units and base units. Python producer `unit_consistency_certificate`, `unit_factor`.
