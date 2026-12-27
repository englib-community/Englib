- **New kind `few-tests-validation`** (`Englib.Core.Validation.FewTests`): a bound of a quantity, or of the
  error of a model, at every point of a box of inputs, from a few tests and an assumed range of slopes along
  each input (a trend, a greatest slope, or a mixture). The slopes are an assumption about reality, printed
  with every verdict; slopes that two tests contradict are refused. Proved: the bound holds on the whole domain
  (`Cert.VerifiedFewTests.le_high`, `low_le`, `error_le`); bounds on the partial derivatives give the
  assumption (`FewTests.HasSlopes.of_deriv`); a quantity that meets the assumption and all the tests always
  exists (`Cert.VerifiedFewTests.exists_fit`), and the bound is the best possible (`FewTests.exists_through`).
- With `groups`, the slopes are given along dimensionless groups, and the tests and the domain in physical
  quantities, so that a test at another scale counts.
- Python: `few_tests_certificate` writes the certificate or names the most useful next test
  (`FewTestsNotShown`); `few_tests_plan` says before any test how many are needed, and where;
  `few_tests_bounds` and `few_tests_range` give what the tests show. Example: `examples/python/few_tests.py`.
