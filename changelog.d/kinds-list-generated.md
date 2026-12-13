- Documentation: the list of kinds in `docs/certificate-kinds.md` is generated
  (`scripts/kinds_index.py`): all 185 kinds instead of 150, each linked to its page, with the
  Python examples that call one of its producers. The producer table of `englib_cert` is more
  exact: a producer is found through the private helpers it calls, and a field name such as
  `"tolerance"` no longer makes a function look like a `tolerance` producer.
