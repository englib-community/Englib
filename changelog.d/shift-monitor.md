- **`conformal-shift-monitor`**: a new kind for a model in service: from the scores of reference
  items and of the items met in service, whether an alarm for a change is due and at which item.
  The betting rule (`restarting-ranks-v1`) is named and fixed, and the checker computes every
  rank, bet and wealth itself. Proved: for exchangeable items the probability that the rule
  *ever* raises an alarm is at most `risk` (`Cert.VerifiedShiftMonitor.false_alarm`), from
  Ville's inequality for ranks (`ShiftMonitor.mul_measure_raised_le`), with ties and rounding
  included. New modules `Core.Statistics.ShiftMonitor` and `Core.RankTree` (the rank of each item
  of a log among the earlier ones in near-linear time). Python: `ShiftMonitor` (item by item, in
  service), `shift_monitor_certificate`; example `examples/python/shift_monitor.py`.
