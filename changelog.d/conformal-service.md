- **`conformal-groups`**: a new kind: prediction sets calibrated in each class or operating region,
  with coverage at least `1 − α` proved within each group, for groups of any random size
  (`Cert.CalibratedGroup.coverage`). New module `Core.Statistics.ConformalGroups`.
- **`conformal-alarm`**: a new kind: an alarm for single unusual inputs; an input like the
  calibration ones raises it with probability at most `α`, within each group
  (`Cert.CalibratedGroup.false_alarm`).
- **`conformal-risk-control`**: a new kind (arXiv:2208.02814): the parameter chosen from the losses
  of calibration items keeps the expected loss of a new item at most `α`
  (`Cert.VerifiedRiskControl.risk_control`). New module `Core.Statistics.RiskControl`. The common
  step of these proofs is `Statistics.exchangeable_integral_nonneg` (`Core.Statistics.Exchangeable`).
  Python: `conformal_groups_certificate`, `conformal_alarm_certificate`,
  `conformal_risk_control_certificate`, `group_threshold`; example
  `examples/python/conformal_service.py`.
