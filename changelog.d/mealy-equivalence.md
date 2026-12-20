- New kind `mealy-equivalence`: two deterministic Mealy machines give the same outputs on every
  sequence of inputs (`equivalent`), or the right one does on every sequence the left one allows
  (`conforms`, for an implementation against its specification). The certificate is a relation
  between their states, closed under every input with equal outputs, checked in one step per
  pair and input (`Englib.Core.Mealy`; theorems `Mealy.Relation.equivalent` and
  `Mealy.Relation.conforms`). A refusal gives a shortest sequence of inputs that tells the
  machines apart. Python producer `mealy_equivalence_certificate`; example `mealy_crossing.py`.
