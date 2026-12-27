# Scale models: similitude and the prediction for the prototype

| `kind` | Claim |
|---|---|
| `"similitude"` | the model and the prototype have the same value of every matched group, and the prediction gives the prototype the model's value of the group that holds the measured quantity |

A scale model predicts the prototype when both have the same values of the dimensionless groups
of the phenomenon (Buckingham 1914, <https://doi.org/10.1103/PhysRev.4.345>): the law that
relates the groups is the same at both scales, so a group measured on the model has the same
value on the prototype. The certificate gives the `quantities` and a complete set of `groups`
(checked as in [`pi-groups`](pi-groups.md)), the values on the `model` (every quantity) and on
the `prototype` (all but the `target`, the quantity measured on the model), each in its
quantity's unit.

The checker requires the target to be in one group only (a complete set can always be chosen
so). It checks that every other group has exactly the same value on the model and on the
prototype, except the groups listed in `unmatched`, and computes the `prediction` of the target
for the prototype from the group that holds it when that group has integer exponents and the
target the exponent ±1; otherwise the prediction must be given, and is checked exactly. Values
are converted to coherent SI units exactly; a unit whose size involves `π` is refused for a
value.

What is proved (`VerifiedSimilitude.prediction`): if the physics relates the groups so that the
target's group is a function of the matched groups, the same function for the model and the
prototype, then a prototype with the certificate's values has the predicted target. What is not:
that law, and the list of quantities, are evidence; so is the claim that an unmatched group does
not matter. Ship models towed at the Froude number of the ship cannot match its Reynolds number
in water, which is why tanks correct for friction separately; such a partial similarity is
declared by listing the Reynolds number in `unmatched`, and the evidence named.

The Python producer is `similitude_certificate`.

**Inputs refused**: no quantity.
