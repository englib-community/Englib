# Modal combination certificates

| `kind` | Claim |
|---|---|
| `"modal-combination"` | the SRSS or CQC combination of modal peaks lies between claimed bounds (each correlation bracketed exactly) |

A `modal-combination` certificate gives a `rule` (`"srss"` or `"cqc"`), for CQC a `damping`
ratio (the same for every mode) and the `frequencies` of the modes (any unit: only ratios
matter), and `responses`: for each quantity, an optional `name`, its `peaks` in each mode (with
their signs) and claimed bounds `upper` and `lower` (default 0) of the combined value. Schema:
[`schemas/modal-combination.schema.json`](../../schemas/modal-combination.schema.json); definitions:
`Englib/Core/Modes/Combination.lean`, `Englib/Cert/Core/Modes/Combination.lean`.

SRSS is `√(Σ rᵢ²)`. CQC is `√(Σᵢ Σⱼ ρᵢⱼ rᵢ rⱼ)` with Der Kiureghian's correlation
`ρ = 8 ζ² (1 + β) β^{3/2} / ((1 − β²)² + 4 ζ² β (1 + β)²)`, `β = ωⱼ / ωᵢ`. (Wilson, Der
Kiureghian and Bayo, Earthquake Eng. Struct. Dyn. 9 (1981) 187–194, Eq. (14), public on NRC
ADAMS ML060870067; general form: U.S. NRC Regulatory Guide 1.92, Rev. 3, Eq. (4)). The values are
irrational, so a certificate claims an interval. For CQC the checker brackets `√β` between
rationals (squares compared exactly), rounds each `ρ` outward to `10⁻¹²`, and takes the upper
bound of `ρ` where `rᵢ rⱼ ≥ 0` and the lower one elsewhere.

**What it proves** (`VerifiedModalCombination.mem`): `lower ≤ value ≤ upper`, the value being
the real SRSS or CQC combination. Also proved: `ρ(1) = 1`, `0 ≤ ρ ≤ 1`, and `ρ` is the same for
`β` and `1/β` (checks that the formula was copied right). Evidence: the peaks of each mode
(from a response spectrum), and that the rule estimates the peak of the total response (random
vibration theory). Close modes make SRSS wrong in both directions; CQC is then the rule to use.

**Messages** give the value: `responses[0] (base shear (kN)): the CQC value can be up to about
1725.112413, above the claimed upper 1296.14944`.
