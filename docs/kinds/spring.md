# Spring certificates

| `kind` | Claim |
|---|---|
| `"spring"` | the stress of a coil spring is allowed and its coils do not touch |

A certificate of kind `spring` gives
`force`, `coil`, `wire`, `turns`, `modulus`, `correction`, `allowed`, `room`.
Schema: [`schemas/spring.schema.json`](../../schemas/spring.schema.json); definitions:
`Englib/Mechanical/Machine/Spring.lean`, `Englib/Cert/Mechanical/Machine/Spring.lean`.

**What it proves**: the stress of a coil spring is allowed and its coils do not touch.

<!-- validity -->
**Range of validity** (`spring`). The numbers `modulus`, `correction`, `allowed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
