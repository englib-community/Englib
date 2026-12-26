# Certificate formats

Englib reads many kinds of certificates, told apart by the `kind` field; they are listed below,
each with a page of its own in [`kinds/`](kinds/).

**Schemas.** Every kind has a JSON Schema, published on the website at
`https://englib-community.github.io/Englib/schemas/<kind>.schema.json` (the file names are in
[`schemas/`](../schemas/)). One combined schema covers every kind:
[`englib-certificate.schema.json`](../schemas/englib-certificate.schema.json). It reads `kind` and
applies the matching schema; a certificate without `kind` is a truss-equilibrium one. A producer
can use it to catch a malformed certificate before running the checker. A schema checks only the
shape (field names, types, sizes). Whether the claim is true is decided by the Lean checker.
Definitions shared by several kinds (an exact fraction `rat`, `vector`, `matrix`, `exponents`, a
polynomial `poly`) are written once, in
[`common.schema.json`](../schemas/common.schema.json), and referred to as
`common.schema.json#/$defs/<name>`; a validator resolves these references like the combined
schema's.

<!-- kinds:begin -->

The 464 kinds, by the field of the module that checks them. Each page gives the fields of the certificate, what the checker proves, and its error messages.
