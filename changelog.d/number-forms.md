- Numbers in certificates: wherever a certificate gives an exact fraction, it may now write a
  JSON number (`0.1`, `-2.5e3`: its exact decimal value, nothing rounded) or a string `"n/d"`
  as well as `{"num": n, "den": d}`, in every kind (`Englib.Cert.RatLit.fromJson?`, at most
  `maxDecimalPlaces` decimal places). The shared schema `rat` accepts the three forms.
- Producers write the short forms: Python (`fraction_text`, used by every producer;
  `read_fraction` reads any form; `compact` converts a certificate), and the one-file helpers
  for C++, Rust, Java, TypeScript and Fortran, which now also take floating-point numbers
  (written as a decimal that gives the same number back, read exactly). The example
  certificates, documentation pages and slides use the short forms (the example certificates
  are about a third smaller).
- Roadmap: arrays in a file beside the certificate, and proofs about floating-point rounding.
- The object form `{"num": n, "den": d}` is deprecated: it is still read, so that older
  certificates stay checkable, but the schemas mark it `deprecated` and nothing writes it.
