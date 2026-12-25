- **bfloat16, defined by its use** (`Englib.Core.Float`): `Binary.bfloat16_decode` proves that
  the 16 bits of a `bfloat16` encoding decode to the number they give as the upper half of a
  `binary32` encoding. `bfloat16_isFloat_binary32`: every `bfloat16` number is a `binary32`
  number; `bfloat16_mul_isFloat_binary32`: so is the product of two, unless it is not zero and
  below `2^(−134)`, which justifies exact products accumulated in `binary32` (on hardware
  that keeps `binary32` subnormal numbers).
  `bfloat16_roundRaw_err`: rounding to nearest, ties to even, errs by at most
  `2^(−8) |x| + 2^(−134)`. `roundRaw_eq_self`: rounding keeps the numbers of the format.
- **`relu-float-bounds` with subnormal results flushed to zero**: new optional field
  `"subnormals"` (`"keep"`, the default, or `"flush"`, as Cloud TPUs do in `bfloat16`); the
  least positive normal number of each format joins its absolute error.
  `Cert.rounds_fmtOfName_flush` and `Cert.rounds_fmtOfName_e4m3_flush` prove that flushing
  hardware meets this model. Python:
  `relu_float_bounds(..., subnormals="flush")`; new example `examples/python/bfloat16_net.py`
  (`bfloat16` weights, exact products, `binary32` sums, `bfloat16` outputs; refused: the same
  bounds with sums in `bfloat16`).
- The clauses of the OCP 8-bit Floating Point Specification cited for `E5M2` and `E4M3` are now
  5.1 (the formats and Table 1), not 4.2.
