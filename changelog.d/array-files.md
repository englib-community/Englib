- **Arrays in files beside a certificate** (`Englib.Cert.Arrays`): wherever a certificate gives
  an array of numbers, it may give `{"file": "w.npy", "sha256": "..."}` instead. The file is a
  NumPy `.npy` file, or raw little-endian data with `dtype` and `shape`. Element types are
  `float16`, `float32`, `float64` and integers of 8 to 64 bits. Every value is read exactly,
  and nothing is rounded to a decimal.
- The checker refuses a file unless its SHA-256 matches, then checks the certificate as if the
  array were written in its place. A 1000 × 1000 `float32` matrix takes 4 MB instead of 20 MB of
  JSON.
- `Float.Binary.decode` reads the binary interchange encodings of IEEE 754-2019 (clause 3.4).
  `decode_spec` proves that every value it gives is a finite number of the format.
- Python: `array_file` writes `.npy` files without NumPy, `resolve` reads them as the checker
  does, and `check(..., base=folder)` checks certificates that refer to files.
- New example: `relu-float-bounds` with its float32 weights in `.npy` files. A changed file is
  refused.
