- **Arrays from `.npy` and raw files are read in binary form.** A referenced array is no longer
  written out as JSON text and parsed again. It stays a view of the file's bytes (`Json.blob`),
  and its elements are read one at a time straight into the numbers a kind keeps. Kinds now
  take the certificate's JSON value (`KindCheck.json`, `verify…OfJson`). The meaning of every
  kind is unchanged.
  On a certificate with 377 228 stiffness entries in `.npy` files, the checker's peak memory
  falls from 141 MB to 87 MB, at the same CPU time. The `explicit-step` example has a variant
  with its arrays in NumPy files.
