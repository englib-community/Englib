- **Formats of machine learning** (`Englib.Core.Float`):
  - `bfloat16`, plus `e5m2` and `e4m3` from the OCP 8-bit Floating Point Specification (OFP8),
    Revision 1.0.
  - E4M3 rounds like a 4-bit binary format with emin −6, with its range cut at 448.
    `rounds_e4m3` proves that rounding meets its error model and stays at most 448 when `|x|` is.
  - `decodeE4M3_spec` proves that every E4M3 code decodes to a number of the format.
  - `float-error-bound` accepts `bfloat16` and `e5m2`.
- **Mixed precision in `relu-float-bounds`**, as accelerators run networks:
  - `"products"` takes `"exact"` or a format; `"format"` is the format of the sums.
  - `"output"` rounds each layer's output to a format, such as `binary16` or `e4m3`.
  - The model (`NeuralNet.Prec`) and its proof cover every combination. With one format the
    bounds are as before.
  - New examples:
    - tensor-core inference: exact products, `binary32` sums, `binary16` outputs;
    - outputs stored in `e4m3`;
    - refused: a claim too tight for the tensor-core run, and sums in `e4m3`.
- **Arrays in files**: the types `bfloat16`, `float8_e5m2` and `float8_e4m3fn`, named as in
  `ml_dtypes`, are read exactly from raw files or from NumPy files of a void type.
