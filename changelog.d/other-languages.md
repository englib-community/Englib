- **Stored proofs in C++, Rust, Java and TypeScript/JavaScript** ([other languages](docs/other-languages.md)): a
  program loads a proof that was made once with Python, and guards its function with it, so that the function
  runs only inside the proved ranges. It needs no Python, and in the mode `stored` no checker. Each language has its
  own form: any callable and `std::vector` in C++, tuples, slices and the trait `Inputs` in Rust, records in Java,
  typed names in TypeScript. The inputs are compared exactly, after rounding to the type that the function reads.
- One call that fails unless a certificate is proved: `englib::require` (C++), `require` (Rust, Java),
  `assertProved` (TypeScript). The failures are told apart: not proved, outside the proof, stale proof, checker
  missing. Code that caught the older, general errors of these languages still works.
- One call for a test that proves every stored proof of a folder again: `require_proofs`, `requireProofs`,
  `assertProofs`, and `englib_test_proofs` in CMake.
- Certificates can be written from `std::vector` and other lists (C++), arrays and slices (Rust), primitive arrays
  and records (Java), and typed arrays (TypeScript, where they were written as objects before). C++ refuses an
  integer above 2^63 − 1, which it wrote as a negative number before.
