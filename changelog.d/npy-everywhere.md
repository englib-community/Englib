- **Arrays in `.npy` files from every language.** The C++, Rust, Java, TypeScript and Fortran
  helpers write `float64` and `int64` arrays (one or two dimensions) to NumPy files and return
  the reference with its SHA-256 (`array_file`, `int_array_file`, `arrayFile`; SHA-256 from
  the standard library, or written out after FIPS 180-4 in C++, Rust and Fortran), and check
  certificates written to a folder (`check_files`). Python: `with_array_files(cert, folder)`
  moves every large array of any certificate to files, when a binary file holds its numbers
  exactly.
