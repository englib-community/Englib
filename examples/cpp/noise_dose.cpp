// A compliance certificate from C++ with englib.hpp: a day of occupational noise under US law
// 29 CFR 1910.95, Table G-16 (the rule is in Englib, cited by clause; the country is a
// parameter). The same certificate as python/englib_cert's noise_dose_certificate.
//
//   make noise_dose && ./noise_dose [IMAGE]
//
// The checker is the container image IMAGE (for example
// ghcr.io/englib-community/englib-check:0.8.0) or ENGLIB_IMAGE, else ENGLIB_CHECK,
// ENGLIB_HOME/scripts/englib-check or englib-check on the PATH (see englib.hpp).
//
// "complies" means the hours and levels given meet the table as transcribed (not yet reviewed
// by a lawyer); it says nothing about the real exposure of a worker. See DISCLAIMER.md.
//
// It then tries the arrays in NumPy files: arraysInFiles writes explicit_step_cpp.json and
// lyapunov_npy_cpp.json here, with their arrays in arrays/, and a copy whose file does not
// match its SHA-256, which the checker must refuse.

#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <vector>

#include "englib.hpp"

// Arrays in NumPy files (array_file, int_array_file, check_files of englib.hpp). Returns whether
// sha256_hex gives the published SHA-256 of "" and of "abc", and the checker proves both
// certificates and refuses the one whose array file does not match its hash.
bool arraysInFiles(const std::string& image) {
  if (englib::sha256_hex("") !=
          "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ||
      englib::sha256_hex("abc") !=
          "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") {
    std::cout << "SHA-256 differs from its known values\n";
    return false;
  }
  const std::string dir = ".";
  // explicit-step: a chain of 4 unit masses joined and held at both ends by unit springs; the
  // upper triangle of its stiffness matrix as (row, column, value) triplets. Each row of |K|
  // adds up to at most 4, so the row bound proves any step below 1; the step is 1/2.
  const std::vector<double> mass = {1, 1, 1, 1};
  const std::vector<std::int64_t> rows = {0, 0, 1, 1, 2, 2, 3}, cols = {0, 1, 1, 2, 2, 3, 3};
  const std::vector<double> values = {2, -1, 2, -1, 2, -1, 2};
  englib::Json massRef = englib::array_file(dir, "arrays/explicit_step_mass.npy", mass);
  englib::Json stiffness = {
      {"rows", englib::int_array_file(dir, "arrays/explicit_step_rows.npy", rows)},
      {"cols", englib::int_array_file(dir, "arrays/explicit_step_cols.npy", cols)},
      {"values", englib::array_file(dir, "arrays/explicit_step_values.npy", values)}};
  englib::Json step = {{"kind", "explicit-step"}, {"step", 0.5}, {"mass", massRef},
                       {"stiffness", stiffness}};
  // A copy whose masses are in another file, given with the SHA-256 of the first one.
  englib::array_file(dir, "arrays/explicit_step_mass_tampered.npy", {1, 1, 1, 0.25});
  std::ifstream original(dir + "/arrays/explicit_step_mass.npy", std::ios::binary);
  const std::string bytes((std::istreambuf_iterator<char>(original)),
                          std::istreambuf_iterator<char>());
  englib::Json tampered = {{"kind", "explicit-step"}, {"step", 0.5},
                           {"mass", {{"file", "arrays/explicit_step_mass_tampered.npy"},
                                     {"sha256", englib::sha256_hex(bytes)}}},
                           {"stiffness", stiffness}};
  // dlti-lyapunov: the matrix A of the closed loop of warren_truss.cpp (lyapunov_cpp.json) in
  // a 2 x 2 file; its entries are dyadic fractions, which a double holds exactly.
  using englib::q;
  englib::Json lyapunov = {
      {"kind", "dlti-lyapunov"},
      {"A", englib::array_file(dir, "arrays/lyapunov_A.npy", {0.875, 0.5625, -0.25, 0.125},
                               {2, 2})},
      {"P", {{q(281, 108), q(85, 72)}, {q(85, 72), q(97, 48)}}},
      {"epsilon", q(1, 2)}, {"rho", q(1781, 1997)},
      {"L1", {{1, 0}, {q(255, 454), 1}}}, {"D1", {q(227, 108), q(4673, 5448)}},
      {"L2", {{1, 0}, {q(-51, 287), 1}}}, {"D2", {q(1435, 1997), q(869717, 1146278)}}};
  const std::vector<std::string> names = {"explicit_step_cpp.json", "lyapunov_npy_cpp.json",
                                          "explicit_step_cpp_tampered.json"};
  const englib::Json certs[] = {step, lyapunov, tampered};
  for (std::size_t i = 0; i < names.size(); ++i)
    std::ofstream(dir + "/" + names[i]) << certs[i].dump() << "\n";
  auto results = englib::check_files(dir, names, image);
  for (std::size_t i = 0; i < names.size(); ++i)
    std::cout << (results[i].ok ? "PROVED  " : "REFUSED ") << names[i] << " "
              << results[i].error << "\n";
  return results[0].ok && results[1].ok && !results[2].ok;
}

int main(int argc, char** argv) {
  // Numbers are read exactly: 90 is 90, a double 0.5 is 1/2, englib::q(1, 3) is 1/3.
  const std::string image = argc > 1 ? argv[1] : "";
  englib::Json day = {{"kind", "noise-dose"}, {"country", "US"}, {"law", "29-cfr-1910-95"},
                      {"periods", {{{"level", 90}, {"hours", 4}},       // dBA, hours
                                   {{"level", 95}, {"hours", 2}}}}};
  englib::Json louder = {{"kind", "noise-dose"}, {"country", "US"}, {"law", "29-cfr-1910-95"},
                         {"periods", {{{"level", 90}, {"hours", 4}},
                                      {{"level", 96}, {"hours", 2}}}}};
  std::cout << day.dump() << "\n";
  auto results = englib::check_all({day, louder}, image);
  for (const englib::Result& r : results)
    std::cout << (r.ok ? "PROVED  " : "REFUSED ") << r.verdict << " " << r.error << "\n";
  const bool arrays = arraysInFiles(image);
  return results[0].ok && !results[1].ok && arrays ? 0 : 1;   // the louder day: refused
}
