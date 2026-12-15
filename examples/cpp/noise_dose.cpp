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

#include <iostream>

#include "englib.hpp"

int main(int argc, char** argv) {
  using englib::q;   // an exact fraction: q(90) is 90/1, q(1, 3) is 1/3
  const std::string image = argc > 1 ? argv[1] : "";
  englib::Json day = {{"kind", "noise-dose"}, {"country", "US"}, {"law", "29-cfr-1910-95"},
                      {"periods", {{{"level", q(90)}, {"hours", q(4)}},       // dBA, hours
                                   {{"level", q(95)}, {"hours", q(2)}}}}};
  englib::Json louder = {{"kind", "noise-dose"}, {"country", "US"}, {"law", "29-cfr-1910-95"},
                         {"periods", {{{"level", q(90)}, {"hours", q(4)}},
                                      {{"level", q(96)}, {"hours", q(2)}}}}};
  std::cout << day.dump() << "\n";
  auto results = englib::check_all({day, louder}, image);
  for (const englib::Result& r : results)
    std::cout << (r.ok ? "PROVED  " : "REFUSED ") << r.verdict << " " << r.error << "\n";
  return results[0].ok && !results[1].ok ? 0 : 1;   // the louder day must be refused
}
