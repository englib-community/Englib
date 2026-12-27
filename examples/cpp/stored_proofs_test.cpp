// Tests of require and of the stored proofs of englib.hpp: every case of
// ../stored-proofs/cases.json, the guard with several types, and the four failures.
//
//   make stored_proofs_test && ./stored_proofs_test     (needs the checker, see englib.hpp)

#include <array>
#include <cmath>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

#include "englib.hpp"

namespace {

int failures = 0;

void expect(bool ok, const std::string& what) {
  if (ok) return;
  ++failures;
  std::cout << "FAILED: " << what << "\n";
}

/// Whether f throws an E.
template <class E, class F> bool throws(F f) {
  try {
    f();
  } catch (const E&) {
    return true;
  } catch (const std::exception& e) {
    std::cout << "another failure: " << e.what() << "\n";
  }
  return false;
}

const std::string samples = "../stored-proofs/";

double input(const englib::detail::Node& v) {
  if (v.text == "NaN") return std::numeric_limits<double>::quiet_NaN();
  if (v.text == "Infinity") return std::numeric_limits<double>::infinity();
  if (v.text == "-Infinity") return -std::numeric_limits<double>::infinity();
  return englib::detail::toDouble(v);
}

void cases() {
  using englib::detail::Node;
  const std::string text = englib::detail::readFile(samples + "cases.json", "cases.json");
  // The reader does not keep the values true and false, for which it has no use: here they are
  // taken from the text, in order.
  std::size_t at = 0;
  auto flag = [&](const std::string& key) {
    at = text.find("\"" + key + "\": ", at) + key.size() + 4;
    return text.compare(at, 4, "true") == 0;
  };
  int passed = 0, optional = 0;
  for (const Node& c : englib::detail::Reader(text).read().items) {
    const std::string file = c.at("file").string();
    const std::string subject = c.find("subject") ? c.at("subject").text : "";
    const bool read = flag("read");
    if (c.find("optional")) { ++optional; continue; }   // the network and the clauses
    const int before = failures;
    if (!read) {
      expect(throws<englib::StaleProof>([&] {
        englib::load_proof(samples + file, englib::Mode::Stored, subject);
      }), file + ": " + c.at("why").text);
    } else {
      const englib::Proof p = englib::load_proof(samples + file, englib::Mode::Stored, subject);
      for (const Node& call : c.at("calls").array()) {
        std::vector<double> x;
        for (const auto& r : p.domain()) x.push_back(input(call.at("inputs").at(r.name)));
        const bool inside = flag("inside");
        expect(p.covers(x) == inside, file + ": a call");
        expect(throws<englib::OutsideProof>([&] { p.require(x); }) != inside,
               file + ": require");
      }
    }
    passed += failures == before;
  }
  std::cout << passed << " cases passed, " << optional << " optional ones left out\n";
}

float twice(float flow, float vibration) { return 2 * (flow + vibration); }

void guards() {
  const englib::Proof p = englib::load_proof(samples + "pump.json", englib::Mode::Stored);
  const double past = 0.300000011920929;      // the double after the end, which rounds to it
  expect(!p.covers(0.5, past) && p.covers(0.5f, static_cast<float>(past)), "float and double");
  expect(p.guard(twice)(0.5, past) == 2 * (0.5f + 0.3f), "a double is rounded for a float");
  expect(p.guard([](auto a, auto b) { return a + b; })(1, 0) == 1, "a function with auto");
  expect(!p.covers(std::numeric_limits<float>::quiet_NaN(), 0.0f), "a float NaN");
  expect(p.covers(std::array<float, 2>{1, 0}) && p.covers(-0.0, 0), "a list, and -0");
  expect(!p.covers(-1e-45f, 0.0f), "the greatest float below 0");
  int calls = 0;
  auto count = p.guard([&calls](const std::vector<float>& x) { calls += 1; return x[0]; });
  expect(count({0.5f, 0.25f}) == 0.5f && calls == 1, "a vector");
  expect(throws<englib::OutsideProof>([&] { count({0.5f, 0.5f}); }) && calls == 1, "not called");
  std::function<double(double, double)> sum = [](double a, double b) { return a + b; };
  expect(p.guard({"flow", "vibration"}, sum)(1, 0) == 1, "a std::function, and names");
  expect(throws<std::invalid_argument>([&] { p.guard({"vibration", "flow"}, sum); }), "swapped");
  expect(throws<std::invalid_argument>([&] { p.require(0.5); }), "too few inputs");
  try {
    p.require(0.5, 0.4);
  } catch (const englib::OutsideProof& e) {
    expect(e.input == "vibration" && e.value == 0.4, "the fields of OutsideProof");
  }
  const englib::Proof beam = englib::load_proof(samples + "beam.json", englib::Mode::Stored);
  expect(beam.covers(25000L, 6.0L) && !beam.covers(25001ULL, 6.0L), "integers, long double");
}

void checker() {
  using englib::Json;
  auto day = [](const std::vector<double>& levels) {
    Json periods = Json::array();
    for (double level : levels) periods.push({{"level", level}, {"hours", 4}});
    return Json{{"kind", "noise-dose"}, {"country", "US"}, {"law", "29-cfr-1910-95"},
                {"periods", periods}};
  };
  expect(englib::require(day({90, 80})).verdict == "complies", "require");
  expect(throws<englib::NotProven>([&] { englib::require(day({100, 80})); }), "NotProven");
  expect(englib::require_file(samples + "beam.ec0b4cdea0a9.cert.json").ok, "require_file");
  const std::string bad = "../certificates/valid_stability_square_two_pins.json";
  expect(throws<englib::NotProven>([&] { englib::require_file(bad); }), "bad news");
  expect(englib::require_file(bad, englib::Verdict{"mechanism"}).ok, "expected bad news");
  try {
    englib::require(day({90}), englib::Verdict{"mechanism"});
    expect(false, "another verdict");
  } catch (const englib::NotProven& e) {
    expect(e.verdict == "complies", "the verdict of NotProven");
  }
  expect(englib::load_proof(samples + "pump.json", englib::Mode::Check).name() == "pump", "check");
  expect(Json(std::vector<double>{0.5, 2}).dump() == "[0.5,2]", "a vector as an array");
  // The other failures of the checker, in a program that cannot find it.
  setenv("ENGLIB_CHECK", "/nowhere/englib-check", 1);
  expect(throws<englib::CheckerMissing>([&] { englib::require(day({90})); }), "CheckerMissing");
  expect(throws<std::runtime_error>([&] { englib::check(day({90})); }), "as before");
  unsetenv("ENGLIB_MODE");
  expect(throws<englib::CheckerMissing>([&] { englib::load_proof(samples + "pump.json"); }),
         "without a mode, the checker runs");
  setenv("ENGLIB_MODE", "stored", 1);
  expect(englib::load_proof(samples + "pump.json").name() == "pump", "ENGLIB_MODE");
}

}  // namespace

int main() {
  cases();
  guards();
  checker();
  std::cout << (failures ? "some tests failed\n" : "all tests passed\n");
  return failures ? EXIT_FAILURE : EXIT_SUCCESS;
}
