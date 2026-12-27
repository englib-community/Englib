// A small neural network watches a pump. It was proved once, with Python, that inside the ranges
// flow 0 to 1 and vibration 0 to 0.3 it never raises the alarm; the proof is stored in
// ../stored-proofs/pump.json. This program guards the network with it: a call outside these ranges
// is refused, because nothing is proved there. See docs/other-languages.md.
//
//   make guarded_pump && ./guarded_pump
//
// The proof is about this network with each product and each sum rounded to float. A compiler that
// joins a product and a sum in one operation, as GCC does by default with -march=native, computes
// something else than what was proved: the Makefile says -ffp-contract=off. That the network is an
// accurate model of the pump is another question. See DISCLAIMER.md.

#include <algorithm>
#include <cstdlib>
#include <iostream>

#include "englib.hpp"

struct Answer {
  float normal, alarm;   // the greater one wins
};

Answer network(float flow, float vibration) {
  const float a = std::max(0.0f, 2 * flow - vibration + 0.5f);
  const float b = std::max(0.0f, -flow + 3 * vibration - 0.25f);
  return {-a + 0.5f * b + 3.5f, a + 2 * b - 2};
}

int main() {
  // Mode::Stored trusts the files; without it, load_proof runs the checker on them once.
  const englib::Proof pump = englib::load_proof("../stored-proofs/pump.json", englib::Mode::Stored);
  const auto answer = pump.guard({"flow", "vibration"}, network);

  const Answer y = answer(0.5f, 0.2f);
  std::cout << pump.claim() << ": " << y.normal << " > " << y.alarm << "\n";
  try {
    answer(0.5f, 0.4f);
  } catch (const englib::OutsideProof& e) {
    std::cout << e.what() << "\n";
    return y.normal > y.alarm ? EXIT_SUCCESS : EXIT_FAILURE;
  }
  return EXIT_FAILURE;   // the call outside was not refused
}
