CXX ?= g++
# __int128 (a GCC/Clang extension) is used for overflow-safe intermediates; no fused
# multiply-add, so the floating-point Riccati solve gives the same digits everywhere.
CXXFLAGS ?= -std=gnu++17 -O2 -Wall -Wextra -ffp-contract=off

warren_truss: warren_truss.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

noise_dose: noise_dose.cpp englib.hpp
	$(CXX) $(CXXFLAGS) -Wpedantic -o $@ $<

guarded_pump: guarded_pump.cpp englib.hpp
	$(CXX) $(CXXFLAGS) -Wpedantic -o $@ $<

stored_proofs_test: stored_proofs_test.cpp englib.hpp
	$(CXX) $(CXXFLAGS) -Wpedantic -o $@ $<

run: warren_truss
	./warren_truss 4

clean:
	rm -f warren_truss noise_dose guarded_pump stored_proofs_test warren_cpp.json warren_cpp_tampered.json warren_cpp_stability.json warren_cpp_assembly.json lyapunov_cpp.json \
	  ctlyapunov_cpp.json bounded_real_cpp.json bounded_real_ct_cpp.json bounded_real_cpp_tampered.json \
	  explicit_step_cpp.json explicit_step_cpp_tampered.json lyapunov_npy_cpp.json
	rm -rf arrays

.PHONY: run clean
