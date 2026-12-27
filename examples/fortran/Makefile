FC = gfortran
# 128-bit integers (gfortran, flang, ifx) make the 64-bit rationals overflow-safe; no fused
# multiply-add, so the floating-point Riccati solve gives the same digits everywhere.
FFLAGS ?= -std=f2018 -O2 -Wall -Wextra -ffp-contract=off

warren_truss: warren_truss.f90
	$(FC) $(FFLAGS) -o $@ $<

noise_dose: englib.f90 noise_dose.f90
	$(FC) $(FFLAGS) -o $@ englib.f90 noise_dose.f90

guarded_pump stored_proofs_test: %: englib.f90 %.f90
	$(FC) $(FFLAGS) -o $@ $^

# The same tests with the options that let a compiler assume that there is no NaN, and a processor
# read tiny numbers as 0: the checks of the ranges must not depend on them.
stored_proofs_fast: englib.f90 stored_proofs_test.f90
	$(FC) -Ofast -o $@ $^

run: warren_truss
	./warren_truss 4

clean:
	rm -f warren_truss noise_dose guarded_pump stored_proofs_test stored_proofs_fast *.mod *.json
	rm -rf arrays

.PHONY: run clean
