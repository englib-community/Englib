FC = gfortran
# 128-bit integers (gfortran, flang, ifx) make the 64-bit rationals overflow-safe; no fused
# multiply-add, so the floating-point Riccati solve gives the same digits everywhere.
FFLAGS ?= -std=f2018 -O2 -Wall -Wextra -ffp-contract=off

warren_truss: warren_truss.f90
	$(FC) $(FFLAGS) -o $@ $<

noise_dose: englib.f90 noise_dose.f90
	$(FC) $(FFLAGS) -o $@ englib.f90 noise_dose.f90

run: warren_truss
	./warren_truss 4

clean:
	rm -f warren_truss noise_dose *.mod *.json
	rm -rf arrays

.PHONY: run clean
