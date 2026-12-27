#!/usr/bin/env bash
# Run every Englib example and check expected outcomes.
#
#   examples/run_all.sh            # all languages that are installed
#   SKIP="java rust typescript" examples/run_all.sh
#
# Requires `lake exe cache get && lake build` at the repository root.
# Languages whose toolchain is missing are skipped (reported, not failed).
set -uo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export ENGLIB_HOME="$(cd "$HERE/.." && pwd)"
CHECK="$ENGLIB_HOME/scripts/englib-check"
SKIP="${SKIP:-}"
fail=0; summary=()

skip() { [[ " $SKIP " == *" $1 "* ]]; }
record() { summary+=("$1: $2"); if [[ "$2" == FAIL* ]]; then fail=1; fi; return 0; }

# 1. Certificate corpus: valid_* must verify, invalid_* must be rejected.
corpus_ok=PASS
while read -r line; do
  file=$(sed -E 's/.*"file":"([^"]*)".*/\1/' <<<"$line")
  ok=$([[ "$line" == *'"ok":true'* ]] && echo true || echo false)
  case "$(basename "$file")" in
    valid_*)   [[ $ok == true ]]  || { echo "expected VERIFIED: $file"; corpus_ok=FAIL; } ;;
    invalid_*) [[ $ok == false ]] || { echo "expected REJECTED: $file"; corpus_ok=FAIL; } ;;
  esac
done < <("$CHECK" --json "$HERE"/certificates/*.json)
record corpus "$corpus_ok"

# 2. Language examples (each exits 0 iff original verified and tampered rejected).
# The one-file helpers of each language (englib.hpp, englib.f90, englib/Englib.java, englib.rs,
# englib.ts) on the same noise-dose certificate: one day complies, a louder one is refused. Then
# a guarded function, and the tests of the stored proofs (stored-proofs/cases.json).
helper() {  # helper LANGUAGE COMMAND...
  if skip "$1"; then record "$1-helper" SKIPPED; return; fi
  local lang=$1; shift
  ( "$@" ) >/dev/null && record "$lang-helper" PASS || record "$lang-helper" FAIL
}
JBUILD="$(mktemp -d)"
command -v "${CXX:-g++}" >/dev/null && helper cpp bash -c \
  "cd '$HERE/cpp' && make -s noise_dose guarded_pump stored_proofs_test && ./noise_dose \
   && ./guarded_pump && ./stored_proofs_test"
command -v "${FC:-gfortran}" >/dev/null && helper fortran bash -c \
  "cd '$HERE/fortran' && make -s FC='${FC:-gfortran}' noise_dose guarded_pump stored_proofs_test \
   stored_proofs_fast && ./noise_dose && ./guarded_pump && ./stored_proofs_test \
   && ./stored_proofs_fast"
command -v javac >/dev/null && helper java bash -c \
  "cd '$HERE/java' && javac -Xlint:all -Werror -d '$JBUILD' englib/Englib.java NoiseDose.java \
      GuardedPump.java StoredProofsTest.java && java -cp '$JBUILD' NoiseDose \
   && java -cp '$JBUILD' GuardedPump && java -cp '$JBUILD' StoredProofsTest"
command -v cargo >/dev/null && helper rust bash -c \
  "cd '$HERE/rust' && cargo run -q --release --bin noise_dose \
   && cargo run -q --release --bin guarded_pump && cargo test -q --release"
command -v node >/dev/null && helper typescript bash -c \
  "cd '$HERE/typescript' && node noise_dose.ts && node guarded_pump.ts \
   && node --test stored_proofs.test.ts"
rm -rf "$JBUILD"

if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 warren_truss.py 4 >/dev/null) && record python PASS || record python FAIL
else record python SKIPPED; fi

if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 truss_stability.py >/dev/null) && record python-stability PASS || record python-stability FAIL
else record python-stability SKIPPED; fi

if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 lyapunov.py >/dev/null) && record python-lyapunov PASS || record python-lyapunov FAIL
  (cd "$HERE/python" && python3 lyapunov_continuous.py >/dev/null) && record python-ctlyapunov PASS || record python-ctlyapunov FAIL
  (cd "$HERE/python" && python3 pipe_network.py >/dev/null) && record python-pipes PASS || record python-pipes FAIL
  (cd "$HERE/python" && python3 truss_design.py >/dev/null) && record python-design PASS || record python-design FAIL
  (cd "$HERE/python" && python3 dc_power_flow.py >/dev/null) && record python-dcflow PASS || record python-dcflow FAIL
  (cd "$HERE/python" && python3 vibration.py >/dev/null) && record python-vibration PASS || record python-vibration FAIL
  (cd "$HERE/python" && python3 forced_vibration.py >/dev/null) && record python-forced PASS || record python-forced FAIL
  (cd "$HERE/python" && python3 frequency_response.py >/dev/null) && record python-frequency_response PASS || record python-frequency_response FAIL
  (cd "$HERE/python" && python3 critical_speeds.py >/dev/null) && record python-critical_speeds PASS || record python-critical_speeds FAIL
  (cd "$HERE/python" && python3 linkage.py >/dev/null) && record python-linkage PASS || record python-linkage FAIL
  (cd "$HERE/python" && python3 linkage_forces.py >/dev/null) && record python-linkage-forces PASS || record python-linkage-forces FAIL
  (cd "$HERE/python" && python3 coupler_curve.py >/dev/null) && record python-coupler-curve PASS || record python-coupler-curve FAIL
  (cd "$HERE/python" && python3 vibration_decay.py >/dev/null) && record python-decay PASS || record python-decay FAIL
  (cd "$HERE/python" && python3 cash_flow.py >/dev/null) && record python-cash_flow PASS || record python-cash_flow FAIL
  (cd "$HERE/python" && python3 k_eff.py >/dev/null) && record python-k-eff PASS || record python-k-eff FAIL
  (cd "$HERE/python" && python3 nuclear_validation.py >/dev/null) && record python-nuclear-validation PASS || record python-nuclear-validation FAIL
  (cd "$HERE/python" && python3 nuclear_plant.py >/dev/null) && record python-nuclear-plant PASS || record python-nuclear-plant FAIL
  (cd "$HERE/python" && python3 worker_dose.py >/dev/null) && record python-worker-dose PASS || record python-worker-dose FAIL
  (cd "$HERE/python" && python3 mesh_study.py >/dev/null) && record python-mesh-study PASS || record python-mesh-study FAIL
  (cd "$HERE/python" && python3 surrogate_bounds.py >/dev/null) && record python-surrogate-bounds PASS || record python-surrogate-bounds FAIL
  (cd "$HERE/python" && python3 cardiac_verification.py >/dev/null) && record python-cardiac PASS || record python-cardiac FAIL
  (cd "$HERE/python" && python3 cardiac_published_studies.py >/dev/null) && record python-cardiac-published PASS || record python-cardiac-published FAIL
  (cd "$HERE/python" && python3 cardiac_bath_verification.py >/dev/null) && record python-cardiac-bath PASS || record python-cardiac-bath FAIL
  (cd "$HERE/python" && python3 cardiac_activation.py >/dev/null) && record python-cardiac-activation PASS || record python-cardiac-activation FAIL
  (cd "$HERE/python" && python3 cardiac_map_validation.py >/dev/null) && record python-cardiac-map PASS || record python-cardiac-map FAIL
  (cd "$HERE/python" && python3 niederer_benchmark.py >/dev/null) && record python-niederer PASS || record python-niederer FAIL
  (cd "$HERE/python" && python3 cardiac_cohort_mesh_study.py >/dev/null) && record python-cardiac-cohort PASS || record python-cardiac-cohort FAIL
  (cd "$HERE/python" && python3 guccione_material_test.py >/dev/null) && record python-guccione PASS || record python-guccione FAIL
  (cd "$HERE/python" && python3 guccione_uniaxial_test.py >/dev/null) && record python-guccione-uniaxial PASS || record python-guccione-uniaxial FAIL
  (cd "$HERE/python" && python3 cardiac_credibility_plan.py >/dev/null) && record python-cardiac-credibility PASS || record python-cardiac-credibility FAIL
  (cd "$HERE/python" && python3 validation_comparison.py >/dev/null) && record python-validation-comparison PASS || record python-validation-comparison FAIL
  (cd "$HERE/python" && python3 equilibrium.py >/dev/null) && record python-equilibrium PASS || record python-equilibrium FAIL
  (cd "$HERE/python" && python3 digital_controller.py >/dev/null) && record python-digital_controller PASS || record python-digital_controller FAIL
  (cd "$HERE/python" && python3 daily_usage.py >/dev/null) && record python-daily-usage PASS || record python-daily-usage FAIL
  (cd "$HERE/python" && python3 claims_beside_code.py >/dev/null) && record python-claims PASS || record python-claims FAIL
  (cd "$HERE/python" && python3 plate_torsion_angle.py >/dev/null) && record python-torsion-angle PASS || record python-torsion-angle FAIL
  (cd "$HERE/python" && python3 plate_rod_channel.py >/dev/null) && record python-rod-channel PASS || record python-rod-channel FAIL
  (cd "$HERE/python" && python3 brick_source_block.py >/dev/null) && record python-brick-block PASS || record python-brick-block FAIL
  (cd "$HERE/python" && python3 tri_angle_torsion.py >/dev/null) && record python-tri-angle PASS || record python-tri-angle FAIL
  (cd "$HERE/python" && python3 dimension_chain_shaft.py >/dev/null) && record python-dimension-chain PASS || record python-dimension-chain FAIL
  (cd "$HERE/python" && python3 circuit_topology_building.py >/dev/null) && record python-circuit-topology PASS || record python-circuit-topology FAIL
  (cd "$HERE/python" && python3 flow_network_plant.py >/dev/null) && record python-flow-network PASS || record python-flow-network FAIL
  (cd "$HERE/python" && python3 logic_schematic_adder.py >/dev/null) && record python-logic-schematic PASS || record python-logic-schematic FAIL
  (cd "$HERE/python" && python3 model_references_house.py >/dev/null) && record python-model-references PASS || record python-model-references FAIL
  (cd "$HERE/python" && python3 feature_control_bracket.py >/dev/null) && record python-feature-control PASS || record python-feature-control FAIL
  (cd "$HERE/python" && python3 spice_filter.py >/dev/null) && record python-spice PASS || record python-spice FAIL
  (cd "$HERE/python" && python3 logic_schematic_counter4.py >/dev/null) && record python-yosys-counter PASS || record python-yosys-counter FAIL
  (cd "$HERE/python" && python3 logic_equivalence_adders.py >/dev/null) && record python-logic-equivalence PASS || record python-logic-equivalence FAIL
  (cd "$HERE/python" && python3 logic_equivalence_counters.py >/dev/null) && record python-seq-equivalence PASS || record python-seq-equivalence FAIL
  (cd "$HERE/python" && python3 logic_arithmetic_multipliers.py >/dev/null) && record python-logic-arithmetic PASS || record python-logic-arithmetic FAIL
  (cd "$HERE/python" && python3 logic_property_alarm_counter.py >/dev/null) && record python-logic-property PASS || record python-logic-property FAIL
  (cd "$HERE/python" && python3 sparse_system_plate.py >/dev/null) && record python-sparse-system PASS || record python-sparse-system FAIL
else record python-lyapunov SKIPPED; fi

if ! skip octave && command -v octave >/dev/null; then
  (cd "$HERE/matlab" && octave --no-gui --quiet daily_usage.m) && record octave PASS || record octave FAIL
  (cd "$HERE/matlab" && octave --no-gui --quiet --eval guarded_pump >/dev/null \
   && octave --no-gui --quiet --eval englib_test && octave --no-gui --quiet --eval "englib_test('python')") \
   && record octave-tests PASS || record octave-tests FAIL
else record octave SKIPPED; fi

if ! skip cpp && command -v "${CXX:-g++}" >/dev/null; then
  (cd "$HERE/cpp" && make -s warren_truss && ./warren_truss 4 >/dev/null) && record cpp PASS || record cpp FAIL
else record cpp SKIPPED; fi

if ! skip fortran && command -v "${FC:-gfortran}" >/dev/null; then
  (cd "$HERE/fortran" && make -s FC="${FC:-gfortran}" warren_truss && ./warren_truss 4 >/dev/null) && record fortran PASS || record fortran FAIL
else record fortran SKIPPED; fi

if ! skip java && command -v java >/dev/null; then
  (cd "$HERE/java" && java WarrenTruss.java 4 >/dev/null) && record java PASS || record java FAIL
else record java SKIPPED; fi

if ! skip rust && command -v cargo >/dev/null; then
  (cd "$HERE/rust" && cargo run -q --release -- 4 >/dev/null) && record rust PASS || record rust FAIL
else record rust SKIPPED; fi

if ! skip typescript && command -v node >/dev/null; then
  (cd "$HERE/typescript" && node warren_truss.ts 4 >/dev/null) && record typescript PASS || record typescript FAIL
else record typescript SKIPPED; fi

printf '%s\n' "${summary[@]}"
exit $fail
