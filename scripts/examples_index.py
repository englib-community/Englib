#!/usr/bin/env python3
"""Write docs/examples-by-problem.md: every Python example, grouped by engineering topic.

    python3 scripts/examples_index.py            # rewrite the page
    python3 scripts/examples_index.py --check    # fail if the page is out of date, or an
                                                 # example is missing from GROUPS below

Each line is the question the example answers, taken from the first paragraph of its
docstring (up to the first "?"). Examples whose docstring does not start with a question get a
question in QUESTIONS below. A new example must be added to one group in GROUPS.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples" / "python"
PAGE = ROOT / "docs" / "examples-by-problem.md"

GROUPS: list[tuple[str, list[str]]] = [
    ("Start here", ["daily_usage", "warren_truss"]),
    ("Beams, columns, frames and trusses", [
        "robust_margins_beam", "joists", "combinations", "beam_frame", "space_frame",
        "polygon_section", "rc_interaction", "modal_combination", "formula_cases", "concrete_section",
        "buckling", "buckling_column_modes", "buckling_sway", "buckling_mast_sway",
        "buckling_tower", "plastic_collapse", "capacity", "truss_design", "truss_stability",
        "equilibrium", "storeys", "cable", "robust_silo", "vessel", "robust_fire_steel",
        "robust_thermal_stress", "plate_torsion_angle", "mode_frequencies_frame",
        "frequency_bands_frame", "trajectory_tower"]),
    ("Foundations, soil and slopes", [
        "footing", "retaining_wall", "robust_slope", "network_seepage"]),
    ("Pipes, pumps, tanks and water", [
        "robust_pipe", "root", "pipe_loss", "pipe_network", "equations_reservoirs",
        "pump_exchanger", "robust_pump_curve", "robust_pump_chart", "root_pump_curve",
        "root_fan_chart", "robust_orifice", "root_jet_angle", "design_code_gas_pipe",
        "trajectory_tank", "flow_network_plant", "irrigation", "runoff"]),
    ("Heating, buildings and comfort", [
        "heat_loss", "robust_uvalue", "network_wall", "robust_insulation", "robust_heat_pump",
        "trajectory_house", "root_roof", "robust_co2", "reverberation", "ramp",
        "robust_roof_pitch", "clash", "model_references_house", "bill"]),
    ("Steam, turbines and heat exchangers", [
        "water", "boiler", "turbine", "wet_steam", "wet_turbine", "robust_lmtd"]),
    ("Machines and mechanical parts", [
        "robust_shaft", "robust_vonmises", "joint_group", "bearing", "spring", "fatigue",
        "crack", "robust", "thermal_shock", "robust_hall_petch", "tolerance", "robust_stackup",
        "robust_slider_crank", "robust_crane", "motion_profile", "robust_cutting", "conveyor",
        "robust_belt", "robust_noise"]),
    ("Vibration", [
        "vibration", "vibration_decay", "forced_vibration", "robust_frequency",
        "robust_resonance", "trajectory_spring", "trajectory_stiff_mount"]),
    ("Electrical power and wiring", [
        "cables", "robust_cable_drop", "circuit", "ac_grid", "dc_power_flow",
        "equations_power_flow", "circuit_topology_building", "pv_string", "robust_solar_peak",
        "storage", "robust_power_factor", "robust_split", "potential_network"]),
    ("Electronics", [
        "divider", "robust_divider", "robust_led", "robust_rc_filter", "amplifier",
        "robust_bridge", "spice_filter", "landauer"]),
    ("Logic circuits", [
        "logic", "logic_schematic_adder", "logic_schematic_counter4",
        "logic_equivalence_adders", "logic_equivalence_counters",
        "logic_arithmetic_multipliers", "logic_property_alarm_counter"]),
    ("Control", [
        "pid", "robust_overshoot", "robust_settling", "robust_servo", "drift",
        "digital_controller", "lyapunov", "lyapunov_continuous", "sos_lyapunov", "sos_region",
        "hinf", "h2", "lqr_servo", "servo_tracking", "small_gain",
        "feedback_linearization", "sliding_mode",
        "passivity", "invariant_ellipsoid", "dwell_time", "sector"]),
    ("Cars", [
        "braking", "robust_braking", "following", "grade", "robust_ev_range",
        "robust_rollover", "trajectory_suspension"]),
    ("Aircraft and satellites", [
        "weight_balance", "stall", "robust_stall", "robust_bank_turn", "robust_breguet",
        "torsion_box", "combinations_frame", "root_kepler"]),
    ("Ships", [
        "floating", "robust_ship", "robust_righting_arm", "draught", "deadweight",
        "robust_mooring", "robust_propulsion"]),
    ("Chemical and food processes", [
        "chemical_equilibrium", "flash", "column", "robust_reactor", "robust_arrhenius",
        "robust_yield", "sterilization", "robust_sterilize", "lp_optimal"]),
    ("Biotechnology and health", [
        "aeration", "robust_fermenter", "robust_monod", "root_monod", "pcr", "scaffold",
        "dosing", "robust_infusion", "robust_dialysis", "robust_defibrillator",
        "robust_cantilever", "robust_debye"]),
    ("Environment and waste", [
        "robust_plume", "robust_discharge", "hazard", "remediation", "recycling", "compost",
        "biogas", "robust_digester", "robust_sludge", "sprayer", "robust_sprayer"]),
    ("Nuclear and radiation", [
        "k_eff", "nuclear_validation", "nuclear_plant", "robust_decay_heat", "trajectory_pool",
        "robust_decay", "robust_shield", "worker_dose", "plate_rod_channel",
        "plate_error_diffusion", "plate_error_reflector", "brick_source_block"]),
    ("Reliability, risk and quality", [
        "fault_tree_cooling", "fault_tree_voting", "risk", "risk_reserve", "sampling",
        "robust_capability"]),
    ("Surveying and drawings", [
        "parcel_area", "robust_parcel", "robust_heron", "traverse", "contour",
        "robust_slope_distance", "robust_survey_height", "robust_triangle_angle",
        "dimension_chain_shaft", "feature_control_bracket"]),
    ("Materials, light and thin films", [
        "ald", "robust_ald", "bragg", "robust_refraction"]),
    ("Communications", [
        "fibre", "robust_fibre", "robust_link", "robust_shannon", "erlang"]),
    ("Money, projects and planning", [
        "robust_budget", "robust_pert", "schedule", "break_even", "cash_flow", "robust_npv",
        "root_irr", "loan", "robust_mortgage", "robust_real_return", "robust_ore", "lp_blend",
        "waiting_line", "route"]),
    ("How wrong can a computer model be?", [
        "linear_system", "sparse_system_plate", "bar_error_heated_rod", "plate_error_heat",
        "tri_angle_torsion"]),
    ("Several fields at once", ["new_checks_by_field"]),
]

# Questions for examples whose docstring does not start with one.
QUESTIONS = {
    "daily_usage": "Everyday checks in a few lines each: a beam, a column, a pipe, a frame, a "
                   "tank, power plants",
    "warren_truss": "Is a Warren truss in balance? From a solver to a checked certificate, in "
                    "Python, C++, Fortran, Java, Rust and TypeScript",
    "beam_frame": "Are these beams and plane frames in balance and strong enough?",
    "concrete_section": "Is a reinforced concrete section strong enough in bending?",
    "truss_design": "Is a truss design in balance, with every member strong enough and safe "
                    "from buckling?",
    "truss_stability": "Can a truss carry every load, or is it a mechanism?",
    "equilibrium": "Do the loads and reactions of a 3D frame balance?",
    "storeys": "How far does a building move when it is pushed sideways?",
    "cable": "Is the cable of a small suspension bridge strong enough?",
    "pipe_loss": "How much head does a pipe lose with turbulent flow?",
    "pipe_network": "Do the flows and heads of a water network balance?",
    "pump_exchanger": "Does a pump suit its pipes, and a heat exchanger its duty?",
    "footing": "Can the ground carry a footing, and how far does it sink?",
    "hazard": "Is soil that a child might eat safe enough (hazard index)?",
    "heat_loss": "Does the heating of a small building cover its heat losses?",
    "spring": "Is the coil spring of a valve right?",
    "fatigue": "Does a metal part survive its repeated loads?",
    "joint_group": "Do four bolts carry a force that is away from their centre?",
    "tolerance": "Is the gap between a shaft and its parts right for every tolerance?",
    "vibration": "Are the natural frequencies high enough?",
    "vibration_decay": "How fast do free vibrations die out?",
    "forced_vibration": "Does a machine on an elastic foundation shake too much?",
    "circuit": "Are the currents and voltages of a circuit right, in DC and AC?",
    "ac_grid": "Is the solution of a small AC grid right?",
    "dc_power_flow": "Do the power flows of a transmission grid stay within the line limits?",
    "storage": "Do solar panels and a battery cover a short winter day?",
    "amplifier": "Does an amplifier have a gain of about 10?",
    "logic": "Do two ways of building a logic circuit give the same outputs?",
    "pid": "Does a controller hold a mass on a spring and a damper?",
    "drift": "How far can a controlled machine drift from its target?",
    "digital_controller": "Is a digital controller stable as built, with its delay and "
                          "rounding?",
    "lyapunov": "Is a system that moves in steps stable?",
    "lyapunov_continuous": "Is a system that moves continuously stable?",
    "sos_region": "Where is a nonlinear system stable (a softening spring near rest), and is a "
                  "system that moves in steps with polynomial updates stable?",
    "sos_lyapunov": "Is a nonlinear system (polynomial forces, a hardening spring) stable, and "
                    "how far can its states go?",
    "hinf": "How much can a disturbance shake a system (its H-infinity gain)?",
    "h2": "How much does a system shake under random forces (its H2 norm)?",
    "lqr_servo": "How far from the best is the gain of a position servo (LQR)?",
    "servo_tracking": "How far can a position servo lag its planned motion?",
    "small_gain": "Can unmodelled actuator dynamics destabilise a servo (small gain)?",
    "feedback_linearization": "Can a feedback make a nonlinear arm exactly linear?",
    "sliding_mode": "Does a positioning stage hold its target despite an unknown load?",
    "passivity": "Can a system give back more energy than it received (passivity)?",
    "dwell_time": "How often may a machine switch between two stable controllers without "
                  "becoming unstable?",
    "invariant_ellipsoid": "From which starting states does a controller never saturate its "
                           "motor, whatever the disturbance?",
    "sector": "Is a loop with a saturating or uncertain actuator stable, whatever its exact "
              "nonlinearity?",
    "floating": "Is a box-shaped barge stable?",
    "chemical_equilibrium": "Where does a chemical reaction stop?",
    "flash": "How much of a mixture turns to vapour when it is separated?",
    "column": "Does a distillation column reach its purity?",
    "dosing": "Do repeated doses of a drug stay in range? (Not medical advice.)",
    "nuclear_plant": "Are a steam generator, a containment and nuclear pressure equipment "
                     "within their limits?",
    "nuclear_validation": "Is a reactor calculation subcritical, inside the range of the "
                          "experiments that validate it?",
    "k_eff": "Is the multiplication factor of a small reactor model in its range?",
    "worker_dose": "Are the doses of a worker within the rules of their country?",
    "plate_rod_channel": "What is the average neutron flux around a control-rod channel, "
                         "within a guaranteed range?",
    "plate_torsion_angle": "What is the torsion constant of a steel angle, within a "
                           "guaranteed range?",
    "risk": "How likely is an accident with several causes?",
    "sampling": "Does a plan to accept or refuse batches of parts work?",
    "cash_flow": "Are the NPV and IRR of a retrofit investment right?",
    "schedule": "What is the shortest plan of a small project?",
    "waiting_line": "How many places does a waiting line need?",
    "route": "What is the shortest route in a small network?",
    "water": "Are the water and steam values from another program right (IAPWS-IF97)?",
    "bar_error_heated_rod": "How far can a finite element answer for a heated rod be from the "
                            "true one?",
    "sparse_system_plate": "Does the temperature of a heated plate stay below its limit "
                           "everywhere?",
    "new_checks_by_field": "One small example per field for the newer checks",
}


def question(name: str) -> str:
    """The question of one example."""
    if name in QUESTIONS:
        return QUESTIONS[name]
    doc = ast.get_docstring(ast.parse((EXAMPLES / f"{name}.py").read_text())) or ""
    first = " ".join(doc.split("\n\n")[0].split())
    if "?" not in first:
        sys.exit(f"examples_index: {name}.py does not start with a question; add it to QUESTIONS")
    return first[: first.index("?") + 1]


def page() -> str:
    """The Markdown page."""
    out = ["# Examples by problem", "",
           "Each line is a question that one example answers. Each example has a case that is",
           "proved and a case that is refused, and says why. Run one with",
           "`python3 examples/python/<name>.py`; most take a few seconds. The data are invented",
           "but typical.", "",
           "Most examples write a certificate and check it. Those named `robust_…` check a",
           "formula for every input in a range; `root_…` check a solution of an equation;",
           "`trajectory_…` check a simulation over time. The [daily usage guide](daily-usage.md)",
           "shows how to do the same for your own calculations.", ""]
    out += ["Topics: " + " · ".join(
        f"[{t}](#{t.lower().replace(',', '').replace('?', '').replace(' ', '-')})"
        for t, _ in GROUPS), ""]
    for title, names in GROUPS:
        out += [f"## {title}", ""]
        for n in names:
            out.append(f"- {question(n)} "
                       f"[`{n}.py`](../examples/python/{n}.py)")
        out.append("")
    return "\n".join(out)


def main() -> None:
    listed = [n for _, names in GROUPS for n in names]
    dup = {n for n in listed if listed.count(n) > 1}
    have = {p.stem for p in EXAMPLES.glob("*.py")
            if not p.name.startswith(("_", "make_"))}
    missing = sorted(have - set(listed))
    gone = sorted(set(listed) - have)
    problems = []
    if dup:
        problems.append(f"listed twice: {sorted(dup)}")
    if missing:
        problems.append(f"not in any group (add them to GROUPS): {missing}")
    if gone:
        problems.append(f"listed but missing: {gone}")
    if problems:
        sys.exit("examples_index: " + "; ".join(problems))
    text = page()
    if "--check" in sys.argv:
        if not PAGE.exists() or PAGE.read_text() != text:
            sys.exit("examples_index: docs/examples-by-problem.md is out of date; "
                     "run python3 scripts/examples_index.py")
        print(f"examples_index: OK ({len(listed)} examples)")
    else:
        PAGE.write_text(text)
        print(f"examples_index: wrote {PAGE.relative_to(ROOT)} ({len(listed)} examples)")


if __name__ == "__main__":
    main()
