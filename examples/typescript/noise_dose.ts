// A compliance certificate from TypeScript with englib.ts: a day of occupational noise under
// US law 29 CFR 1910.95, Table G-16 (the rule is in Englib, cited by clause; the country is a
// parameter). The same certificate as python/englib_cert's noise_dose_certificate.
//
//   node noise_dose.ts [IMAGE]
//
// The checker is the container image IMAGE (for example
// ghcr.io/englib-community/englib-check:0.8.0) or ENGLIB_IMAGE, else ENGLIB_CHECK,
// ENGLIB_HOME/scripts/englib-check or englib-check on the PATH (see englib.ts).
//
// "complies" means the hours and levels given meet the table as transcribed (not yet reviewed
// by a lawyer); it says nothing about the real exposure of a worker. See DISCLAIMER.md.
//
// It then tries the arrays in NumPy files: arraysInFiles writes explicit_step_ts.json and
// lyapunov_npy_ts.json here, with their arrays in arrays/, and a copy whose file does not
// match its SHA-256, which the checker must refuse.

import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { arrayFile, checkAll, checkFiles, dump, q, sha256Hex } from "./englib.ts";

/** Arrays in NumPy files (arrayFile, checkFiles of englib.ts). Whether sha256Hex gives the
 * published SHA-256 of "" and of "abc", and the checker proves both certificates and refuses
 * the one whose array file does not match its hash. */
function arraysInFiles(image?: string): boolean {
  if (sha256Hex("") !== "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ||
      sha256Hex("abc") !== "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") {
    console.log("SHA-256 differs from its known values");
    return false;
  }
  const dir = ".";
  // explicit-step: a chain of 4 unit masses joined and held at both ends by unit springs; the
  // upper triangle of its stiffness matrix as (row, column, value) triplets. Each row of |K|
  // adds up to at most 4, so the row bound proves any step below 1; the step is 1/2.
  const stiffness = {
    rows: arrayFile(dir, "arrays/explicit_step_rows.npy", [0, 0, 1, 1, 2, 2, 3], "int64"),
    cols: arrayFile(dir, "arrays/explicit_step_cols.npy", [0, 1, 1, 2, 2, 3, 3], "int64"),
    values: arrayFile(dir, "arrays/explicit_step_values.npy", [2, -1, 2, -1, 2, -1, 2]),
  };
  const step = { kind: "explicit-step", step: 0.5,
                 mass: arrayFile(dir, "arrays/explicit_step_mass.npy", [1, 1, 1, 1]), stiffness };
  // A copy whose masses are in another file, given with the SHA-256 of the first one.
  const other = arrayFile(dir, "arrays/explicit_step_mass_tampered.npy", [1, 1, 1, 0.25]);
  const original = readFileSync(join(dir, "arrays/explicit_step_mass.npy"));
  const tampered = { ...step, mass: { file: other.file, sha256: sha256Hex(original) } };
  // dlti-lyapunov: the matrix A of the closed loop of warren_truss.ts (lyapunov_ts.json) in a
  // 2 x 2 file; its entries are dyadic fractions, which a number holds exactly.
  const lyapunov = {
    kind: "dlti-lyapunov",
    A: arrayFile(dir, "arrays/lyapunov_A.npy", [[0.875, 0.5625], [-0.25, 0.125]]),
    P: [[q(281, 108), q(85, 72)], [q(85, 72), q(97, 48)]], epsilon: q(1, 2), rho: q(1781, 1997),
    L1: [[1, 0], [q(255, 454), 1]], D1: [q(227, 108), q(4673, 5448)],
    L2: [[1, 0], [q(-51, 287), 1]], D2: [q(1435, 1997), q(869717, 1146278)],
  };
  const names = ["explicit_step_ts.json", "lyapunov_npy_ts.json", "explicit_step_ts_tampered.json"];
  [step, lyapunov, tampered].forEach((c, i) => writeFileSync(join(dir, names[i]), dump(c) + "\n"));
  const results = checkFiles(dir, names, image || undefined);
  results.forEach((r, i) => console.log(r.ok ? "PROVED " : "REFUSED", names[i], r.error ?? ""));
  return results[0].ok && results[1].ok && !results[2].ok;
}

/** A working day: (level in dBA, hours) pairs. */
const noiseDay = (...periods: [number, number][]) => ({
  kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
  periods: periods.map(([level, hours]) => ({ level, hours })),
});

const day = noiseDay([90, 4], [95, 2]);
const louder = noiseDay([90, 4], [96, 2]);
console.log(dump(day));
const results = checkAll([day, louder], process.argv[2]);
for (const r of results) console.log(r.ok ? "PROVED " : "REFUSED", r.verdict ?? "", r.error ?? "");
const arrays = arraysInFiles(process.argv[2]);
process.exit(results[0].ok && !results[1].ok && arrays ? 0 : 1);   // the louder day: refused
