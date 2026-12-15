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

import { checkAll, dump, q } from "./englib.ts";

/** A working day: (level in dBA, hours) pairs. */
const noiseDay = (...periods: [number, number][]) => ({
  kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
  periods: periods.map(([level, hours]) => ({ level: q(level), hours: q(hours) })),
});

const day = noiseDay([90, 4], [95, 2]);
const louder = noiseDay([90, 4], [96, 2]);
console.log(dump(day));
const results = checkAll([day, louder], process.argv[2]);
for (const r of results) console.log(r.ok ? "PROVED " : "REFUSED", r.verdict ?? "", r.error ?? "");
process.exit(results[0].ok && !results[1].ok ? 0 : 1);   // the louder day must be refused
