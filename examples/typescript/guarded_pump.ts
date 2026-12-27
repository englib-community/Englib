// A small neural network watches a pump. It was proved once, with Python, that inside the ranges
// flow 0 to 1 and vibration 0 to 0.3 it never raises the alarm; the proof is stored in
// ../stored-proofs/pump.json. This program guards the network with it: a call outside these ranges
// is refused, because nothing is proved there. See docs/other-languages.md.
//
//   node guarded_pump.ts                                       (Node.js 22.18 or later)
//
// The proof is about this network with each product and each sum rounded to binary32. JavaScript
// computes with doubles, so f = Math.fround is written around each operation; without it, the
// program would compute something else than what was proved. That the network is an accurate model
// of the pump is another question. See DISCLAIMER.md.

import { join } from "node:path";
import { loadProof, OutsideProofError } from "./englib.ts";

const f = Math.fround;

/** The outputs: the greater one wins. */
function network(flow: number, vibration: number): { normal: number; alarm: number } {
  const a = Math.max(0, f(f(f(2 * flow) - vibration) + 0.5));
  const b = Math.max(0, f(f(f(3 * vibration) - flow) - 0.25));
  return { normal: f(f(f(0.5 * b) - a) + 3.5), alarm: f(f(a + f(2 * b)) - 2) };
}

// The mode "stored" trusts the files; without it, loadProof runs the checker on them once.
const pump = loadProof(join(import.meta.dirname, "../stored-proofs/pump.json"),
                       { inputs: ["flow", "vibration"], mode: "stored" });
const answer = pump.guard(({ flow, vibration }) => network(flow, vibration), { float32: true });

const { normal, alarm } = answer({ flow: 0.5, vibration: 0.2 });
console.log(`${pump.claim}: ${normal} > ${alarm}`);
if (!(normal > alarm)) process.exit(1);

try {
  answer({ flow: 0.5, vibration: 0.4 });
  process.exit(1);                               // the call outside was not refused
} catch (e) {
  if (!(e instanceof OutsideProofError)) throw e;
  console.log(e.message);
}
