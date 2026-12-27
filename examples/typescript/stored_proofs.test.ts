// Tests of assertProved and of the stored proofs of englib.ts: every case of
// ../stored-proofs/cases.json, the guard, and the failures.
//
//   node --test stored_proofs.test.ts            (needs the checker, see englib.ts)

import assert from "node:assert/strict";
import { copyFileSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import {
  assertProofs, assertProved, assertProvedFile, check, CheckerMissingError, dump, loadProof,
  NotProvenError, OutsideProofError, StaleProofError,
} from "./englib.ts";

const samples = join(import.meta.dirname, "../stored-proofs");
const pump = () => loadProof(join(samples, "pump.json"),
                             { mode: "stored", inputs: ["flow", "vibration"] });

interface Case {
  file: string; read: boolean; why: string; subject?: string; optional?: boolean;
  calls?: { inputs: Record<string, number | string>; inside: boolean }[];
}
const cases = JSON.parse(readFileSync(join(samples, "cases.json"), "utf8")) as Case[];

for (const c of cases) {
  // The optional cases compare the network and the clauses, which englib.ts does not do.
  test(`${c.file}: ${c.why}`, { skip: c.optional }, () => {
    const load = () => loadProof(join(samples, c.file), { mode: "stored", subject: c.subject });
    if (!c.read) return assert.throws(load, StaleProofError);
    const proof = load();
    for (const { inputs, inside } of c.calls ?? []) {
      const x = Object.fromEntries(Object.entries(inputs).map(([k, v]) => [k, Number(v)]));
      assert.equal(proof.covers(x), inside, JSON.stringify(inputs));
      if (inside) proof.assertCovers(x);
      else assert.throws(() => proof.assertCovers(x), OutsideProofError);
    }
  });
}

test("a guard with names, and with an array", () => {
  let calls = 0;
  const sum = pump().guard(({ flow, vibration }) => { calls++; return flow + vibration; });
  assert.equal(sum({ flow: 1, vibration: 0.25 }), 1.25);
  assert.throws(() => sum({ flow: 1, vibration: 0.5 }),
                { code: "ENGLIB_OUTSIDE_PROOF", input: "vibration", value: 0.5, low: 0 });
  assert.equal(calls, 1);
  const first = pump().guard((x: Float32Array) => x[0]);
  assert.equal(first(Float32Array.of(0.5, 0.3)), 0.5);
  assert.throws(() => first(Float32Array.of(0.5, NaN)), OutsideProofError);
});

test("float32 rounds first, and gives the rounded numbers", () => {
  const past = 0.300000011920929;            // the double after the end, which rounds to it
  assert.throws(() => pump().guard((x) => x.vibration)({ flow: 0, vibration: past }),
                OutsideProofError);
  const single = pump().guard((x) => x.vibration, { float32: true });
  assert.equal(single({ flow: 0, vibration: past }), Math.fround(0.3));
  const array = pump().guard((x: number[]) => x, { float32: true });
  assert.deepEqual(array([0, 0.1]), [0, Math.fround(0.1)]);
});

test("bigints are compared exactly", () => {
  const beam = loadProof(join(samples, "beam.json"), { mode: "stored" });
  assert.equal(beam.covers({ w: 25000n, L: 6 }), true);
  assert.equal(beam.covers([25001n, 6n]), false);
});

test("mistakes in a program", () => {
  assert.throws(() => loadProof(join(samples, "pump.json"),
                                { mode: "stored", inputs: ["vibration", "flow"] }), RangeError);
  assert.throws(() => pump().covers([0.5]), TypeError);
  const wrong = { flow: 0.5, vibrations: 0.2 } as unknown as { flow: number; vibration: number };
  assert.throws(() => pump().covers(wrong), /vibration of the proof pump is missing/);
  const text = { flow: 0.5, vibration: "0.2" } as unknown as { flow: number; vibration: number };
  assert.throws(() => pump().covers(text), TypeError);
});

const day = (level: number) => ({
  kind: "noise-dose", country: "US", law: "29-cfr-1910-95", periods: [{ level, hours: 4 }],
});

test("certificates", () => {
  assert.equal(assertProved(day(90)).verdict, "complies");
  assert.throws(() => assertProved(day(100)), NotProvenError);
  assertProvedFile(join(samples, "beam.ec0b4cdea0a9.cert.json"));
  assert.equal(dump({ x: Float64Array.of(0.5, 2) }), '{"x":[0.5,2]}');
});

test("a certificate that proves bad news", () => {
  const bad = join(samples, "../certificates/valid_stability_square_two_pins.json");
  assert.throws(() => assertProvedFile(bad), { code: "ENGLIB_NOT_PROVEN", verdict: "mechanism" });
  assert.throws(() => assertProvedFile(bad), /add { verdict: "mechanism" }/);
  assert.equal(assertProvedFile(bad, { verdict: "mechanism" }).ok, true);
  assert.throws(() => assertProved(day(90), { verdict: "mechanism" }), /"mechanism" was expected/);
});

test("the mode check, and a folder of stored proofs", () => {
  loadProof(join(samples, "pump.json"), { mode: "check" });
  const dir = mkdtempSync(join(tmpdir(), "englib-proofs-"));
  try {
    assert.throws(() => assertProofs(dir), RangeError);
    for (const f of ["beam.json", "beam.ec0b4cdea0a9.cert.json"]) {
      copyFileSync(join(samples, f), join(dir, f));
    }
    assert.equal(assertProofs(dir), 1);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test("without a checker", () => {
  const { ENGLIB_CHECK, ENGLIB_IMAGE, ENGLIB_MODE } = process.env;
  try {
    process.env.ENGLIB_CHECK = "/nowhere/englib-check";
    delete process.env.ENGLIB_IMAGE;
    delete process.env.ENGLIB_MODE;
    assert.throws(() => check(day(90)), CheckerMissingError);
    // Without a mode the checker is asked; a program in service says "stored".
    assert.throws(() => loadProof(join(samples, "pump.json")), CheckerMissingError);
    process.env.ENGLIB_MODE = "stored";
    assert.equal(loadProof(join(samples, "pump.json")).name, "pump");
  } finally {
    delete process.env.ENGLIB_MODE;
    for (const [k, v] of Object.entries({ ENGLIB_CHECK, ENGLIB_IMAGE, ENGLIB_MODE })) {
      if (v === undefined) delete process.env[k]; else process.env[k] = v;
    }
  }
});
