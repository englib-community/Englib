// englib.ts: write Englib certificates from TypeScript (or JavaScript) and check them. One file,
// no dependencies (Node.js 22.6 or later runs it as is).
//
//   import { assertProved, q } from "./englib.ts";
//   const result = assertProved({          // or throws NotProvenError
//     kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
//     periods: [{ level: 90, hours: 4 }, { level: 94.5, hours: q(5, 3) }],
//   });
//   console.log(result.verdict);           // complies
//
// check(certificate) gives the answer instead, also when it is no: result.ok, result.error.
// Some certificates prove bad news, such as the verdict "mechanism" (some load cannot be carried).
// assertProved throws for them too, unless this is what you expect:
//   assertProved(certificate, { verdict: "mechanism" });
//
// A proof about a function, stored in a file, guards each call (docs/other-languages.md):
//   const pump = loadProof("englib_proofs/pump.json", { inputs: ["flow", "vibration"] });
//   const answer = pump.guard(({ flow, vibration }) => network(flow, vibration));
//   answer({ flow: 0.5, vibration: 0.2 });    // or throws OutsideProofError
//
// Every failure is an EnglibError, with a code: NotProvenError, OutsideProofError, StaleProofError
// (the stored proof cannot be used) and CheckerMissingError (nothing was decided).
//
// A certificate is a plain object. The checker reads every number exactly: a number as the
// decimal JavaScript writes for it (0.1 is read as exactly 1/10), a bigint as it is, and
// q(n, d) as the exact fraction n/d in lowest terms, written "n/d" (or n when d is 1).
// Infinities and NaN are refused.
//
// check() writes the certificates to a temporary folder and runs the checker with --json:
//   * the container image given, else the one in ENGLIB_IMAGE, run with docker (or the program
//     in ENGLIB_CONTAINER_TOOL, such as podman);
//   * else the program in ENGLIB_CHECK, else ENGLIB_HOME/scripts/englib-check, else the program
//     of the npm package @englib/check when it is installed, else englib-check on the PATH.
// It throws CheckerMissingError when the checker cannot run (exit status 2 or a missing program).
// For check(), a refused certificate is not an error: result.ok is false and result.error says why.
//
// Arrays in files (docs/certificate-format.md, "Arrays in files"): wherever a certificate gives
// an array of numbers, it may give instead the reference that arrayFile returns after writing
// a NumPy .npy file (float64 or int64) in the certificate's folder:
//   const mass = arrayFile(dir, "arrays/mass.npy", [1, 2, 0.5]);
// Such a certificate is written to that folder and checked there with checkFiles(dir, names);
// sha256Hex gives the SHA-256 of any bytes.
//
// A proved certificate means the stated model and data meet the check of its kind, not that a
// real object is safe. See DISCLAIMER.md.

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  chmodSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { basename, dirname, isAbsolute, join, resolve } from "node:path";

/** A failure of Englib; code tells the kinds apart, as for the errors of Node.js. */
export class EnglibError extends Error {
  readonly code: string;
  /** @internal */
  constructor(name: string, code: string, message: string, cause?: unknown) {
    super(message, cause === undefined ? undefined : { cause });
    this.name = name;
    this.code = code;
  }
}

/** The checker refused the certificate: the claim may still be true. Or it accepted it, and the
 * verdict is not the one hoped for (see assertProved). */
export class NotProvenError extends EnglibError {
  /** The verdict of an accepted certificate; undefined if it was refused. */
  readonly verdict: string | undefined;
  /** The certificate kind. */
  readonly kind: string;
  /** Why it was refused, often with a fix. */
  readonly reason: string;
  /** @internal */
  constructor(kind: string, reason: string, verdict?: string) {
    super("NotProvenError", "ENGLIB_NOT_PROVEN",
          `${verdict === undefined ? "not proved" : "not the verdict hoped for"} (${kind}): ` +
          reason);
    this.verdict = verdict;
    this.kind = kind;
    this.reason = reason;
  }
}

/** This call is not covered by the proof: an input outside of the proved ranges, or NaN. */
export class OutsideProofError extends EnglibError {
  /** The name of the input. */
  readonly input: string;
  /** The number that it was given. */
  readonly value: number | bigint;
  /** The ends of the proved range. */
  readonly low: number;
  readonly high: number;
  /** @internal */
  constructor(range: InputRange, value: number | bigint, proof: string) {
    super("OutsideProofError", "ENGLIB_OUTSIDE_PROOF",
          `${range.name} = ${value} is outside the proved range, ${range.low} to ${range.high}: ` +
          `nothing is proved for this call (${proof})`);
    this.input = range.name;
    this.value = value;
    this.low = range.low;
    this.high = range.high;
  }
}

/** The stored proof cannot be used: missing, damaged, edited, or not the one expected. Nothing was
 * decided about the claim. */
export class StaleProofError extends EnglibError {
  /** The path of the stored proof. */
  readonly file: string;
  /** @internal */
  constructor(file: string, reason: string) {
    super("StaleProofError", "ENGLIB_STALE_PROOF",
          `the stored proof ${file} cannot be used: ${reason}`);
    this.file = file;
  }
}

/** The checker is missing or gave no clear answer. Nothing was decided about the claim. */
export class CheckerMissingError extends EnglibError {
  /** @internal */
  constructor(message: string, cause?: unknown) {
    super("CheckerMissingError", "ENGLIB_CHECKER_MISSING", message, cause);
  }
}

/** An exact fraction num/den (den > 0, lowest terms). */
export interface Fraction {
  num: number | bigint;
  den: number | bigint;
}

/** The checker's answer for one certificate. */
export interface Result {
  /** true: proved (or complies); false: refused. */
  ok: boolean;
  /** The certificate kind. */
  kind?: string;
  /** For kinds with a verdict, such as "complies". */
  verdict?: string;
  /** Why it was refused, often with a fix. */
  error?: string;
  /** The checker's whole answer. */
  raw: Record<string, unknown>;
}

/** The fraction n/d in lowest terms (throws on d = 0 or a non-integer). */
export function q(n: number | bigint, d: number | bigint = 1): Fraction {
  let a = BigInt(n), b = BigInt(d);       // BigInt(1.5) throws: no floats
  if (b === 0n) throw new RangeError("englib.q: zero denominator");
  if (b < 0n) { a = -a; b = -b; }
  let x = a < 0n ? -a : a, y = b;
  while (y !== 0n) [x, y] = [y, x % y];
  if (x > 1n) { a /= x; b /= x; }
  const small = (v: bigint) => (v >= BigInt(Number.MIN_SAFE_INTEGER) &&
    v <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(v) : v);
  return { num: small(a), den: small(b) };
}

/** Whether a value is a fraction made by q. */
function isFraction(v: unknown): v is Fraction {
  return typeof v === "object" && v !== null && Object.keys(v).length === 2 &&
    "num" in v && "den" in v;
}

/** The JSON text of a certificate: fractions as "n/d", numbers as JavaScript writes them
 * (refuses infinities and NaN, which have no exact value). */
export function dump(cert: unknown): string {
  const ints: string[] = [];
  const text = JSON.stringify(cert, (key, v) => {
    if (typeof v === "number" && !Number.isFinite(v)) {
      throw new TypeError(`englib: ${key || "a value"} = ${v} has no exact value`);
    }
    if (typeof v === "object" && v !== null && isList(v)) return Array.from(v);
    if (isFraction(v)) {
      if (BigInt(v.den) !== 1n) return `${v.num}/${v.den}`;
      v = v.num;
    }
    if (typeof v === "bigint") { ints.push(v.toString()); return `\u0000${ints.length - 1}`; }
    return v;
  });
  return text.replace(/"\\u0000(\d+)"/g, (_, i) => ints[Number(i)]);
}

/** The SHA-256 digest of bytes (a string is taken as UTF-8), as 64 lowercase hexadecimal
 * digits (Node's crypto). */
export function sha256Hex(bytes: Uint8Array | string): string {
  return createHash("sha256").update(bytes).digest("hex");
}

/** A reference to an array in a file, to put in a certificate in place of the array. */
export interface ArrayRef {
  file: string;
  sha256: string;
}

/** The element types arrayFile writes, with their NumPy descr and size in bytes. */
const NPY_TYPES = { float64: ["<f8", 8], int64: ["<i8", 8] } as const;

/** Writes values (a number or nested arrays of numbers, rectangular: a vector, a matrix given
 * row by row, ...) as the NumPy file dir/name of type dtype, format version 1.0, as the Python
 * helper array_file does, and returns the reference {file: name, sha256} to put in a
 * certificate in place of the array. name is relative to the certificate's folder dir, without
 * ".."; its folders are made if missing. The checker reads each float64 exactly as the binary
 * fraction it is (0.1 is not 1/10): only dyadic fractions such as 7/8 are kept exactly. int64
 * takes safe integers or bigints. Throws on an infinity, a NaN, a non-integer for int64, or
 * ragged arrays. */
export function arrayFile(dir: string, name: string, values: unknown,
                          dtype: keyof typeof NPY_TYPES = "float64"): ArrayRef {
  if (!name || isAbsolute(name) || name.split(/[\\/]/).includes("..")) {
    throw new RangeError(`englib.arrayFile: ${name} is not a relative path without ..`);
  }
  const shape: number[] = [];
  for (let v = values; Array.isArray(v); v = v[0]) shape.push(v.length);
  const flat: unknown[] = [];
  const walk = (v: unknown, axis: number) => {
    if (axis === shape.length) { flat.push(v); return; }
    if (!Array.isArray(v) || v.length !== shape[axis]) {
      throw new RangeError("englib.arrayFile: the arrays are not rectangular");
    }
    for (const x of v) walk(x, axis + 1);
  };
  walk(values, 0);
  const [descr, size] = NPY_TYPES[dtype];
  const data = new DataView(new ArrayBuffer(flat.length * size));
  flat.forEach((x, i) => {
    if (dtype === "float64") {
      if (typeof x !== "number" || !Number.isFinite(x)) {
        throw new RangeError(`englib.arrayFile: ${x} is not a finite number`);
      }
      data.setFloat64(i * size, x, true);
    } else {
      if (!(typeof x === "bigint" || (typeof x === "number" && Number.isSafeInteger(x)))) {
        throw new RangeError(`englib.arrayFile: ${x} is not an integer`);
      }
      data.setBigInt64(i * size, BigInt(x), true);
    }
  });
  const dims = shape.join(", ") + (shape.length === 1 ? "," : "");
  let header = `{'descr': '${descr}', 'fortran_order': False, 'shape': (${dims}), }`;
  // NumPy format 1.0: magic (6 bytes), version (2), header length (2), header ending in a
  // newline and padded with spaces so that the data start at a multiple of 64 bytes.
  const prefix = 10, align = 64;
  header += " ".repeat((align - (prefix + header.length + 1) % align) % align) + "\n";
  const length = Buffer.alloc(2);
  length.writeUInt16LE(header.length);
  const blob = Buffer.concat([Buffer.from([0x93]), Buffer.from("NUMPY"), Buffer.from([1, 0]),
                              length, Buffer.from(header, "latin1"), new Uint8Array(data.buffer)]);
  const path = join(dir, name);
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, blob);
  return { file: name, sha256: sha256Hex(blob) };
}

/** The program of the npm package @englib/check if it is installed, else englib-check. */
function packaged(): string {
  try {
    const pkg = createRequire(import.meta.url)("@englib/check") as { path(): string };
    return pkg.path();
  } catch {
    return "englib-check";
  }
}

/** Checks certificate files already written in the folder dir, with the array files they
 * refer to (paths relative to dir): one Result per name, in order. With a container image, dir
 * is mounted read-only as the container's /work, so the names must not leave it. Throws when
 * the checker cannot run, as checkAll does. */
export function checkFiles(dir: string, names: string[],
                           image = process.env.ENGLIB_IMAGE ?? ""): Result[] {
  let cmd: string, args: string[];
  if (image) {
    cmd = process.env.ENGLIB_CONTAINER_TOOL || "docker";
    args = ["run", "--rm", "-v", `${resolve(dir)}:/work:ro`, image, "--json", ...names];
  } else {
    const home = process.env.ENGLIB_HOME;
    cmd = process.env.ENGLIB_CHECK || (home ? `${home}/scripts/englib-check` : packaged());
    args = ["--json", ...names.map((n) => join(dir, n))];
  }
  const p = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 1 << 28 });
  if (p.error) {
    throw new CheckerMissingError(`the Englib checker was not found or did not start (${cmd}): ` +
      "install it (npm install @englib/check), or set ENGLIB_CHECK to its path", p.error);
  }
  if (p.status !== 0 && p.status !== 1) {
    throw new CheckerMissingError(`the Englib checker did not run (${cmd}): ${p.stderr.trim()}`);
  }
  const lines = p.stdout.split("\n").filter((l) => l.trim() !== "");
  if (lines.length < names.length) {
    throw new CheckerMissingError("the Englib checker gave no answer for some certificates");
  }
  return lines.slice(0, names.length).map((l) => {
    let raw: Record<string, unknown>;
    try {
      raw = JSON.parse(l) as Record<string, unknown>;
    } catch (e) {
      throw new CheckerMissingError("the Englib checker gave an answer that is not JSON", e);
    }
    return { ok: raw.ok === true, kind: raw.kind as string | undefined,
             verdict: raw.verdict as string | undefined,
             error: raw.error as string | undefined, raw };
  });
}

/** Checks certificates with the Lean checker; one Result per certificate, in order. They are
 * written to a temporary folder, removed afterwards, so they cannot refer to array files:
 * write those certificates to a folder and use checkFiles. */
export function checkAll(certs: unknown[], image = process.env.ENGLIB_IMAGE ?? ""): Result[] {
  const dir = mkdtempSync(join(tmpdir(), "englib-"));
  try {
    const names = certs.map((c, j) => {
      const name = `cert${j}.json`;
      writeFileSync(join(dir, name), dump(c) + "\n", { mode: 0o644 });
      return name;
    });
    if (image) chmodSync(dir, 0o755);
    return checkFiles(dir, names, image);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** Checks one certificate. */
export function check(cert: unknown, image?: string): Result {
  return checkAll([cert], image)[0];
}

/** Checks one certificate and throws unless it is proved: NotProvenError when the checker refuses
 * it, CheckerMissingError when there is no answer. Returns the answer, for its verdict. In a test,
 * this one call is the assertion.
 *
 * Some certificates prove bad news, such as "ALARM" or "mechanism": the certificate is right, and
 * something is wrong with what it is about. They throw NotProvenError too, unless options.verdict
 * says that this is expected. With it, any other verdict throws. */
export function assertProved(cert: unknown, options: Expected = {}): Result {
  return proved(check(cert), "", options);
}

/** What the caller of assertProved expects. */
export interface Expected {
  /** The verdict that the certificate must have, such as "mechanism". */
  verdict?: string;
}

/** The same for a certificate in a file, with the array files beside it. */
export function assertProvedFile(path: string, options: Expected = {}): Result {
  if (!existsSync(path)) throw new RangeError(`englib: there is no file ${path}`);
  return proved(checkFiles(dirname(path), [basename(path)])[0], `${path}: `, options);
}

/** For a test: every stored proof of a folder can be used, and the checker proves it again.
 *
 *     test("stored proofs", () => { assertProofs("englib_proofs"); });
 *
 * Returns how many there are; throws a RangeError if there is none. */
export function assertProofs(dir: string): number {
  const files = readdirSync(dir).filter((f) => f.endsWith(".json") && !f.endsWith(".cert.json"));
  if (files.length === 0) throw new RangeError(`englib: there is no stored proof in ${dir}`);
  for (const f of files) loadProof(join(dir, f), { mode: "check" });
  return files.length;
}

/** Verdicts of accepted certificates that are bad news: the certificate is right, and what it shows
 * is that something is wrong, or not decided. Those of docs/verdicts.json. */
const BAD_NEWS: readonly string[] = ["ALARM", "ambiguous", "k-bounded", "mechanism",
  "passive-with-shortage", "cannot-balance", "no-shakedown", "supercritical", "unsat-over-reals",
  "requirement-violated", "infeasible",
  "limits-in-conflict", "hypothesis-rejected",
            "probability-too-high"];

function proved(r: Result, before = "", { verdict: expected }: Expected = {}): Result {
  if (!r.ok) throw new NotProvenError(r.kind ?? "", before + (r.error ?? "refused"));
  const is = r.verdict ?? "";
  if (expected === undefined ? !BAD_NEWS.includes(is) : is === expected) return r;
  const summary = String(r.raw.summary ?? "").split("; evidence still needed")[0];
  throw new NotProvenError(r.kind ?? "", `${before}the certificate is right, and its verdict is ` +
    `"${is}"` + (expected === undefined
      ? `: ${summary} (if this is what you expect, add { verdict: "${is}" })`
      : `; "${expected}" was expected`), is);
}

// ---------------------------------------------------------------------------------------------
// Stored proofs (docs/stored-proofs.md)
// ---------------------------------------------------------------------------------------------

/** The proved range of one input, both ends included. */
export interface InputRange<Name extends string = string> {
  name: Name;
  /** The least number of JavaScript that is in the range. */
  low: number;
  /** The greatest number of JavaScript that is in the range. */
  high: number;
  /** The exact ends, as fractions such as "5033165/16777216". */
  exact: { low: string; high: string };
}

/** The inputs of a guarded function: an object with a number for each name, or an array (also a
 * typed one) with the numbers in the order of the proof. */
export type Inputs<Name extends string = string> =
  Readonly<Record<Name, number | bigint>> | ArrayLike<number | bigint>;

/** How loadProof reads a stored proof. */
export interface LoadOptions<Name extends string = string> {
  /** The names of the inputs, in order. They are compared with those of the proof, and give the
   * guarded function its type. */
  inputs?: readonly Name[];
  /** "check" runs the checker again on the certificates; "stored" trusts the files, for a program
   * in service. By default the environment variable ENGLIB_MODE, else "check". */
  mode?: "check" | "stored";
  /** The subject (a SHA-256) that this program expects. */
  subject?: string;
}

/** Reads a stored proof (a file that Python's englib.proved wrote, say), to guard a function:
 *
 *     const pump = loadProof("englib_proofs/pump.json", { inputs: ["flow", "vibration"] });
 *     const answer = pump.guard(({ flow, vibration }) => network(flow, vibration));
 *     answer({ flow: 0.5, vibration: 0.2 });        // or throws OutsideProofError
 *
 * Throws StaleProofError if the file is missing, damaged, edited, or does not agree with its
 * certificates. In the mode "check" it then runs the checker: NotProvenError if a certificate is
 * refused, CheckerMissingError if there is no answer. It does not know which function you guard,
 * and does not compare the network and the claim with those of the certificate. */
export function loadProof<Name extends string = string>(
  path: string, options: LoadOptions<Name> = {},
): Proof<Name> {
  let stored: Stored, files: string[];
  try {
    [stored, files] = readStored(path);
    if (options.subject !== undefined) {
      need(options.subject === stored.subject,
           `this program expects another proof: its subject is ${stored.subject}`);
    }
  } catch (e) {
    if (e instanceof Damaged) throw new StaleProofError(path, e.message);
    throw e;
  }
  const own = stored.domain.map((r) => r.name);
  const given = options.inputs;
  if (given && (given.length !== own.length || given.some((n, i) => n !== own[i]))) {
    throw new RangeError(`englib: the inputs of the proof ${stored.name} are, in order: ` +
      `${own.join(", ")} (not ${given.join(", ")})`);
  }
  const mode: string = options.mode ?? (process.env.ENGLIB_MODE || "check");
  if (mode === "check" || mode === "auto") {       // auto: Python can search a proof again
    checkFiles(dirname(path), files).forEach((r, i) => proved(r, `${files[i]}: `));
  } else if (mode !== "stored") {
    throw new RangeError(`englib: the mode is ${JSON.stringify(mode)}: use "stored" or "check"`);
  }
  return new Proof<Name>(stored);
}

/** A stored proof, made by loadProof: what was proved about a function, and for which inputs. */
export class Proof<Name extends string = string> {
  /** The name of the function, for people. */
  readonly name: string;
  /** The claim, for people, such as "normal > alarm". */
  readonly claim: string;
  /** "real" (rounding is not covered), a number format such as "binary32", or "integers". */
  readonly arithmetic: string;
  /** One SHA-256 for everything that was proved. */
  readonly subject: string;
  /** What the proof assumes, and must be checked by other means. */
  readonly evidence: readonly string[];
  /** The proved range of each input, in order. */
  readonly domain: readonly InputRange<Name>[];

  /** @internal Use loadProof. */
  constructor(stored: Stored) {
    this.name = stored.name;
    this.claim = stored.claim;
    this.arithmetic = stored.arithmetic;
    this.subject = stored.subject;
    this.evidence = Object.freeze([...stored.evidence]);
    this.domain = Object.freeze(stored.domain.map((r) => Object.freeze(r) as InputRange<Name>));
  }

  /** Whether the inputs are in the proved ranges; false for NaN. */
  covers(inputs: Inputs<Name>): boolean {
    return this.#outside(this.#values(inputs)) < 0;
  }

  /** Throws OutsideProofError unless the inputs are in the proved ranges. */
  assertCovers(inputs: Inputs<Name>): void {
    const values = this.#values(inputs);
    const i = this.#outside(values);
    if (i >= 0) throw new OutsideProofError(this.domain[i], values[i], this.name);
  }

  /** The function f, which now runs only inside the proved ranges: another call throws
   * OutsideProofError, also when f is async. f takes one argument, an object with the inputs by
   * name or an array. JavaScript computes with doubles: for a function that rounds its inputs to
   * binary32, such as a network in a Float32Array, say float32: true. The inputs are then rounded
   * first, and f gets the rounded numbers. */
  guard<R>(f: (inputs: Readonly<Record<Name, number>>) => R,
           options?: { float32?: boolean }): (inputs: Readonly<Record<Name, number>>) => R;
  guard<I extends object, R>(f: (inputs: I) => R,
                             options?: { float32?: boolean }): (inputs: I) => R;
  guard<R>(f: (inputs: never) => R, options: { float32?: boolean } = {}): (inputs: never) => R {
    return (inputs) => {
      const used = options.float32 ? this.#rounded(inputs) : inputs;
      this.assertCovers(used);
      return f(used as never);
    };
  }

  /** The inputs in the order of the proof. */
  #values(inputs: Inputs<Name>): (number | bigint)[] {
    if (typeof inputs !== "object" || inputs === null) {
      throw new TypeError(`englib: the inputs of the proof ${this.name} are given as an object ` +
        `{ ${this.domain.map((r) => r.name).join(", ")} } or as an array`);
    }
    let values: unknown[];
    if (isList(inputs)) {
      if (inputs.length !== this.domain.length) {
        throw new TypeError(`englib: the proof ${this.name} has ${this.domain.length} inputs, ` +
          `not ${inputs.length}`);
      }
      values = Array.from(inputs);
    } else {
      values = this.domain.map((r) => (inputs as Record<string, unknown>)[r.name]);
    }
    return values.map((v, i) => {
      if (typeof v === "number" || typeof v === "bigint") return v;
      throw new TypeError(`englib: the input ${this.domain[i].name} of the proof ${this.name} is ` +
        (v === undefined ? "missing" : `not a number: ${String(v)}`));
    });
  }

  /** The place of the first input outside of its range, or -1. */
  #outside(values: (number | bigint)[]): number {
    return this.domain.findIndex(({ low, high }, i) => {
      const x = values[i];               // a bigint is compared exactly with a number
      return !(low <= x && x <= high);   // true for NaN
    });
  }

  /** The inputs, each rounded to binary32. */
  #rounded(inputs: Inputs<Name>): Inputs<Name> {
    const values = this.#values(inputs).map((v) => Math.fround(Number(v)));
    if (isList(inputs)) return Array.isArray(inputs) ? values : Float32Array.from(values);
    const out = { ...inputs } as Record<string, number | bigint>;
    this.domain.forEach((r, i) => { out[r.name] = values[i]; });
    return out as Record<Name, number | bigint>;
  }
}

function isList(v: object): v is ArrayLike<unknown> {
  return Array.isArray(v) || (ArrayBuffer.isView(v) && "length" in v);
}

/** What is wrong in a file; loadProof turns it into StaleProofError. */
class Damaged extends Error {}

function need(ok: boolean, why: string): asserts ok {
  if (!ok) throw new Damaged(why);
}

interface Stored {
  name: string;
  claim: string;
  arithmetic: string;
  subject: string;
  evidence: string[];
  domain: InputRange[];
}

/** An exact fraction, den > 0. */
interface Exact { num: bigint; den: bigint }

/** The number of a JSON text, as it is written: nothing is rounded. */
class NumberText {
  readonly text: string;
  constructor(text: string) { this.text = text; }
}

/** A JSON value; true, false and null, which are never needed, are all null. */
type Json = null | string | NumberText | Json[] | Map<string, Json>;

const NETWORK_KINDS = [
  "relu-bounds", "relu-float-bounds", "relu-proof", "relu-deployed", "net-graph-bounds",
  "net-graph-float-bounds", "net-graph-proof", "net-graph-deployed"];

/** Reads a stored proof and the names of its certificates, following "How to read a file" in
 * docs/stored-proofs.md. Throws Damaged if it cannot be used. */
function readStored(path: string): [Stored, string[]] {
  const d = fieldsOf(readJson(readBytes(path, "it")));
  const version = d.get("englibProof");
  need(version instanceof NumberText && version.text === "1",
       "its format is not version 1, the one that this program reads");
  const known = ["englibProof", "name", "function", "subject", "parts", "domain", "claim",
                 "arithmetic", "evidence", "summary", "checker", "certificates"];
  if (d.has("networkFile")) {
    fieldsOf(d.get("networkFile"), ["file", "sha256"]);
    known.push("networkFile");
  }
  fieldsOf(d, known);
  text(d.get("summary"));
  fieldsOf(d.get("checker"), ["englib", "commit", "lean"]);
  const stored: Stored = {
    name: text(d.get("name")), subject: text(d.get("subject")),
    arithmetic: text(d.get("arithmetic")), evidence: list(d.get("evidence")).map(text),
    claim: "", domain: [],
  };

  // The SHA-256 of each part, and one for all of them.
  const lines = (all: string[]) => sha256Hex(all.map((l) => `${l}\n`).join(""));
  const what = text(d.get("function"));
  need(what === "network" || what === "formula", "it is about neither a network nor a formula");
  const keys = ["arithmetic", "claim", "domain", what];                // sorted
  const parts = fieldsOf(d.get("parts"), keys);
  need(lines(keys.map((k) => `${k} ${text(parts.get(k))}`)) === stored.subject,
       "its subject does not agree with its parts");
  need(parts.get("arithmetic") === stored.arithmetic, "its arithmetic was edited");
  const claim = fieldsOf(d.get("claim"), ["text", "clauses"]);
  const clauses = list(claim.get("clauses")).map(text);
  stored.claim = text(claim.get("text"));
  need(clauses.length > 0, "it claims nothing");
  need(lines([stored.claim, ...clauses]) === parts.get("claim"), "its claim was edited");

  // The domain: exact ends, and the ends for doubles, which must be the nearest ones inside.
  const ends = list(d.get("domain")).map((o) => {
    const r = fieldsOf(o, ["name", "low", "high", "lowDouble", "highDouble"]);
    const [name, a, b] = [text(r.get("name")), text(r.get("low")), text(r.get("high"))];
    need(!name.includes("\n"), "an input has a strange name");
    const low = exact(a), high = exact(b);
    need(show(low) === a && show(high) === b, "its domain is not written in lowest terms");
    need(compare(low, high) <= 0, `the range of ${name} is empty`);
    const [x, y] = [double(r.get("lowDouble")), double(r.get("highDouble"))];
    need(compareDouble(x, low) >= 0 && compareDouble(next(x, -1n), low) < 0 &&
         compareDouble(y, high) <= 0 && compareDouble(next(y, 1n), high) > 0,
         `the ends of ${name} for doubles were edited`);
    stored.domain.push({ name, low: x, high: y, exact: { low: a, high: b } });
    return { low, high };
  });
  need(ends.length > 0, "it has no inputs");
  need(new Set(stored.domain.map((r) => r.name)).size === ends.length,
       "two inputs have the same name");
  need(lines(stored.domain.map((r) => `${r.exact.low} ${r.exact.high} ${r.name}`)) ===
       parts.get("domain"), "its domain was edited");

  // Each certificate: its bytes, and the box and the arithmetic that it is about.
  const files = list(d.get("certificates")).map((o) => {
    const c = fieldsOf(o, ["file", "sha256", "kind"]);
    const file = text(c.get("file")), kind = text(c.get("kind"));
    need(!["", ".", ".."].includes(file) && !/[/\\:\0]/.test(file),
         `${JSON.stringify(file)} is not the name of a file beside it`);
    const bytes = readBytes(join(dirname(path), file), `its certificate ${file}`);
    need(sha256Hex(bytes) === c.get("sha256"), `its certificate ${file} was changed`);
    // The other fields, such as weights, are read and not kept.
    const cert = fieldsOf(readJson(bytes, ["kind", "inputs", "inputLow", "inputHigh", "format",
                                           "integers", "float"]));
    need(cert.get("kind") === kind, `its certificate ${file} is of another kind`);
    let low: Exact[], high: Exact[];
    if (kind === "robust") {
      const inputs = list(cert.get("inputs")).map((i) => fieldsOf(i));
      low = inputs.map((i) => exact(i.get("lo")));
      high = inputs.map((i) => exact(i.get("hi")));
    } else {
      need(NETWORK_KINDS.includes(kind), `a certificate of the kind ${kind} cannot be used`);
      low = list(cert.get("inputLow")).map(exact);
      high = list(cert.get("inputHigh")).map(exact);
    }
    need(low.length === ends.length && high.length === ends.length &&
         ends.every((e, i) => compare(low[i], e.low) <= 0 && compare(e.high, high[i]) <= 0),
         `its domain is wider than that of its certificate ${file}`);
    const arithmetic = cert.has("integers") ? "integers"
      : kind === "relu-deployed" ? text(fieldsOf(cert.get("float")).get("format"))
      : /float|deployed/.test(kind) ? text(cert.get("format")) : "real";
    need(arithmetic === stored.arithmetic, `its certificate ${file} is about another arithmetic`);
    return file;
  });
  need(files.length > 0, "it has no certificate");
  return [stored, files];
}

function readBytes(path: string, what: string): Uint8Array {
  try {
    return readFileSync(path);
  } catch (e) {
    throw new Damaged((e as { code?: string }).code === "ENOENT"
      ? `${what} does not exist` + (what === "it" ? " (prove the claim first)" : "")
      : `${what} cannot be read: ${(e as Error).message}`);
  }
}

function text(v: Json | undefined): string {
  need(typeof v === "string", "a text is missing");
  return v;
}
function list(v: Json | undefined): Json[] {
  need(Array.isArray(v), "a list is missing");
  return v;
}
/** The fields of an object; with names, exactly these. */
function fieldsOf(v: Json | undefined, names?: string[]): Map<string, Json> {
  need(v instanceof Map, "an object is missing");
  if (names) {
    for (const n of names) need(v.has(n), `the field ${n} is missing`);
    for (const k of v.keys()) need(names.includes(k), `unknown field ${k}`);
  }
  return v;
}
function double(v: Json | undefined): number {
  const x = v instanceof NumberText ? Number(v.text) : NaN;
  need(Number.isFinite(x), "an end for doubles is not a finite number");
  return x;
}

/** Far above the exponents of any number format, and small enough to compute with. */
const MAX_EXPONENT = 99_999;

/** A number of a file: a JSON number, read as the decimal that is written, or a text "n/d". */
function exact(v: Json | undefined): Exact {
  if (v instanceof NumberText) {
    const [decimal, exponent = "0"] = v.text.split(/[eE]/);
    const [whole, part = ""] = decimal.split(".");
    const e = Number(exponent);
    need(Math.abs(e) <= MAX_EXPONENT, `the number ${v.text} is too large or too small`);
    const ten = e - part.length;
    const num = BigInt(whole + part);
    return ten >= 0 ? { num: num * 10n ** BigInt(ten), den: 1n }
                    : { num, den: 10n ** BigInt(-ten) };
  }
  const m = typeof v === "string" ? /^(-?[0-9]+)(?:\/([0-9]+))?$/.exec(v) : null;
  const den = m ? BigInt(m[2] ?? 1) : 0n;
  need(m !== null && den > 0n, `${String(v)} is not a fraction`);
  return { num: BigInt(m[1]), den };
}
function show(x: Exact): string {
  const f = q(x.num, x.den);
  return BigInt(f.den) === 1n ? `${f.num}` : `${f.num}/${f.den}`;
}
/** Negative if a < b, positive if a > b, else 0. */
function compare(a: Exact, b: Exact): number {
  const d = a.num * b.den - b.num * a.den;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}
/** The same for the number that a double holds. */
function compareDouble(x: number, end: Exact): number {
  if (!Number.isFinite(x)) return x;
  let den = 1n;                          // doubling is exact, down to the least double, 2^-1074
  while (!Number.isInteger(x)) { x *= 2; den *= 2n; }
  return compare({ num: BigInt(x), den }, end);
}
/** The double one step above (by = 1n) or below (by = -1n) a finite one. */
function next(x: number, by: bigint): number {
  const view = new DataView(new ArrayBuffer(8)), least = -(1n << 63n);
  view.setFloat64(0, x);
  const bits = view.getBigInt64(0);
  const place = (bits < 0n ? least - bits : bits) + by;    // negative doubles count down from 0
  view.setBigInt64(0, place < 0n ? least - place : place);
  return view.getFloat64(0);
}

/** Reads JSON strictly: refuses repeated fields, NaN, infinities, deep nesting and bytes that are
 * not UTF-8. JSON.parse would keep the last of two equal fields, and round the numbers. With keep,
 * only these top-level fields are kept; the others are read all the same. */
function readJson(bytes: Uint8Array, keep?: string[]): Json {
  const maxDepth = 1000;
  let s: string;
  try {
    s = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  } catch {
    throw new Damaged("it is not UTF-8");
  }
  const space = /[ \n\r\t]*/y, word = /true|false|null/y;
  const number = /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/y;
  const string =
    /"[^"\\\u0000-\u001f]*(?:\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4})[^"\\\u0000-\u001f]*)*"/y;
  let at = 0;
  const bad = () => new Damaged(`it is not JSON (character ${at + 1})`);
  const take = (what: RegExp): string | null => {
    what.lastIndex = at;
    const m = what.exec(s);
    if (m) at += m[0].length;
    return m && m[0];
  };
  const skip = (c: string): boolean => {
    take(space);
    if (s[at] !== c) return false;
    at++;
    return true;
  };
  const readString = (): string => {
    const quoted = take(string);
    if (quoted === null) throw bad();
    if (!quoted.includes("\\")) return quoted.slice(1, -1);
    const value = JSON.parse(quoted) as string;
    need(!/\p{Surrogate}/u.test(value), "a text has half of a character");
    return value;
  };
  const value = (kept: boolean, depth: number): Json => {
    need(depth < maxDepth, "it is nested too deeply");
    if (skip("{")) {
      const out = new Map<string, Json>(), seen = new Set<string>();
      if (skip("}")) return out;
      do {
        take(space);
        const key = readString();
        need(!seen.has(key), `the field ${key} is repeated`);
        seen.add(key);
        if (!skip(":")) throw bad();
        const own = kept && (depth > 0 || !keep || keep.includes(key));
        const v = value(own, depth + 1);
        if (own) out.set(key, v);
      } while (skip(","));
      if (!skip("}")) throw bad();
      return out;
    }
    if (skip("[")) {
      const out: Json[] = [];
      if (skip("]")) return out;
      do {
        const v = value(kept, depth + 1);
        if (kept) out.push(v);
      } while (skip(","));
      if (!skip("]")) throw bad();
      return out;
    }
    if (s[at] === "\"") return readString();
    if (take(word) !== null) return null;
    const n = take(number);
    if (n === null) throw bad();
    return kept ? new NumberText(n) : null;
  };
  const v = value(true, 0);
  take(space);
  need(at === s.length, "there is text after its end");
  return v;
}
