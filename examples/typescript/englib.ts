// englib.ts: write Englib certificates from TypeScript (or JavaScript) and check them. One file,
// no dependencies (Node.js 22.6 or later runs it as is).
//
//   import { check, q } from "./englib.ts";
//   const result = check({
//     kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
//     periods: [{ level: 90, hours: 4 }, { level: 95.5, hours: q(5, 3) }],
//   });
//   console.log(result.ok, result.verdict);   // true complies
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
// It throws when the checker cannot run (exit status 2 or a missing program). A refused
// certificate is not an error: result.ok is false and result.error says why.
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
import { chmodSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, isAbsolute, join, resolve } from "node:path";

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
  if (p.error || (p.status !== 0 && p.status !== 1)) {
    throw new Error(`englib.check: the checker did not run (${cmd}): ` +
      (p.error?.message ?? p.stderr.trim()));
  }
  const lines = p.stdout.split("\n").filter((l) => l.trim() !== "");
  if (lines.length < names.length) {
    throw new Error("englib.check: the checker gave no answer for some certificates");
  }
  return lines.slice(0, names.length).map((l) => {
    const raw = JSON.parse(l) as Record<string, unknown>;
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
