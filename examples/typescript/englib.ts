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
// A proved certificate means the stated model and data meet the check of its kind, not that a
// real object is safe. See DISCLAIMER.md.

import { spawnSync } from "node:child_process";
import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";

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

/** The program of the npm package @englib/check if it is installed, else englib-check. */
function packaged(): string {
  try {
    const pkg = createRequire(import.meta.url)("@englib/check") as { path(): string };
    return pkg.path();
  } catch {
    return "englib-check";
  }
}

/** Checks certificates with the Lean checker; one Result per certificate, in order. */
export function checkAll(certs: unknown[], image = process.env.ENGLIB_IMAGE ?? ""): Result[] {
  const dir = mkdtempSync(join(tmpdir(), "englib-"));
  try {
    const names = certs.map((c, j) => {
      const name = `cert${j}.json`;
      writeFileSync(join(dir, name), dump(c) + "\n", { mode: 0o644 });
      return name;
    });
    let cmd: string, args: string[];
    if (image) {
      chmodSync(dir, 0o755);
      cmd = process.env.ENGLIB_CONTAINER_TOOL || "docker";
      args = ["run", "--rm", "-v", `${dir}:/work:ro`, image, "--json", ...names];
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
    if (lines.length < certs.length) {
      throw new Error("englib.check: the checker gave no answer for some certificates");
    }
    return lines.slice(0, certs.length).map((l) => {
      const raw = JSON.parse(l) as Record<string, unknown>;
      return { ok: raw.ok === true, kind: raw.kind as string | undefined,
               verdict: raw.verdict as string | undefined,
               error: raw.error as string | undefined, raw };
    });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** Checks one certificate. */
export function check(cert: unknown, image?: string): Result {
  return checkAll([cert], image)[0];
}
