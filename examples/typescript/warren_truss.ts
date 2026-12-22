// Englib certificates from TypeScript: exact rational producers, Lean check.
//
//   node warren_truss.ts [PANELS]        (Node 22.18+ or 23.6+ runs .ts files directly)
//
// Produces a truss-equilibrium certificate (exact solve), two truss-stability certificates
// (exact inverse of the statics matrix [A | E] for determinate trusses, and an assembly
// sequence), a dlti-lyapunov certificate (closed-loop double integrator), a ctlti-lyapunov
// certificate and two H∞ certificates (dlti-bounded-real and ctlti-bounded-real) for a damped
// oscillator. The H∞ producer solves a Riccati equation in floating point, rounds the storage
// matrix to fractions and factorises exactly: the checker never trusts the floats.
//
// No dependencies: exact rationals on the built-in BigInt, so nothing can overflow or round.
// The same code runs in a browser (without the file writing and the check at the end), so a
// web tool can produce certificates for englib-check. A verified certificate means the stated
// model is mathematically consistent, not that a physical structure is safe. See DISCLAIMER.md.

import { writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";

/** Exact rational number in lowest terms with a positive denominator. */
class Rat {
  readonly num: bigint;
  readonly den: bigint;

  constructor(num: bigint, den: bigint = 1n) {
    if (den === 0n) throw new RangeError("zero denominator");
    if (den < 0n) { num = -num; den = -den; }
    const g = gcd(num < 0n ? -num : num, den);
    this.num = g > 1n ? num / g : num;
    this.den = g > 1n ? den / g : den;
  }

  static of(n: number | bigint): Rat { return new Rat(BigInt(n)); }
  add(o: Rat): Rat { return new Rat(this.num * o.den + o.num * this.den, this.den * o.den); }
  sub(o: Rat): Rat { return new Rat(this.num * o.den - o.num * this.den, this.den * o.den); }
  mul(o: Rat): Rat { return new Rat(this.num * o.num, this.den * o.den); }
  div(o: Rat): Rat { return new Rat(this.num * o.den, this.den * o.num); }
  neg(): Rat { return new Rat(-this.num, this.den); }
  isZero(): boolean { return this.num === 0n; }
  // n/d as "n/d", an integer as itself
  json(): string { return this.den === 1n ? `${this.num}` : `"${this.num}/${this.den}"`; }
}

function gcd(a: bigint, b: bigint): bigint {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

const ZERO = Rat.of(0), ONE = Rat.of(1);

type Mat = Rat[][];
interface Support { node: number; restrained: boolean[]; }
interface Truss { coords: Mat; elements: [number, number][]; loads: Mat; supports: Support[]; }

const zeros = (r: number, c: number): Mat =>
  Array.from({ length: r }, () => Array.from({ length: c }, () => ZERO));

/** A Warren truss: `panels` bottom panels of width 2, height 1, a load on each top node. */
function warren(panels: number, load: number): Truss {
  const n = 2 * panels + 1;
  const coords: Mat = [];
  for (let i = 0; i <= panels; i++) coords.push([Rat.of(2 * i), ZERO]);
  for (let i = 0; i < panels; i++) coords.push([Rat.of(2 * i + 1), ONE]);
  const elements: [number, number][] = [];
  for (let i = 0; i < panels; i++) elements.push([i, i + 1]);
  for (let i = 0; i + 1 < panels; i++) elements.push([panels + 1 + i, panels + 2 + i]);
  for (let i = 0; i < panels; i++) {
    elements.push([i, panels + 1 + i]);
    elements.push([panels + 1 + i, i + 1]);
  }
  const loads: Mat = [];
  for (let i = 0; i < n; i++) loads.push([ZERO, i > panels ? Rat.of(load) : ZERO]);
  const supports = [{ node: 0, restrained: [true, true] }, { node: panels, restrained: [false, true] }];
  return { coords, elements, loads, supports };
}

/** Force densities `q` and reactions by exact Gauss-Jordan elimination. */
function solve(t: Truss): { q: Rat[]; r: Mat } {
  const d = t.coords[0].length, m = t.elements.length, nn = t.coords.length;
  const dofs: [number, number][] = [];
  for (const s of t.supports) for (let k = 0; k < d; k++) if (s.restrained[k]) dofs.push([s.node, k]);
  const N = nn * d;
  if (m + dofs.length !== N) throw new Error("truss is not statically determinate");
  const M = zeros(N, N + 1);
  t.elements.forEach(([u, v], e) => {
    for (let k = 0; k < d; k++) {
      M[u * d + k][e] = M[u * d + k][e].add(t.coords[v][k].sub(t.coords[u][k]));
      M[v * d + k][e] = M[v * d + k][e].add(t.coords[u][k].sub(t.coords[v][k]));
    }
  });
  dofs.forEach(([node, k], j) => { M[node * d + k][m + j] = ONE; });
  for (let i = 0; i < nn; i++) for (let k = 0; k < d; k++) M[i * d + k][N] = t.loads[i][k].neg();
  for (let c = 0; c < N; c++) {
    let piv = c;
    while (piv < N && M[piv][c].isZero()) piv++;
    if (piv === N) throw new Error("singular system: truss is a mechanism");
    [M[c], M[piv]] = [M[piv], M[c]];
    for (let r = 0; r < N; r++) {
      if (r === c || M[r][c].isZero()) continue;
      const f = M[r][c].div(M[c][c]);
      for (let j = c; j <= N; j++) M[r][j] = M[r][j].sub(f.mul(M[c][j]));
    }
  }
  const q = Array.from({ length: m }, (_, e) => M[e][N].div(M[e][e]));
  const r = zeros(nn, d);
  dofs.forEach(([node, k], j) => { r[node][k] = M[m + j][N].div(M[m + j][m + j]); });
  return { q, r };
}

const vector = (v: Rat[]): string => `[${v.map((x) => x.json()).join(",")}]`;
const matrix = (a: Mat): string => `[${a.map(vector).join(",")}]`;
const supportsJson = (t: Truss): string =>
  `[${t.supports.map((s) => `{"node":${s.node},"restrained":[${s.restrained.join(",")}]}`).join(",")}]`;
const elementsJson = (t: Truss, q?: Rat[]): string =>
  `[${t.elements.map(([u, v], e) => `{"u":${u},"v":${v}${q ? `,"q":${q[e].json()}` : ""}}`).join(",")}]`;

function certificate(t: Truss, q: Rat[], r: Mat): string {
  return `{"dim":${t.coords[0].length},"coords":${matrix(t.coords)},"elements":${elementsJson(t, q)},` +
    `"loads":${matrix(t.loads)},"supports":${supportsJson(t)},"reactions":${matrix(r)}}`;
}

/** Exact inverse by Gauss-Jordan elimination. */
function inverse(a: Mat): Mat {
  const n = a.length;
  const m = zeros(n, 2 * n);
  for (let i = 0; i < n; i++) { for (let j = 0; j < n; j++) m[i][j] = a[i][j]; m[i][n + i] = ONE; }
  for (let c = 0; c < n; c++) {
    let piv = c;
    while (piv < n && m[piv][c].isZero()) piv++;
    if (piv === n) throw new RangeError("singular matrix");
    [m[c], m[piv]] = [m[piv], m[c]];
    const p = m[c][c];
    for (let j = 0; j < 2 * n; j++) m[c][j] = m[c][j].div(p);
    for (let r = 0; r < n; r++) {
      if (r === c || m[r][c].isZero()) continue;
      const f = m[r][c];
      for (let j = 0; j < 2 * n; j++) m[r][j] = m[r][j].sub(f.mul(m[c][j]));
    }
  }
  return m.map((row) => row.slice(n));
}

function matmul(x: Mat, y: Mat): Mat {
  const z = zeros(x.length, y[0].length);
  for (let i = 0; i < x.length; i++)
    for (let k = 0; k < y.length; k++)
      for (let j = 0; j < y[0].length; j++) z[i][j] = z[i][j].add(x[i][k].mul(y[k][j]));
  return z;
}

const transpose = (x: Mat): Mat => x[0].map((_, j) => x.map((row) => row[j]));

/** Stability certificate: `G = S⁻¹` for `S = [A | E]` (determinate trusses). */
function stabilityCertificate(t: Truss): string {
  const d = t.coords[0].length, m = t.elements.length, size = t.coords.length * d;
  const rdofs = [...new Set(t.supports.flatMap((s) =>
    s.restrained.flatMap((f, k) => (f ? [s.node * d + k] : []))))].sort((a, b) => a - b);
  if (m + rdofs.length !== size)
    throw new Error("this producer handles determinate trusses (m + r = d n)");
  const S = zeros(size, size);
  t.elements.forEach(([u, v], e) => {
    for (let k = 0; k < d; k++) {
      S[u * d + k][e] = S[u * d + k][e].add(t.coords[v][k].sub(t.coords[u][k]));
      S[v * d + k][e] = S[v * d + k][e].add(t.coords[u][k].sub(t.coords[v][k]));
    }
  });
  rdofs.forEach((dof, j) => { S[dof][m + j] = ONE; });
  return `{"kind":"truss-stability","dim":${d},"coords":${matrix(t.coords)},` +
    `"elements":${elementsJson(t)},"supports":${supportsJson(t)},"rightInverse":${matrix(inverse(S))}}`;
}

/** Rank of a small rational matrix (Gaussian elimination). */
function rank(rows0: Rat[][]): number {
  const M = rows0.map((r) => r.slice());
  const cols = M.length === 0 ? 0 : M[0].length;
  let r = 0;
  for (let c = 0; c < cols && r < M.length; c++) {
    let piv = r;
    while (piv < M.length && M[piv][c].isZero()) piv++;
    if (piv === M.length) continue;
    [M[r], M[piv]] = [M[piv], M[r]];
    for (let i = r + 1; i < M.length; i++) {
      if (M[i][c].isZero()) continue;
      const f = M[i][c].div(M[r][c]);
      for (let j = c; j < cols; j++) M[i][j] = M[i][j].sub(f.mul(M[r][j]));
    }
    r++;
  }
  return r;
}

const independent = (rows: Rat[][], extra: Rat[]): boolean => rank([...rows, extra]) === rows.length + 1;

interface Con { json: string; row: Rat[]; }

/**
 * Greedy Henneberg-type assembly, the same search as `assembly_sequence` in the Python
 * package: from the ground (fixed directions = supports) or, with `rigidBase`, relative to
 * `d(d+1)/2` base directions. Returns the JSON fragment `,"assembly":[...]` (and
 * `,"base":[...]`), or `null`.
 */
function assemblyJson(t: Truss, rigidBase: boolean): string | null {
  const n = t.coords.length, d = t.coords[0].length, D = (d * (d + 1)) / 2;
  const restrained = Array.from({ length: n }, () => Array<boolean>(d).fill(false));
  for (const s of t.supports) for (let k = 0; k < d; k++) if (s.restrained[k]) restrained[s.node][k] = true;
  const modes: Mat[] = [];  // translations, then rotations x_l e_k − x_k e_l
  for (let a = 0; a < d; a++) {
    const mode = zeros(n, d);
    for (let i = 0; i < n; i++) mode[i][a] = ONE;
    modes.push(mode);
  }
  for (let k = 0; k < d; k++)
    for (let l = k + 1; l < d; l++) {
      const mode = zeros(n, d);
      for (let i = 0; i < n; i++) { mode[i][k] = t.coords[i][l]; mode[i][l] = t.coords[i][k].neg(); }
      modes.push(mode);
    }
  const el = t.elements;
  const incident: number[][] = Array.from({ length: n }, () => []);
  el.forEach(([u, v], j) => { incident[u].push(j); incident[v].push(j); });
  const placed = Array<boolean>(n).fill(false);
  let nPlaced = 0;
  const steps: string[] = [], base: string[] = [];
  const baseRows: Rat[][] = [];
  const work: number[] = [];
  const unit = (k: number): Rat[] => Array.from({ length: d }, (_, i) => (i === k ? ONE : ZERO));
  const heldBy = (v: number): Con[] => {
    const cands: Con[] = [], chosen: Con[] = [];
    if (!rigidBase)
      for (let k = 0; k < d; k++) if (restrained[v][k]) cands.push({ json: `{"direction":${k}}`, row: unit(k) });
    for (const j of incident[v]) {
      const w = el[j][0] === v ? el[j][1] : el[j][0];
      if (!placed[w]) continue;
      cands.push({ json: `{"element":${j}}`, row: t.coords[w].map((x, i) => x.sub(t.coords[v][i])) });
    }
    for (const c of cands)
      if (chosen.length < d && independent(chosen.map((x) => x.row), c.row)) chosen.push(c);
    return chosen;
  };
  const place = (v: number, chosen: Con[]): void => {
    placed[v] = true;
    nPlaced++;
    steps.push(`{"node":${v},"constraints":[${chosen.map((c) => c.json).join(",")}]}`);
    for (const j of incident[v]) work.push(el[j][0] === v ? el[j][1] : el[j][0]);
  };
  for (let v = 0; v < n; v++) work.push(v);
  while (nPlaced < n) {
    while (work.length > 0) {
      const v = work.shift() as number;
      if (placed[v]) continue;
      const chosen = heldBy(v);
      if (chosen.length === d) place(v, chosen);
    }
    if (nPlaced === n) break;
    if (!rigidBase) return null;
    let best = -1;
    let chosen: Con[] = [];
    for (let v = 0; v < n; v++) {
      if (placed[v]) continue;
      const c = heldBy(v);
      if (best < 0 || c.length > chosen.length) { best = v; chosen = c; }
    }
    for (let k = 0; k < d && chosen.length < d; k++) {
      const row = modes.map((mode) => mode[best][k]);
      if (baseRows.length < D && independent(chosen.map((x) => x.row), unit(k)) &&
          independent(baseRows, row)) {
        chosen.push({ json: `{"direction":${k}}`, row: unit(k) });
        base.push(`{"node":${best},"direction":${k}}`);
        baseRows.push(row);
      }
    }
    if (chosen.length < d) return null;
    place(best, chosen);
  }
  if (!rigidBase) return `,"assembly":[${steps.join(",")}]`;
  if (baseRows.length !== D) return null;
  const S: Rat[][] = [];  // rigid motions at the restrained directions: rank D needed
  for (let i = 0; i < n; i++)
    for (let k = 0; k < d; k++) if (restrained[i][k]) S.push(modes.map((mode) => mode[i][k]));
  if (rank(S) < D) return null;
  return `,"assembly":[${steps.join(",")}],"base":[${base.join(",")}]`;
}

/** Assembly certificate: `d` small integers per node instead of a matrix. */
function assemblyCertificate(t: Truss): string {
  const a = assemblyJson(t, false) ?? assemblyJson(t, true);
  if (a === null) throw new Error("no assembly sequence found");
  return `{"kind":"truss-stability","dim":${t.coords[0].length},"coords":${matrix(t.coords)},` +
    `"elements":${elementsJson(t)},"supports":${supportsJson(t)}${a}}`;
}

/** Exact `M = L·diag(D)·Lᵀ` for a symmetric positive definite `M`. */
function ldl(M: Mat): { L: Mat; D: Rat[] } {
  const n = M.length;
  const L = zeros(n, n);
  const D: Rat[] = [];
  for (let i = 0; i < n; i++) L[i][i] = ONE;
  for (let j = 0; j < n; j++) {
    let dj = M[j][j];
    for (let k = 0; k < j; k++) dj = dj.sub(L[j][k].mul(L[j][k]).mul(D[k]));
    if (dj.num <= 0n) throw new RangeError("not positive definite");
    D.push(dj);
    for (let i = j + 1; i < n; i++) {
      let x = M[i][j];
      for (let k = 0; k < j; k++) x = x.sub(L[i][k].mul(L[j][k]).mul(D[k]));
      L[i][j] = x.div(dj);
    }
  }
  return { L, D };
}

/** Lyapunov certificate: `AᵀPA − P = −I`, `ε = 1/2`, `ρ = 1 − 1/(2 trace P)`. */
function lyapunovCertificate(A: Mat): string {
  const n = A.length, size = n * n;
  const M = zeros(size, size);
  const rhs: Rat[] = [];
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++) {
      const row = i * n + j;
      for (let k = 0; k < n; k++)
        for (let l = 0; l < n; l++) M[row][k * n + l] = M[row][k * n + l].add(A[k][i].mul(A[l][j]));
      M[row][row] = M[row][row].sub(ONE);
      rhs.push(i === j ? Rat.of(-1) : ZERO);
    }
  const Minv = inverse(M);
  const P = zeros(n, n);
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++)
      for (let c = 0; c < size; c++) P[i][j] = P[i][j].add(Minv[i * n + j][c].mul(rhs[c]));
  let tr = ZERO;
  for (let i = 0; i < n; i++) tr = tr.add(P[i][i]);
  const eps = new Rat(1n, 2n);
  const rho = ONE.sub(ONE.div(Rat.of(2).mul(tr)));
  const AtPA = matmul(matmul(transpose(A), P), A);
  const M1 = P.map((row, i) => row.map((x, j) => x.sub(i === j ? eps : ZERO)));
  const M2 = P.map((row, i) => row.map((x, j) => rho.mul(x).sub(AtPA[i][j])));
  const f1 = ldl(M1), f2 = ldl(M2);
  return `{"kind":"dlti-lyapunov","A":${matrix(A)},"P":${matrix(P)},"epsilon":${eps.json()},` +
    `"rho":${rho.json()},"L1":${matrix(f1.L)},"D1":${vector(f1.D)},"L2":${matrix(f2.L)},` +
    `"D2":${vector(f2.D)}}`;
}

/** Closed loop `A − B K` of the sampled double integrator (`h = 1`, `K = (1/4, 7/8)`). */
function doubleIntegratorClosedLoop(): Mat {
  const h = ONE, k1 = new Rat(1n, 4n), k2 = new Rat(7n, 8n);
  const b0 = h.mul(h).div(Rat.of(2)), b1 = h;
  return [[ONE.sub(b0.mul(k1)), h.sub(b0.mul(k2))], [ZERO.sub(b1.mul(k1)), ONE.sub(b1.mul(k2))]];
}

/** Continuous Lyapunov certificate: `AᵀP + PA = −I`, `ε = 1/(2 trace P⁻¹)`,
 * `α = 1/(4 trace P)`. */
function ctLyapunovCertificate(A: Mat): string {
  const n = A.length, size = n * n;
  const M = zeros(size, size);
  const rhs: Rat[] = [];
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++) {
      const row = i * n + j;
      for (let k = 0; k < n; k++) {
        M[row][k * n + j] = M[row][k * n + j].add(A[k][i]);
        M[row][i * n + k] = M[row][i * n + k].add(A[k][j]);
      }
      rhs.push(i === j ? Rat.of(-1) : ZERO);
    }
  const Minv = inverse(M);
  const P = zeros(n, n);
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++)
      for (let c = 0; c < size; c++) P[i][j] = P[i][j].add(Minv[i * n + j][c].mul(rhs[c]));
  const Pinv = inverse(P);
  let tr = ZERO, trInv = ZERO;
  for (let i = 0; i < n; i++) { tr = tr.add(P[i][i]); trInv = trInv.add(Pinv[i][i]); }
  const eps = ONE.div(Rat.of(2).mul(trInv)), alpha = ONE.div(Rat.of(4).mul(tr));
  const AtP = matmul(transpose(A), P), PA = matmul(P, A);
  const M1 = P.map((row, i) => row.map((x, j) => x.sub(i === j ? eps : ZERO)));
  const M2 = P.map((row, i) => row.map((x, j) =>
    AtP[i][j].add(PA[i][j]).neg().sub(Rat.of(2).mul(alpha).mul(x))));
  const f1 = ldl(M1), f2 = ldl(M2);
  return `{"kind":"ctlti-lyapunov","A":${matrix(A)},"P":${matrix(P)},"epsilon":${eps.json()},` +
    `"alpha":${alpha.json()},"L1":${matrix(f1.L)},"D1":${vector(f1.D)},"L2":${matrix(f2.L)},` +
    `"D2":${vector(f2.D)}}`;
}

// ---- H∞ (bounded-real) certificates: floating-point Riccati solve, exact check ----

/** Doubling steps; bisection steps on γ; relative margin on γ²; grids of γ² and of `P`. */
const SDA_ITERATIONS = 100, BISECTION_STEPS = 30, GAMMA2_MARGIN = 0.01;
const GAMMA2_GRID = 10000, P_GRID = 10000;
/** Strict margins `δ` tried in the Riccati equation, and the one used to estimate γ. */
const DELTAS = [1e-3, 1e-2, 1e-4], ESTIMATE_DELTA = 1e-6;

type FMat = number[][];
const fmat = (X: Mat): FMat => X.map((r) => r.map((x) => Number(x.num) / Number(x.den)));
function fmm(X: FMat, Y: FMat): FMat {
  const Z = X.map(() => Y[0].map(() => 0));
  for (let i = 0; i < X.length; i++)
    for (let k = 0; k < Y.length; k++)
      for (let j = 0; j < Y[0].length; j++) Z[i][j] += X[i][k] * Y[k][j];
  return Z;
}
const ftr = (X: FMat): FMat => X[0].map((_, j) => X.map((r) => r[j]));
const fadd = (X: FMat, Y: FMat): FMat => X.map((r, i) => r.map((v, j) => v + Y[i][j]));
const fsub = (X: FMat, Y: FMat): FMat => X.map((r, i) => r.map((v, j) => v - Y[i][j]));
const feye = (n: number): FMat =>
  Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? 1 : 0)));
const amax = (X: FMat): number => Math.max(...X.map((r) => Math.max(...r.map(Math.abs))));

/** Inverse by Gauss-Jordan elimination with partial pivoting; `null` when singular. */
function finv(A: FMat): FMat | null {
  const n = A.length;
  const m = A.map((r, i) => [...r, ...feye(n)[i]]);
  for (let c = 0; c < n; c++) {
    let piv = c;
    for (let r = c + 1; r < n; r++) if (Math.abs(m[r][c]) > Math.abs(m[piv][c])) piv = r;
    if (m[piv][c] === 0) return null;
    [m[c], m[piv]] = [m[piv], m[c]];
    const p = m[c][c];
    m[c] = m[c].map((v) => v / p);
    for (let r = 0; r < n; r++)
      if (r !== c) { const f = m[r][c]; m[r] = m[r].map((v, j) => v - f * m[c][j]); }
  }
  return m.map((r) => r.slice(n));
}

/** Whether a symmetric float matrix is positive definite (Cholesky). */
function cholOk(M: FMat): boolean {
  const n = M.length;
  const L = zeros(n, n).map((r) => r.map(() => 0));
  for (let j = 0; j < n; j++) {
    let d = M[j][j];
    for (let k = 0; k < j; k++) d -= L[j][k] ** 2;
    if (!(d > 0)) return false;
    L[j][j] = Math.sqrt(d);
    for (let i = j + 1; i < n; i++) {
      let x = M[i][j];
      for (let k = 0; k < j; k++) x -= L[i][k] * L[j][k];
      L[i][j] = x / L[j][j];
    }
  }
  return true;
}

/** The bounded-real storage `P` for `γ² = g2` (floats): the stabilising solution of
 * `P = AᵀPA + Q + X R⁻¹ Xᵀ`, `X = AᵀPB + CᵀD`, `R = γ²I − BᵀPB − DᵀD`, `Q = CᵀC + δI`, by the
 * structure-preserving doubling algorithm. `null` when it fails (then γ is too small). */
function sda(A: FMat, B: FMat, C: FMat, D: FMat, g2: number, delta: number): FMat | null {
  const n = A.length, I = feye(n);
  const DtD = fmm(ftr(D), D);
  const Rbi = finv(DtD.map((r, i) => r.map((v, j) => v - (i === j ? g2 : 0))));
  if (Rbi === null) return null;
  const S = fmm(ftr(C), D);
  const Q = fadd(fmm(ftr(C), C), I.map((r) => r.map((v) => delta * v)));
  let Ak = fsub(A, fmm(fmm(B, Rbi), ftr(S)));
  let Gk = fmm(fmm(B, Rbi), ftr(B));
  let Hk = fsub(Q, fmm(fmm(S, Rbi), ftr(S)));
  let converged = false;
  for (let it = 0; it < SDA_ITERATIONS && !converged; it++) {
    const W = finv(fadd(I, fmm(Gk, Hk)));
    if (W === null) return null;
    const AW = fmm(Ak, W);
    const An = fmm(AW, Ak);
    const Gn = fadd(Gk, fmm(fmm(AW, Gk), ftr(Ak)));
    const Hn = fadd(Hk, fmm(fmm(ftr(Ak), Hk), fmm(W, Ak)));
    const size = amax(Hn);
    if (!Number.isFinite(size) || size > 1e12) return null;
    converged = amax(fsub(Hn, Hk)) <= 1e-13 * size;
    [Ak, Gk, Hk] = [An, Gn, Hn];
  }
  if (!converged) return null;
  const P = Hk.map((r, i) => r.map((v, j) => (v + Hk[j][i]) / 2));
  const BtPB = fmm(fmm(ftr(B), P), B);
  const R = BtPB.map((r, i) => r.map((v, j) => (i === j ? g2 : 0) - v - DtD[i][j]));
  if (!cholOk(R) || !cholOk(P)) return null;
  const Ri = finv(R);
  if (Ri === null) return null;
  const X = fadd(fmm(fmm(ftr(A), P), B), S);
  const res = fsub(fadd(fadd(fmm(fmm(ftr(A), P), A), Q), fmm(fmm(X, Ri), ftr(X))), P);
  return amax(res) > 1e-9 * amax(P) ? null : P;
}

/** Floating-point estimate of the H∞ norm: bisection on whether the Riccati solve settles. */
function hinfEstimate(A: FMat, B: FMat, C: FMat, D: FMat): number {
  let lo = 0, hi = 1;
  while (sda(A, B, C, D, hi * hi, ESTIMATE_DELTA) === null) {
    hi *= 2;
    if (hi > 1e9) throw new Error("no finite gain found (is A unstable?)");
  }
  for (let k = 0; k < BISECTION_STEPS; k++) {
    const mid = (lo + hi) / 2;
    if (sda(A, B, C, D, mid * mid, ESTIMATE_DELTA) !== null) hi = mid; else lo = mid;
  }
  return hi;
}

/** Cayley transform (`α = 1`): a discrete system with the same H∞ norm and storage matrix. */
function cayley(A: FMat, B: FMat, C: FMat, D: FMat): FMat[] {
  const n = A.length, I = feye(n);
  const Fm = finv(fsub(I, A));
  if (Fm === null) throw new Error("I − A is singular");
  const Ad = fmm(fadd(I, A), Fm);
  const r = Math.sqrt(2);
  const Bd = fmm(Fm, B).map((row) => row.map((v) => r * v));
  const CF = fmm(C, Fm);
  const Cd = CF.map((row) => row.map((v) => r * v));
  const CFB = fmm(CF, B);
  return [Ad, Bd, Cd, D.map((row, i) => row.map((v, j) => v + CFB[i][j]))];
}

/** The exact bounded-real matrix (discrete or continuous). */
function brMatrix(A: Mat, B: Mat, C: Mat, D: Mat, P: Mat, g2: Rat, ct: boolean): Mat {
  const n = A.length, m = B[0].length;
  const CtC = matmul(transpose(C), C), CtD = matmul(transpose(C), D);
  const DtD = matmul(transpose(D), D);
  let TL: Mat, TR: Mat, BR: Mat;
  if (ct) {
    const AtP = matmul(transpose(A), P), PA = matmul(P, A), PB = matmul(P, B);
    TL = AtP.map((r, i) => r.map((v, j) => v.add(PA[i][j]).neg().sub(CtC[i][j])));
    TR = PB.map((r, i) => r.map((v, j) => v.add(CtD[i][j]).neg()));
    BR = DtD.map((r, i) => r.map((v, j) => (i === j ? g2 : ZERO).sub(v)));
  } else {
    const AtPA = matmul(matmul(transpose(A), P), A), AtPB = matmul(matmul(transpose(A), P), B);
    const BtPB = matmul(matmul(transpose(B), P), B);
    TL = P.map((r, i) => r.map((v, j) => v.sub(AtPA[i][j]).sub(CtC[i][j])));
    TR = AtPB.map((r, i) => r.map((v, j) => v.add(CtD[i][j]).neg()));
    BR = BtPB.map((r, i) => r.map((v, j) => (i === j ? g2 : ZERO).sub(v).sub(DtD[i][j])));
  }
  const TRt = transpose(TR);
  return [...TL.map((r, i) => [...r, ...TR[i]]), ...BR.map((r, i) => [...TRt[i], ...r])];
}

/** Bounded-real certificate: the energy gain from `w` to `z` is at most γ, γ² rounded up
 * on a grid with a relative margin. Throws when no certificate is found. */
function boundedRealCertificate(A: Mat, B: Mat, C: Mat, D: Mat, ct: boolean): string {
  const f = [fmat(A), fmat(B), fmat(C), fmat(D)];
  const [Ad, Bd, Cd, Dd] = ct ? cayley(f[0], f[1], f[2], f[3]) : f;
  const est = hinfEstimate(Ad, Bd, Cd, Dd);
  const g2 = new Rat(BigInt(Math.ceil(est * est * (1 + GAMMA2_MARGIN) * GAMMA2_GRID)),
    BigInt(GAMMA2_GRID));
  for (const delta of DELTAS) {
    const Pf = sda(Ad, Bd, Cd, Dd, Number(g2.num) / Number(g2.den), delta);
    if (Pf === null) continue;
    const Pr = Pf.map((r) => r.map((v) =>
      new Rat(BigInt(Math.floor(v * P_GRID + 0.5)), BigInt(P_GRID))));
    const P = Pr.map((r, i) => r.map((v, j) => v.add(Pr[j][i]).div(Rat.of(2))));
    let f0, fm;
    try {
      f0 = ldl(P);
      fm = ldl(brMatrix(A, B, C, D, P, g2, ct));
    } catch {
      continue;
    }
    return `{"kind":"${ct ? "ctlti" : "dlti"}-bounded-real","A":${matrix(A)},"B":${matrix(B)},` +
      `"C":${matrix(C)},"D":${matrix(D)},"P":${matrix(P)},"gamma2":${g2.json()},` +
      `"L0":${matrix(f0.L)},"D0":${vector(f0.D)},"LM":${matrix(fm.L)},"DM":${vector(fm.D)}}`;
  }
  throw new Error("no bounded-real certificate found");
}

/** A damped oscillator (`ω₀² = 4`, `2ζω₀ = 2`, `ζ = 1/2`) pushed by `w`, position out:
 * continuous (`ẋ = v`, `v̇ = −4x − 2v + w`) and sampled (`h = 1/10`, semi-implicit Euler). */
function oscillator(sampled: boolean): Mat[] {
  const r = (a: number, b: number = 1): Rat => new Rat(BigInt(a), BigInt(b));
  const C = [[ONE, ZERO]], D = [[ZERO]];
  if (!sampled) return [[[ZERO, ONE], [r(-4), r(-2)]], [[ZERO], [ONE]], C, D];
  return [[[r(24, 25), r(2, 25)], [r(-2, 5), r(4, 5)]], [[r(1, 100)], [r(1, 10)]], C, D];
}

/** Run englib-check on the files; returns its exit status. */
function check(root: string, ...files: string[]): number {
  const p = spawnSync(`${root}/scripts/englib-check`, files, { stdio: "inherit" });
  return p.status ?? 2;
}

function main(): number {
  const panels = process.argv.length > 2 ? Number.parseInt(process.argv[2], 10) : 4;
  const root = process.env.ENGLIB_HOME ?? "../..";
  const t = warren(panels, -10);
  const { q, r } = solve(t);
  writeFileSync("warren_ts.json", certificate(t, q, r));
  q[0] = q[0].add(ONE);  // tamper with one force density
  writeFileSync("warren_ts_tampered.json", certificate(t, q, r));
  writeFileSync("warren_ts_stability.json", stabilityCertificate(t));
  writeFileSync("warren_ts_assembly.json", assemblyCertificate(t));
  writeFileSync("lyapunov_ts.json", lyapunovCertificate(doubleIntegratorClosedLoop()));
  const osc = oscillator(false), sampled = oscillator(true);
  writeFileSync("ctlyapunov_ts.json", ctLyapunovCertificate(osc[0]));
  const br = boundedRealCertificate(sampled[0], sampled[1], sampled[2], sampled[3], false);
  writeFileSync("bounded_real_ts.json", br);
  writeFileSync("bounded_real_ct_ts.json",
    boundedRealCertificate(osc[0], osc[1], osc[2], osc[3], true));
  // tamper: claim a 10 % smaller γ² with the same storage matrix
  const cert = JSON.parse(br);
  const [gn, gd = "1"] = String(cert.gamma2).split("/");  // "n/d", or an integer
  const g2 = new Rat(BigInt(gn) * 9n, BigInt(gd) * 10n);
  cert.gamma2 = JSON.parse(g2.json());
  writeFileSync("bounded_real_ts_tampered.json", JSON.stringify(cert));
  const good = check(root, "warren_ts.json", "warren_ts_stability.json", "warren_ts_assembly.json",
    "lyapunov_ts.json", "ctlyapunov_ts.json", "bounded_real_ts.json", "bounded_real_ct_ts.json");
  const bad = check(root, "warren_ts_tampered.json");
  const badGain = check(root, "bounded_real_ts_tampered.json");
  const ok = good === 0 && bad === 1 && badGain === 1;
  console.log(ok
    ? "as expected: equilibrium, stability (inverse and assembly), Lyapunov (discrete and " +
      "continuous) and H∞ (discrete and continuous) certificates verified, tampered rejected"
    : "UNEXPECTED checker result");
  return ok ? 0 : 1;
}

process.exit(main());
