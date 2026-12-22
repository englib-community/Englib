//! Englib certificates from Rust: exact rational producers, Lean check.
//!
//!     cargo run --release -- [PANELS]
//!
//! Produces a truss-equilibrium certificate (exact solve), a truss-stability
//! certificate (exact inverse of the statics matrix [A | E], determinate
//! trusses), a dlti-lyapunov certificate (closed-loop double integrator), a
//! ctlti-lyapunov certificate and two H-infinity certificates (dlti-bounded-real
//! and ctlti-bounded-real) for a damped oscillator. The H-infinity producer
//! solves a Riccati equation in floating point, rounds the storage matrix to
//! fractions and factorises exactly: the checker never trusts the floats.
//!
//! No external crates: a small `i128` rational with checked arithmetic (panics
//! on overflow instead of silently wrapping). The Lean checker independently
//! verifies the certificate; a tampered copy shows the rejection path.
//!
//! A verified certificate means the stated model is mathematically consistent,
//! not that a physical structure is safe. See DISCLAIMER.md.

use std::fmt::Write as _;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::process::Command;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128, // > 0, gcd(num, den) = 1
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    fn new(num: i128, den: i128) -> Rat {
        assert!(den != 0, "zero denominator");
        let s = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den).max(1);
        Rat { num: s * num / g, den: s * den / g }
    }
    fn int(n: i128) -> Rat {
        Rat { num: n, den: 1 }
    }
    fn is_zero(self) -> bool {
        self.num == 0
    }
    fn json(self) -> String {
        // n/d as "n/d", an integer as itself
        if self.den == 1 { format!("{}", self.num) } else { format!("\"{}/{}\"", self.num, self.den) }
    }
}

const OVF: &str = "rational overflow: use a bignum rational type";

impl Add for Rat {
    type Output = Rat;
    fn add(self, o: Rat) -> Rat {
        let n = self.num.checked_mul(o.den).and_then(|a| o.num.checked_mul(self.den).and_then(|b| a.checked_add(b)));
        Rat::new(n.expect(OVF), self.den.checked_mul(o.den).expect(OVF))
    }
}
impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat { num: -self.num, den: self.den }
    }
}
impl Sub for Rat {
    type Output = Rat;
    fn sub(self, o: Rat) -> Rat {
        self + (-o)
    }
}
impl Mul for Rat {
    type Output = Rat;
    fn mul(self, o: Rat) -> Rat {
        Rat::new(self.num.checked_mul(o.num).expect(OVF), self.den.checked_mul(o.den).expect(OVF))
    }
}
impl Div for Rat {
    type Output = Rat;
    fn div(self, o: Rat) -> Rat {
        assert!(!o.is_zero(), "division by zero");
        Rat::new(self.num.checked_mul(o.den).expect(OVF), self.den.checked_mul(o.num).expect(OVF))
    }
}

struct Truss {
    coords: Vec<Vec<Rat>>,
    elements: Vec<(usize, usize)>,
    loads: Vec<Vec<Rat>>,
    supports: Vec<(usize, Vec<bool>)>,
}

fn warren(panels: usize, load: i128) -> Truss {
    let top = |i: usize| panels + 1 + i;
    let mut coords: Vec<Vec<Rat>> = (0..=panels).map(|i| vec![Rat::int(2 * i as i128), Rat::int(0)]).collect();
    coords.extend((0..panels).map(|i| vec![Rat::int(2 * i as i128 + 1), Rat::int(1)]));
    let mut elements: Vec<(usize, usize)> = (0..panels).map(|i| (i, i + 1)).collect();
    elements.extend((0..panels.saturating_sub(1)).map(|i| (top(i), top(i + 1))));
    for i in 0..panels {
        elements.push((i, top(i)));
        elements.push((top(i), i + 1));
    }
    let mut loads = vec![vec![Rat::int(0); 2]; coords.len()];
    for i in 0..panels {
        loads[top(i)][1] = Rat::int(load);
    }
    let supports = vec![(0, vec![true, true]), (panels, vec![false, true])];
    Truss { coords, elements, loads, supports }
}

/// Exact Gauss-Jordan solve. Unknowns: force densities, then one reaction per restrained DOF.
fn solve(t: &Truss) -> Result<(Vec<Rat>, Vec<Vec<Rat>>), String> {
    let (n, d, m) = (t.coords.len(), t.coords[0].len(), t.elements.len());
    let dofs: Vec<(usize, usize)> = t
        .supports
        .iter()
        .flat_map(|(node, f)| f.iter().enumerate().filter(|(_, &b)| b).map(move |(k, _)| (*node, k)))
        .collect();
    let big_n = n * d;
    if m + dofs.len() != big_n {
        return Err("truss is not statically determinate".into());
    }
    let mut a = vec![vec![Rat::int(0); big_n + 1]; big_n];
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        for k in 0..d {
            a[u * d + k][e] = a[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
            a[v * d + k][e] = a[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
        }
    }
    for (j, &(i, k)) in dofs.iter().enumerate() {
        a[i * d + k][m + j] = Rat::int(1);
    }
    for i in 0..n {
        for k in 0..d {
            a[i * d + k][big_n] = -t.loads[i][k];
        }
    }
    for c in 0..big_n {
        let piv = (c..big_n).find(|&r| !a[r][c].is_zero()).ok_or("singular system: truss is a mechanism")?;
        a.swap(c, piv);
        for r in 0..big_n {
            if r != c && !a[r][c].is_zero() {
                let f = a[r][c] / a[c][c];
                for j in c..=big_n {
                    a[r][j] = a[r][j] - f * a[c][j];
                }
            }
        }
    }
    let q = (0..m).map(|e| a[e][big_n] / a[e][e]).collect();
    let mut r = vec![vec![Rat::int(0); d]; n];
    for (j, &(i, k)) in dofs.iter().enumerate() {
        r[i][k] = a[m + j][big_n] / a[m + j][m + j];
    }
    Ok((q, r))
}

fn matrix(a: &[Vec<Rat>]) -> String {
    let rows: Vec<String> =
        a.iter().map(|row| format!("[{}]", row.iter().map(|x| x.json()).collect::<Vec<_>>().join(","))).collect();
    format!("[{}]", rows.join(","))
}

fn certificate(t: &Truss, q: &[Rat], r: &[Vec<Rat>]) -> String {
    let mut s = format!("{{\"dim\":{},\"coords\":{},\"elements\":[", t.coords[0].len(), matrix(&t.coords));
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        let _ = write!(s, "{}{{\"u\":{},\"v\":{},\"q\":{}}}", if e > 0 { "," } else { "" }, u, v, q[e].json());
    }
    let sup: Vec<String> = t
        .supports
        .iter()
        .map(|(node, f)| {
            let flags: Vec<String> = f.iter().map(|b| b.to_string()).collect();
            format!("{{\"node\":{},\"restrained\":[{}]}}", node, flags.join(","))
        })
        .collect();
    let _ = write!(s, "],\"loads\":{},\"supports\":[{}],\"reactions\":{}}}", matrix(&t.loads), sup.join(","), matrix(r));
    s
}

type Mat = Vec<Vec<Rat>>;

fn vector(v: &[Rat]) -> String {
    format!("[{}]", v.iter().map(|x| x.json()).collect::<Vec<_>>().join(","))
}

/// Exact inverse by Gauss-Jordan elimination.
fn inverse(a: &[Vec<Rat>]) -> Result<Mat, String> {
    let n = a.len();
    let mut m: Mat = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.extend((0..n).map(|j| Rat::int((i == j) as i128)));
            r
        })
        .collect();
    for c in 0..n {
        let piv = (c..n).find(|&r| !m[r][c].is_zero()).ok_or("singular matrix")?;
        m.swap(c, piv);
        let p = m[c][c];
        for j in 0..2 * n {
            m[c][j] = m[c][j] / p;
        }
        for r in 0..n {
            if r != c && !m[r][c].is_zero() {
                let f = m[r][c];
                for j in 0..2 * n {
                    m[r][j] = m[r][j] - f * m[c][j];
                }
            }
        }
    }
    Ok(m.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn matmul(x: &[Vec<Rat>], y: &[Vec<Rat>]) -> Mat {
    let mut z = vec![vec![Rat::int(0); y[0].len()]; x.len()];
    for i in 0..x.len() {
        for k in 0..y.len() {
            for j in 0..y[0].len() {
                z[i][j] = z[i][j] + x[i][k] * y[k][j];
            }
        }
    }
    z
}

fn transpose(x: &[Vec<Rat>]) -> Mat {
    (0..x[0].len()).map(|j| x.iter().map(|row| row[j]).collect()).collect()
}

fn supports_json(t: &Truss) -> String {
    let sup: Vec<String> = t
        .supports
        .iter()
        .map(|(node, f)| {
            let flags: Vec<String> = f.iter().map(|b| b.to_string()).collect();
            format!("{{\"node\":{},\"restrained\":[{}]}}", node, flags.join(","))
        })
        .collect();
    format!("[{}]", sup.join(","))
}

/// Stability certificate: G = S^{-1} for S = [A | E] (determinate trusses).
fn stability_certificate(t: &Truss) -> Result<String, String> {
    let (n, d, m) = (t.coords.len(), t.coords[0].len(), t.elements.len());
    let mut rdofs: Vec<usize> = t
        .supports
        .iter()
        .flat_map(|(node, f)| f.iter().enumerate().filter(|(_, &b)| b).map(move |(k, _)| node * d + k))
        .collect();
    rdofs.sort_unstable();
    rdofs.dedup();
    let size = n * d;
    if m + rdofs.len() != size {
        return Err("this producer handles determinate trusses (m + r = d n)".into());
    }
    let mut s_mat = vec![vec![Rat::int(0); size]; size];
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        for k in 0..d {
            s_mat[u * d + k][e] = s_mat[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
            s_mat[v * d + k][e] = s_mat[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
        }
    }
    for (j, &dof) in rdofs.iter().enumerate() {
        s_mat[dof][m + j] = Rat::int(1);
    }
    let g = inverse(&s_mat)?;
    let elems: Vec<String> = t.elements.iter().map(|&(u, v)| format!("{{\"u\":{u},\"v\":{v}}}")).collect();
    Ok(format!(
        "{{\"kind\":\"truss-stability\",\"dim\":{},\"coords\":{},\"elements\":[{}],\"supports\":{},\"rightInverse\":{}}}",
        d,
        matrix(&t.coords),
        elems.join(","),
        supports_json(t),
        matrix(&g)
    ))
}

/// Rank of a small rational matrix (Gaussian elimination).
fn rank(rows: &[Vec<Rat>]) -> usize {
    let mut m: Mat = rows.to_vec();
    let cols = m.first().map_or(0, |r| r.len());
    let mut r = 0;
    for c in 0..cols {
        if r == m.len() {
            break;
        }
        let Some(piv) = (r..m.len()).find(|&i| !m[i][c].is_zero()) else { continue };
        m.swap(r, piv);
        for i in r + 1..m.len() {
            if m[i][c].is_zero() {
                continue;
            }
            let f = m[i][c] / m[r][c];
            for j in c..cols {
                m[i][j] = m[i][j] - f * m[r][j];
            }
        }
        r += 1;
    }
    r
}

fn independent(rows: &[Vec<Rat>], extra: &[Rat]) -> bool {
    let mut all = rows.to_vec();
    all.push(extra.to_vec());
    rank(&all) == all.len()
}

/// Constraints holding node `v` (JSON fragment, direction row), chosen greedily.
fn held_by(t: &Truss, v: usize, rigid_base: bool, restrained: &[Vec<bool>], incident: &[Vec<usize>],
           placed: &[bool]) -> Vec<(String, Vec<Rat>)> {
    let d = t.coords[0].len();
    let unit = |k: usize| (0..d).map(|i| Rat::int((i == k) as i128)).collect::<Vec<_>>();
    let mut cands: Vec<(String, Vec<Rat>)> = Vec::new();
    if !rigid_base {
        for k in 0..d {
            if restrained[v][k] {
                cands.push((format!("{{\"direction\":{k}}}"), unit(k)));
            }
        }
    }
    for &j in &incident[v] {
        let (a, b) = t.elements[j];
        let w = if a == v { b } else { a };
        if placed[w] {
            let delta = (0..d).map(|i| t.coords[w][i] - t.coords[v][i]).collect();
            cands.push((format!("{{\"element\":{j}}}"), delta));
        }
    }
    let mut chosen: Vec<(String, Vec<Rat>)> = Vec::new();
    for c in cands {
        let rows: Mat = chosen.iter().map(|x| x.1.clone()).collect();
        if chosen.len() < d && independent(&rows, &c.1) {
            chosen.push(c);
        }
    }
    chosen
}

/// Greedy Henneberg-type assembly, same search as `assembly_sequence` in
/// examples/python/englib_cert.py: from the ground (fixed directions =
/// supports) or, with `rigid_base`, relative to d(d+1)/2 base directions.
/// Returns the JSON fragment `,"assembly":[...]` (and `,"base":[...]`).
fn assembly_json(t: &Truss, rigid_base: bool) -> Option<String> {
    let (n, d) = (t.coords.len(), t.coords[0].len());
    let big_d = d * (d + 1) / 2;
    let mut restrained = vec![vec![false; d]; n];
    for (node, f) in &t.supports {
        for k in 0..d {
            restrained[*node][k] |= f[k];
        }
    }
    // rigid motions: translations e_a, then rotations x_l e_k - x_k e_l (k < l)
    let mut modes: Vec<Mat> = Vec::new();
    for a in 0..d {
        modes.push((0..n).map(|_| (0..d).map(|k| Rat::int((k == a) as i128)).collect()).collect());
    }
    for k in 0..d {
        for l in k + 1..d {
            let mut mode = vec![vec![Rat::int(0); d]; n];
            for i in 0..n {
                mode[i][k] = t.coords[i][l];
                mode[i][l] = -t.coords[i][k];
            }
            modes.push(mode);
        }
    }
    let mut incident = vec![Vec::new(); n];
    for (j, &(a, b)) in t.elements.iter().enumerate() {
        incident[a].push(j);
        incident[b].push(j);
    }
    let mut placed = vec![false; n];
    let mut n_placed = 0;
    let (mut steps, mut base): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
    let mut base_rows: Mat = Vec::new();
    let mut work: std::collections::VecDeque<usize> = (0..n).collect();
    let unit = |k: usize| (0..d).map(|i| Rat::int((i == k) as i128)).collect::<Vec<_>>();
    let mut place = |v: usize, chosen: &[(String, Vec<Rat>)], placed: &mut Vec<bool>,
                     work: &mut std::collections::VecDeque<usize>| {
        placed[v] = true;
        let cs: Vec<String> = chosen.iter().map(|c| c.0.clone()).collect();
        steps.push(format!("{{\"node\":{v},\"constraints\":[{}]}}", cs.join(",")));
        for &j in &incident[v] {
            let (a, b) = t.elements[j];
            work.push_back(if a == v { b } else { a });
        }
    };
    while n_placed < n {
        while let Some(v) = work.pop_front() {
            if placed[v] {
                continue;
            }
            let chosen = held_by(t, v, rigid_base, &restrained, &incident, &placed);
            if chosen.len() == d {
                place(v, &chosen, &mut placed, &mut work);
                n_placed += 1;
            }
        }
        if n_placed == n {
            break;
        }
        if !rigid_base {
            return None;
        }
        let mut best: Option<(usize, Vec<(String, Vec<Rat>)>)> = None;
        for v in (0..n).filter(|&v| !placed[v]) {
            let c = held_by(t, v, rigid_base, &restrained, &incident, &placed);
            if best.as_ref().map_or(true, |b| c.len() > b.1.len()) {
                best = Some((v, c));
            }
        }
        let (v, mut chosen) = best?;
        for k in 0..d {
            if chosen.len() == d {
                break;
            }
            let row: Vec<Rat> = modes.iter().map(|mode| mode[v][k]).collect();
            let rows: Mat = chosen.iter().map(|x| x.1.clone()).collect();
            if base_rows.len() < big_d && independent(&rows, &unit(k)) && independent(&base_rows, &row) {
                chosen.push((format!("{{\"direction\":{k}}}"), unit(k)));
                base.push(format!("{{\"node\":{v},\"direction\":{k}}}"));
                base_rows.push(row);
            }
        }
        if chosen.len() < d {
            return None;
        }
        place(v, &chosen, &mut placed, &mut work);
        n_placed += 1;
    }
    if !rigid_base {
        return Some(format!(",\"assembly\":[{}]", steps.join(",")));
    }
    if base_rows.len() != big_d {
        return None;
    }
    // rigid motions at the restrained directions must have rank D
    let mut s_rows: Mat = Vec::new();
    for i in 0..n {
        for k in 0..d {
            if restrained[i][k] {
                s_rows.push(modes.iter().map(|mode| mode[i][k]).collect());
            }
        }
    }
    if rank(&s_rows) < big_d {
        return None;
    }
    Some(format!(",\"assembly\":[{}],\"base\":[{}]", steps.join(","), base.join(",")))
}

/// Assembly certificate: d small integers per node instead of a matrix.
fn assembly_certificate(t: &Truss) -> Result<String, String> {
    let a = assembly_json(t, false)
        .or_else(|| assembly_json(t, true))
        .ok_or("no assembly sequence found")?;
    let elems: Vec<String> = t.elements.iter().map(|&(u, v)| format!("{{\"u\":{u},\"v\":{v}}}")).collect();
    Ok(format!(
        "{{\"kind\":\"truss-stability\",\"dim\":{},\"coords\":{},\"elements\":[{}],\"supports\":{}{}}}",
        t.coords[0].len(),
        matrix(&t.coords),
        elems.join(","),
        supports_json(t),
        a
    ))
}

/// Exact M = L diag(D) L^T (L unit lower triangular); errors unless M is positive definite.
fn ldl(m: &[Vec<Rat>]) -> Result<(Mat, Vec<Rat>), String> {
    let n = m.len();
    let mut l: Mat = (0..n).map(|i| (0..n).map(|j| Rat::int((i == j) as i128)).collect()).collect();
    let mut dv = vec![Rat::int(0); n];
    for j in 0..n {
        let mut dj = m[j][j];
        for k in 0..j {
            dj = dj - l[j][k] * l[j][k] * dv[k];
        }
        if dj.num <= 0 {
            return Err("not positive definite".into());
        }
        dv[j] = dj;
        for i in j + 1..n {
            let mut x = m[i][j];
            for k in 0..j {
                x = x - l[i][k] * l[j][k] * dv[k];
            }
            l[i][j] = x / dj;
        }
    }
    Ok((l, dv))
}

/// Lyapunov certificate: A^T P A - P = -I, eps = 1/2, rho = 1 - 1/(2 trace P).
fn lyapunov_certificate(a: &[Vec<Rat>]) -> Result<String, String> {
    let n = a.len();
    let size = n * n;
    let mut m = vec![vec![Rat::int(0); size]; size];
    let mut rhs = vec![Rat::int(0); size];
    for i in 0..n {
        for j in 0..n {
            let row = i * n + j;
            for k in 0..n {
                for l in 0..n {
                    m[row][k * n + l] = m[row][k * n + l] + a[k][i] * a[l][j];
                }
            }
            m[row][row] = m[row][row] - Rat::int(1);
            rhs[row] = Rat::int(if i == j { -1 } else { 0 });
        }
    }
    let minv = inverse(&m)?;
    let mut p = vec![vec![Rat::int(0); n]; n];
    for i in 0..n {
        for j in 0..n {
            for c in 0..size {
                p[i][j] = p[i][j] + minv[i * n + j][c] * rhs[c];
            }
        }
    }
    let tr = (0..n).fold(Rat::int(0), |acc, i| acc + p[i][i]);
    let eps = Rat::new(1, 2);
    let rho = Rat::int(1) - Rat::int(1) / (Rat::int(2) * tr);
    let atpa = matmul(&matmul(&transpose(a), &p), a);
    let m1: Mat = (0..n).map(|i| (0..n).map(|j| p[i][j] - if i == j { eps } else { Rat::int(0) }).collect()).collect();
    let m2: Mat = (0..n).map(|i| (0..n).map(|j| rho * p[i][j] - atpa[i][j]).collect()).collect();
    let (l1, d1) = ldl(&m1)?;
    let (l2, d2) = ldl(&m2)?;
    Ok(format!(
        "{{\"kind\":\"dlti-lyapunov\",\"A\":{},\"P\":{},\"epsilon\":{},\"rho\":{},\"L1\":{},\"D1\":{},\"L2\":{},\"D2\":{}}}",
        matrix(a),
        matrix(&p),
        eps.json(),
        rho.json(),
        matrix(&l1),
        vector(&d1),
        matrix(&l2),
        vector(&d2)
    ))
}

/// Closed loop A - B K of the sampled double integrator (h = 1, K = (1/4, 7/8)).
fn double_integrator_closed_loop() -> Mat {
    let (h, k1, k2) = (Rat::int(1), Rat::new(1, 4), Rat::new(7, 8));
    let (b0, b1) = (h * h / Rat::int(2), h);
    vec![vec![Rat::int(1) - b0 * k1, h - b0 * k2], vec![Rat::int(0) - b1 * k1, Rat::int(1) - b1 * k2]]
}

/// Continuous Lyapunov certificate: A^T P + P A = -I, eps = 1/(2 trace P^-1), alpha = 1/(4 trace P).
fn ct_lyapunov_certificate(a: &[Vec<Rat>]) -> Result<String, String> {
    let n = a.len();
    let size = n * n;
    let mut m = vec![vec![Rat::int(0); size]; size];
    let mut rhs = vec![Rat::int(0); size];
    for i in 0..n {
        for j in 0..n {
            let row = i * n + j;
            for k in 0..n {
                m[row][k * n + j] = m[row][k * n + j] + a[k][i];
                m[row][i * n + k] = m[row][i * n + k] + a[k][j];
            }
            rhs[row] = Rat::int(if i == j { -1 } else { 0 });
        }
    }
    let minv = inverse(&m)?;
    let mut p = vec![vec![Rat::int(0); n]; n];
    for i in 0..n {
        for j in 0..n {
            for c in 0..size {
                p[i][j] = p[i][j] + minv[i * n + j][c] * rhs[c];
            }
        }
    }
    let pinv = inverse(&p)?;
    let tr = (0..n).fold(Rat::int(0), |acc, i| acc + p[i][i]);
    let tr_inv = (0..n).fold(Rat::int(0), |acc, i| acc + pinv[i][i]);
    let eps = Rat::int(1) / (Rat::int(2) * tr_inv);
    let alpha = Rat::int(1) / (Rat::int(4) * tr);
    let (atp, pa) = (matmul(&transpose(a), &p), matmul(&p, a));
    let m1: Mat = (0..n).map(|i| (0..n).map(|j| p[i][j] - if i == j { eps } else { Rat::int(0) }).collect()).collect();
    let m2: Mat =
        (0..n).map(|i| (0..n).map(|j| -(atp[i][j] + pa[i][j]) - Rat::int(2) * alpha * p[i][j]).collect()).collect();
    let (l1, d1) = ldl(&m1)?;
    let (l2, d2) = ldl(&m2)?;
    Ok(format!(
        "{{\"kind\":\"ctlti-lyapunov\",\"A\":{},\"P\":{},\"epsilon\":{},\"alpha\":{},\"L1\":{},\"D1\":{},\"L2\":{},\"D2\":{}}}",
        matrix(a),
        matrix(&p),
        eps.json(),
        alpha.json(),
        matrix(&l1),
        vector(&d1),
        matrix(&l2),
        vector(&d2)
    ))
}

// ---- H-infinity (bounded-real) certificates: floating-point Riccati solve, exact check ----

/// Doubling steps; bisection steps on gamma; relative margin on gamma^2; grids of gamma^2 and P.
const SDA_ITERATIONS: usize = 100;
const BISECTION_STEPS: usize = 30;
const GAMMA2_MARGIN: f64 = 0.01;
const GAMMA2_GRID: i128 = 10000;
const P_GRID: i128 = 10000;
/// Strict margins delta tried in the Riccati equation, and the one used to estimate gamma.
const DELTAS: [f64; 3] = [1e-3, 1e-2, 1e-4];
const ESTIMATE_DELTA: f64 = 1e-6;

type FMat = Vec<Vec<f64>>;

fn fmat(x: &[Vec<Rat>]) -> FMat {
    x.iter().map(|r| r.iter().map(|v| v.num as f64 / v.den as f64).collect()).collect()
}
fn fmm(x: &FMat, y: &FMat) -> FMat {
    let mut z = vec![vec![0.0; y[0].len()]; x.len()];
    for i in 0..x.len() {
        for k in 0..y.len() {
            for j in 0..y[0].len() {
                z[i][j] += x[i][k] * y[k][j];
            }
        }
    }
    z
}
fn ftr(x: &FMat) -> FMat {
    (0..x[0].len()).map(|j| x.iter().map(|r| r[j]).collect()).collect()
}
fn fadd(x: &FMat, y: &FMat) -> FMat {
    x.iter().zip(y).map(|(r, s)| r.iter().zip(s).map(|(a, b)| a + b).collect()).collect()
}
fn fsub(x: &FMat, y: &FMat) -> FMat {
    x.iter().zip(y).map(|(r, s)| r.iter().zip(s).map(|(a, b)| a - b).collect()).collect()
}
fn feye(n: usize) -> FMat {
    (0..n).map(|i| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect()).collect()
}
fn amax(x: &FMat) -> f64 {
    x.iter().flatten().fold(0.0, |m: f64, v| m.max(v.abs()))
}

/// Inverse by Gauss-Jordan elimination with partial pivoting; None when singular.
fn finv(a: &FMat) -> Option<FMat> {
    let n = a.len();
    let mut m: FMat = a.iter().zip(feye(n)).map(|(r, e)| r.iter().copied().chain(e).collect()).collect();
    for c in 0..n {
        let mut piv = c;
        for r in c + 1..n {
            if m[r][c].abs() > m[piv][c].abs() {
                piv = r;
            }
        }
        if m[piv][c] == 0.0 {
            return None;
        }
        m.swap(c, piv);
        let p = m[c][c];
        for j in 0..2 * n {
            m[c][j] /= p;
        }
        for r in 0..n {
            if r != c {
                let f = m[r][c];
                for j in 0..2 * n {
                    m[r][j] -= f * m[c][j];
                }
            }
        }
    }
    Some(m.into_iter().map(|r| r[n..].to_vec()).collect())
}

/// Whether a symmetric float matrix is positive definite (Cholesky).
fn chol_ok(m: &FMat) -> bool {
    let n = m.len();
    let mut l = vec![vec![0.0; n]; n];
    for j in 0..n {
        let mut d = m[j][j];
        for k in 0..j {
            d -= l[j][k] * l[j][k];
        }
        if !(d > 0.0) {
            return false;
        }
        l[j][j] = d.sqrt();
        for i in j + 1..n {
            let mut x = m[i][j];
            for k in 0..j {
                x -= l[i][k] * l[j][k];
            }
            l[i][j] = x / l[j][j];
        }
    }
    true
}

/// The bounded-real storage P for gamma^2 = g2 (floats): the stabilising solution of
/// P = A^T P A + Q + X R^-1 X^T, X = A^T P B + C^T D, R = g2 I - B^T P B - D^T D,
/// Q = C^T C + delta I, by the structure-preserving doubling algorithm; None when it fails.
fn sda(s: &[FMat; 4], g2: f64, delta: f64) -> Option<FMat> {
    let (a, b, c, d) = (&s[0], &s[1], &s[2], &s[3]);
    let n = a.len();
    let id = feye(n);
    let dtd = fmm(&ftr(d), d);
    let rb: FMat = dtd
        .iter()
        .enumerate()
        .map(|(i, r)| r.iter().enumerate().map(|(j, v)| v - if i == j { g2 } else { 0.0 }).collect())
        .collect();
    let rbi = finv(&rb)?;
    let sm = fmm(&ftr(c), d);
    let q = fadd(&fmm(&ftr(c), c), &id.iter().map(|r| r.iter().map(|v| delta * v).collect()).collect());
    let mut ak = fsub(a, &fmm(&fmm(b, &rbi), &ftr(&sm)));
    let mut gk = fmm(&fmm(b, &rbi), &ftr(b));
    let mut hk = fsub(&q, &fmm(&fmm(&sm, &rbi), &ftr(&sm)));
    let mut converged = false;
    for _ in 0..SDA_ITERATIONS {
        let w = finv(&fadd(&id, &fmm(&gk, &hk)))?;
        let aw = fmm(&ak, &w);
        let an = fmm(&aw, &ak);
        let gn = fadd(&gk, &fmm(&fmm(&aw, &gk), &ftr(&ak)));
        let hn = fadd(&hk, &fmm(&fmm(&ftr(&ak), &hk), &fmm(&w, &ak)));
        let size = amax(&hn);
        if !size.is_finite() || size > 1e12 {
            return None;
        }
        converged = amax(&fsub(&hn, &hk)) <= 1e-13 * size;
        ak = an;
        gk = gn;
        hk = hn;
        if converged {
            break;
        }
    }
    if !converged {
        return None;
    }
    let p: FMat = (0..n).map(|i| (0..n).map(|j| (hk[i][j] + hk[j][i]) / 2.0).collect()).collect();
    let btpb = fmm(&fmm(&ftr(b), &p), b);
    let r: FMat = btpb
        .iter()
        .enumerate()
        .map(|(i, row)| row.iter().enumerate().map(|(j, v)| (if i == j { g2 } else { 0.0 }) - v - dtd[i][j]).collect())
        .collect();
    if !chol_ok(&r) || !chol_ok(&p) {
        return None;
    }
    let ri = finv(&r)?;
    let x = fadd(&fmm(&fmm(&ftr(a), &p), b), &sm);
    let res = fsub(&fadd(&fadd(&fmm(&fmm(&ftr(a), &p), a), &q), &fmm(&fmm(&x, &ri), &ftr(&x))), &p);
    if amax(&res) > 1e-9 * amax(&p) {
        None
    } else {
        Some(p)
    }
}

/// Floating-point estimate of the H-infinity norm: bisection on whether the Riccati solve settles.
fn hinf_estimate(s: &[FMat; 4]) -> Result<f64, String> {
    let (mut lo, mut hi) = (0.0, 1.0);
    while sda(s, hi * hi, ESTIMATE_DELTA).is_none() {
        hi *= 2.0;
        if hi > 1e9 {
            return Err("no finite gain found (is A unstable?)".into());
        }
    }
    for _ in 0..BISECTION_STEPS {
        let mid = (lo + hi) / 2.0;
        if sda(s, mid * mid, ESTIMATE_DELTA).is_some() {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Ok(hi)
}

/// Cayley transform (alpha = 1): a discrete system with the same H-infinity norm and storage.
fn cayley(s: [FMat; 4]) -> Result<[FMat; 4], String> {
    let [a, b, c, d] = s;
    let id = feye(a.len());
    let fm = finv(&fsub(&id, &a)).ok_or("I - A is singular")?;
    let ad = fmm(&fadd(&id, &a), &fm);
    let r = 2f64.sqrt();
    let bd = fmm(&fm, &b).iter().map(|row| row.iter().map(|v| r * v).collect()).collect();
    let cf = fmm(&c, &fm);
    let cd = cf.iter().map(|row| row.iter().map(|v| r * v).collect()).collect();
    let dd = fadd(&d, &fmm(&cf, &b));
    Ok([ad, bd, cd, dd])
}

/// The exact bounded-real matrix (discrete or continuous).
fn br_matrix(a: &Mat, b: &Mat, c: &Mat, d: &Mat, p: &Mat, g2: Rat, ct: bool) -> Mat {
    let (n, m) = (a.len(), b[0].len());
    let (ctc, ctd, dtd) = (matmul(&transpose(c), c), matmul(&transpose(c), d), matmul(&transpose(d), d));
    let atp = matmul(&transpose(a), p);
    let (atpa, atpb, pa, pb) = (matmul(&atp, a), matmul(&atp, b), matmul(p, a), matmul(p, b));
    let btpb = matmul(&matmul(&transpose(b), p), b);
    let mut x = vec![vec![Rat::int(0); n + m]; n + m];
    for i in 0..n {
        for j in 0..n {
            x[i][j] = if ct { -(atp[i][j] + pa[i][j]) - ctc[i][j] } else { p[i][j] - atpa[i][j] - ctc[i][j] };
        }
        for j in 0..m {
            x[i][n + j] = -((if ct { pb[i][j] } else { atpb[i][j] }) + ctd[i][j]);
            x[n + j][i] = x[i][n + j];
        }
    }
    for i in 0..m {
        for j in 0..m {
            let g = if i == j { g2 } else { Rat::int(0) };
            x[n + i][n + j] = if ct { g - dtd[i][j] } else { g - (btpb[i][j] + dtd[i][j]) };
        }
    }
    x
}

/// Bounded-real certificate: the energy gain from w to z is at most gamma (gamma^2 rounded up on a grid).
fn bounded_real_certificate(sys: &[Mat; 4], ct: bool) -> Result<String, String> {
    let [a, b, c, d] = sys;
    let f = [fmat(a), fmat(b), fmat(c), fmat(d)];
    let s = if ct { cayley(f)? } else { f };
    let est = hinf_estimate(&s)?;
    let g2 = Rat::new((est * est * (1.0 + GAMMA2_MARGIN) * GAMMA2_GRID as f64).ceil() as i128, GAMMA2_GRID);
    let n = a.len();
    for delta in DELTAS {
        let Some(pf) = sda(&s, g2.num as f64 / g2.den as f64, delta) else { continue };
        let round = |v: f64| Rat::new((v * P_GRID as f64 + 0.5).floor() as i128, P_GRID);
        let p: Mat =
            (0..n).map(|i| (0..n).map(|j| (round(pf[i][j]) + round(pf[j][i])) / Rat::int(2)).collect()).collect();
        let (Ok((l0, d0)), Ok((lm, dm))) = (ldl(&p), ldl(&br_matrix(a, b, c, d, &p, g2, ct))) else { continue };
        return Ok(format!(
            "{{\"kind\":\"{}-bounded-real\",\"A\":{},\"B\":{},\"C\":{},\"D\":{},\"P\":{},\"gamma2\":{},\"L0\":{},\"D0\":{},\"LM\":{},\"DM\":{}}}",
            if ct { "ctlti" } else { "dlti" },
            matrix(a),
            matrix(b),
            matrix(c),
            matrix(d),
            matrix(&p),
            g2.json(),
            matrix(&l0),
            vector(&d0),
            matrix(&lm),
            vector(&dm)
        ));
    }
    Err("no bounded-real certificate found".into())
}

/// A damped oscillator (omega0^2 = 4, 2 zeta omega0 = 2, zeta = 1/2) pushed by w, position out:
/// continuous (x' = v, v' = -4x - 2v + w) or sampled (h = 1/10, semi-implicit Euler).
fn oscillator(sampled: bool) -> [Mat; 4] {
    let r = Rat::new;
    let (c, d) = (vec![vec![r(1, 1), r(0, 1)]], vec![vec![r(0, 1)]]);
    if sampled {
        [vec![vec![r(24, 25), r(2, 25)], vec![r(-2, 5), r(4, 5)]], vec![vec![r(1, 100)], vec![r(1, 10)]], c, d]
    } else {
        [vec![vec![r(0, 1), r(1, 1)], vec![r(-4, 1), r(-2, 1)]], vec![vec![r(0, 1)], vec![r(1, 1)]], c, d]
    }
}

fn check(root: &str, files: &[&str]) -> i32 {
    Command::new(format!("{root}/scripts/englib-check"))
        .args(files)
        .status()
        .map(|s| s.code().unwrap_or(-1))
        .unwrap_or(-1)
}

fn main() {
    let panels: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(4);
    let root = std::env::var("ENGLIB_HOME").unwrap_or_else(|_| "../..".into());
    let t = warren(panels, -10);
    let (mut q, r) = solve(&t).unwrap_or_else(|e| {
        eprintln!("solver error: {e}");
        std::process::exit(2)
    });
    std::fs::write("warren_rust.json", certificate(&t, &q, &r)).expect("write certificate");
    q[0] = q[0] + Rat::int(1); // tamper with one force density
    std::fs::write("warren_rust_tampered.json", certificate(&t, &q, &r)).expect("write certificate");
    let produce = || -> Result<(), String> {
        std::fs::write("warren_rust_stability.json", stability_certificate(&t)?).map_err(|e| e.to_string())?;
        std::fs::write("warren_rust_assembly.json", assembly_certificate(&t)?).map_err(|e| e.to_string())?;
        std::fs::write("lyapunov_rust.json", lyapunov_certificate(&double_integrator_closed_loop())?)
            .map_err(|e| e.to_string())?;
        std::fs::write("ctlyapunov_rust.json", ct_lyapunov_certificate(&oscillator(false)[0])?)
            .map_err(|e| e.to_string())?;
        let br = bounded_real_certificate(&oscillator(true), false)?;
        std::fs::write("bounded_real_rust.json", &br).map_err(|e| e.to_string())?;
        std::fs::write("bounded_real_ct_rust.json", bounded_real_certificate(&oscillator(false), true)?)
            .map_err(|e| e.to_string())?;
        // tamper: claim a 10 % smaller gamma^2 with the same storage matrix
        let at = br.find("\"gamma2\":").ok_or("no gamma2")? + 9;
        // "n/d", or an integer
        let end = if br[at..].starts_with('"') {
            at + 1 + br[at + 1..].find('"').ok_or("bad gamma2")? + 1
        } else {
            at + br[at..].find(|ch| ch == ',' || ch == '}').ok_or("bad gamma2")?
        };
        let nums: Vec<i128> = br[at..end]
            .split(|ch: char| !(ch.is_ascii_digit() || ch == '-'))
            .filter(|t| !t.is_empty())
            .map(|t| t.parse().unwrap())
            .collect();
        let g2 = Rat::new(nums[0] * 9, nums.get(1).copied().unwrap_or(1) * 10);
        std::fs::write("bounded_real_rust_tampered.json", format!("{}{}{}", &br[..at], g2.json(), &br[end..]))
            .map_err(|e| e.to_string())
    };
    produce().unwrap_or_else(|e| {
        eprintln!("producer error: {e}");
        std::process::exit(2)
    });
    let ok = check(
        &root,
        &[
            "warren_rust.json",
            "warren_rust_stability.json",
            "warren_rust_assembly.json",
            "lyapunov_rust.json",
            "ctlyapunov_rust.json",
            "bounded_real_rust.json",
            "bounded_real_ct_rust.json",
        ],
    ) == 0
        && check(&root, &["warren_rust_tampered.json"]) == 1
        && check(&root, &["bounded_real_rust_tampered.json"]) == 1;
    println!(
        "{}",
        if ok {
            "as expected: equilibrium, stability (inverse and assembly), Lyapunov (discrete and continuous) and H-infinity (discrete and continuous) certificates verified, tampered rejected"
        } else {
            "UNEXPECTED checker result"
        }
    );
    std::process::exit(if ok { 0 } else { 1 });
}
