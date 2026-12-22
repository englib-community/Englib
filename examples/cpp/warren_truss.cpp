// Englib certificates from C++17: exact rational producers, Lean check.
//
//   make && ./warren_truss [PANELS]
//
// Certificates produced for a Warren truss, a controller and an oscillator:
//   * truss-equilibrium: exact solve of the nodal equilibrium equations;
//   * truss-stability:   exact inverse of the statics matrix [A | E]
//                        (statically determinate trusses: m + r = d n);
//   * dlti-lyapunov:     exact Lyapunov certificate for the closed loop of a
//                        sampled double integrator under state feedback;
//   * ctlti-lyapunov:    exact Lyapunov certificate for a damped oscillator;
//   * dlti-bounded-real, ctlti-bounded-real: the H-infinity energy gain of the
//                        oscillator (sampled and continuous): a floating-point
//                        Riccati solve, the storage matrix rounded to fractions
//                        and factorised exactly (the checker never trusts floats).
// The producers (the untrusted, "imperative" part) use 64-bit rationals with
// overflow detection. The Lean checker (`scripts/englib-check`) then verifies
// the certificates independently. A tampered copy shows the rejection path.
//
// A verified certificate means the stated model is mathematically consistent,
// not that a physical structure is safe. See DISCLAIMER.md.

#include <algorithm>
#include <cinttypes>
#include <cmath>
#include <optional>
#include <cstdint>
#include <deque>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <utility>
#include <vector>

struct Rat {
  int64_t num = 0, den = 1;  // invariant: den > 0, gcd(num, den) = 1
  Rat() = default;
  Rat(int64_t n, int64_t d = 1) {
    if (d == 0) throw std::domain_error("zero denominator");
    __int128 nn = n, dd = d;
    if (dd < 0) { nn = -nn; dd = -dd; }
    set(nn, dd);
  }
  void set(__int128 n, __int128 d) {
    __int128 a = n < 0 ? -n : n, b = d;
    while (b != 0) { __int128 t = a % b; a = b; b = t; }
    if (a > 1) { n /= a; d /= a; }
    if (n > INT64_MAX || n < INT64_MIN || d > INT64_MAX)
      throw std::overflow_error("rational overflow: use a bignum rational type");
    num = static_cast<int64_t>(n); den = static_cast<int64_t>(d);
  }
  static Rat make(__int128 n, __int128 d) { Rat r; if (d < 0) { n = -n; d = -d; } r.set(n, d); return r; }
  friend Rat operator+(Rat a, Rat b) { return make((__int128)a.num * b.den + (__int128)b.num * a.den, (__int128)a.den * b.den); }
  friend Rat operator-(Rat a, Rat b) { return make((__int128)a.num * b.den - (__int128)b.num * a.den, (__int128)a.den * b.den); }
  friend Rat operator*(Rat a, Rat b) { return make((__int128)a.num * b.num, (__int128)a.den * b.den); }
  friend Rat operator/(Rat a, Rat b) {
    if (b.num == 0) throw std::domain_error("division by zero");
    return make((__int128)a.num * b.den, (__int128)a.den * b.num);
  }
  Rat operator-() const { return make(-(__int128)num, den); }
  bool isZero() const { return num == 0; }
  std::string json() const {
    std::ostringstream s;  // n/d as "n/d", an integer as itself
    if (den == 1) s << num; else s << '"' << num << '/' << den << '"';
    return s.str();
  }
};

struct Support { int node; std::vector<bool> restrained; };

struct Truss {
  std::vector<std::vector<Rat>> coords, loads;
  std::vector<std::pair<int, int>> elements;
  std::vector<Support> supports;
  int n() const { return (int)coords.size(); }
  int dim() const { return coords.empty() ? 0 : (int)coords[0].size(); }
};

Truss warren(int panels, int64_t load = -10) {
  Truss t;
  for (int i = 0; i <= panels; ++i) t.coords.push_back({Rat(2 * i), Rat(0)});
  for (int i = 0; i < panels; ++i) t.coords.push_back({Rat(2 * i + 1), Rat(1)});
  auto top = [&](int i) { return panels + 1 + i; };
  for (int i = 0; i < panels; ++i) t.elements.push_back({i, i + 1});
  for (int i = 0; i + 1 < panels; ++i) t.elements.push_back({top(i), top(i + 1)});
  for (int i = 0; i < panels; ++i) { t.elements.push_back({i, top(i)}); t.elements.push_back({top(i), i + 1}); }
  t.loads.assign(t.n(), {Rat(0), Rat(0)});
  for (int i = 0; i < panels; ++i) t.loads[top(i)] = {Rat(0), Rat(load)};
  t.supports = {{0, {true, true}}, {panels, {false, true}}};
  return t;
}

// Unknowns: q_0..q_{m-1}, then one reaction per restrained DOF.
std::pair<std::vector<Rat>, std::vector<std::vector<Rat>>> solve(const Truss& t) {
  const int d = t.dim(), m = (int)t.elements.size();
  std::vector<std::pair<int, int>> dofs;
  for (auto& s : t.supports)
    for (int k = 0; k < d; ++k)
      if (s.restrained[k]) dofs.push_back({s.node, k});
  const int N = t.n() * d;
  if (m + (int)dofs.size() != N) throw std::runtime_error("truss is not statically determinate");
  std::vector<std::vector<Rat>> M(N, std::vector<Rat>(N + 1));
  for (int e = 0; e < m; ++e) {
    auto [u, v] = t.elements[e];
    for (int k = 0; k < d; ++k) {
      M[u * d + k][e] = M[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
      M[v * d + k][e] = M[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
    }
  }
  for (int j = 0; j < (int)dofs.size(); ++j) M[dofs[j].first * d + dofs[j].second][m + j] = Rat(1);
  for (int i = 0; i < t.n(); ++i)
    for (int k = 0; k < d; ++k) M[i * d + k][N] = -t.loads[i][k];
  for (int c = 0; c < N; ++c) {  // Gauss-Jordan elimination
    int piv = c;
    while (piv < N && M[piv][c].isZero()) ++piv;
    if (piv == N) throw std::runtime_error("singular system: truss is a mechanism");
    std::swap(M[c], M[piv]);
    for (int r = 0; r < N; ++r) {
      if (r == c || M[r][c].isZero()) continue;
      Rat f = M[r][c] / M[c][c];
      for (int j = c; j <= N; ++j) M[r][j] = M[r][j] - f * M[c][j];
    }
  }
  std::vector<Rat> q(m);
  for (int e = 0; e < m; ++e) q[e] = M[e][N] / M[e][e];
  std::vector<std::vector<Rat>> r(t.n(), std::vector<Rat>(d));
  for (int j = 0; j < (int)dofs.size(); ++j) r[dofs[j].first][dofs[j].second] = M[m + j][N] / M[m + j][m + j];
  return {q, r};
}

std::string matrixJson(const std::vector<std::vector<Rat>>& a) {
  std::string s = "[";
  for (size_t i = 0; i < a.size(); ++i) {
    s += (i ? "," : "") + std::string("[");
    for (size_t k = 0; k < a[i].size(); ++k) s += (k ? "," : "") + a[i][k].json();
    s += "]";
  }
  return s + "]";
}

std::string certificate(const Truss& t, const std::vector<Rat>& q, const std::vector<std::vector<Rat>>& r) {
  std::string s = "{\"dim\":" + std::to_string(t.dim()) + ",\"coords\":" + matrixJson(t.coords) + ",\"elements\":[";
  for (size_t e = 0; e < t.elements.size(); ++e)
    s += (e ? "," : "") + std::string("{\"u\":") + std::to_string(t.elements[e].first) +
         ",\"v\":" + std::to_string(t.elements[e].second) + ",\"q\":" + q[e].json() + "}";
  s += "],\"loads\":" + matrixJson(t.loads) + ",\"supports\":[";
  for (size_t j = 0; j < t.supports.size(); ++j) {
    s += (j ? "," : "") + std::string("{\"node\":") + std::to_string(t.supports[j].node) + ",\"restrained\":[";
    for (size_t k = 0; k < t.supports[j].restrained.size(); ++k)
      s += (k ? "," : "") + std::string(t.supports[j].restrained[k] ? "true" : "false");
    s += "]}";
  }
  return s + "],\"reactions\":" + matrixJson(r) + "}";
}

using Mat = std::vector<std::vector<Rat>>;

std::string vectorJson(const std::vector<Rat>& v) {
  std::string s = "[";
  for (size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + v[i].json();
  return s + "]";
}

// Exact inverse by Gauss-Jordan elimination (throws if singular).
Mat inverse(Mat M) {
  const int n = (int)M.size();
  for (int i = 0; i < n; ++i) { M[i].resize(2 * n); M[i][n + i] = Rat(1); }
  for (int c = 0; c < n; ++c) {
    int piv = c;
    while (piv < n && M[piv][c].isZero()) ++piv;
    if (piv == n) throw std::runtime_error("singular matrix");
    std::swap(M[c], M[piv]);
    Rat p = M[c][c];
    for (int j = 0; j < 2 * n; ++j) M[c][j] = M[c][j] / p;
    for (int r = 0; r < n; ++r) {
      if (r == c || M[r][c].isZero()) continue;
      Rat f = M[r][c];
      for (int j = 0; j < 2 * n; ++j) M[r][j] = M[r][j] - f * M[c][j];
    }
  }
  Mat inv(n);
  for (int i = 0; i < n; ++i) inv[i].assign(M[i].begin() + n, M[i].end());
  return inv;
}

Mat matmul(const Mat& X, const Mat& Y) {
  Mat Z(X.size(), std::vector<Rat>(Y[0].size()));
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t k = 0; k < Y.size(); ++k)
      for (size_t j = 0; j < Y[0].size(); ++j) Z[i][j] = Z[i][j] + X[i][k] * Y[k][j];
  return Z;
}

Mat transpose(const Mat& X) {
  Mat T(X[0].size(), std::vector<Rat>(X.size()));
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t j = 0; j < X[0].size(); ++j) T[j][i] = X[i][j];
  return T;
}

std::string supportsJson(const Truss& t) {
  std::string s = "[";
  for (size_t j = 0; j < t.supports.size(); ++j) {
    s += (j ? "," : "") + std::string("{\"node\":") + std::to_string(t.supports[j].node) + ",\"restrained\":[";
    for (size_t k = 0; k < t.supports[j].restrained.size(); ++k)
      s += (k ? "," : "") + std::string(t.supports[j].restrained[k] ? "true" : "false");
    s += "]}";
  }
  return s + "]";
}

// Stability certificate: S = [A | E] with rows node*d+k and columns
// (elements, then restrained DOFs sorted by node*d+k); G = S^{-1}.
std::string stabilityCertificate(const Truss& t) {
  const int d = t.dim(), m = (int)t.elements.size(), N = t.n() * d;
  std::vector<int> rdofs;
  for (auto& s : t.supports)
    for (int k = 0; k < d; ++k)
      if (s.restrained[k]) rdofs.push_back(s.node * d + k);
  std::sort(rdofs.begin(), rdofs.end());
  rdofs.erase(std::unique(rdofs.begin(), rdofs.end()), rdofs.end());
  if (m + (int)rdofs.size() != N)
    throw std::runtime_error("this producer handles determinate trusses (m + r = d n); "
                             "see examples/python/englib_cert.py for the general case");
  Mat S(N, std::vector<Rat>(N));
  for (int e = 0; e < m; ++e) {
    auto [u, v] = t.elements[e];
    for (int k = 0; k < d; ++k) {
      S[u * d + k][e] = S[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
      S[v * d + k][e] = S[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
    }
  }
  for (int j = 0; j < (int)rdofs.size(); ++j) S[rdofs[j]][m + j] = Rat(1);
  Mat G = inverse(S);  // throws "singular matrix" if the truss is a mechanism
  std::string s = "{\"kind\":\"truss-stability\",\"dim\":" + std::to_string(d) +
                  ",\"coords\":" + matrixJson(t.coords) + ",\"elements\":[";
  for (int e = 0; e < m; ++e)
    s += (e ? "," : "") + std::string("{\"u\":") + std::to_string(t.elements[e].first) +
         ",\"v\":" + std::to_string(t.elements[e].second) + "}";
  return s + "],\"supports\":" + supportsJson(t) + ",\"rightInverse\":" + matrixJson(G) + "}";
}

// Rank of a small rational matrix (Gaussian elimination).
int rank(Mat M) {
  int r = 0;
  const int cols = M.empty() ? 0 : (int)M[0].size();
  for (int c = 0; c < cols && r < (int)M.size(); ++c) {
    int piv = r;
    while (piv < (int)M.size() && M[piv][c].isZero()) ++piv;
    if (piv == (int)M.size()) continue;
    std::swap(M[r], M[piv]);
    for (int i = r + 1; i < (int)M.size(); ++i) {
      if (M[i][c].isZero()) continue;
      Rat f = M[i][c] / M[r][c];
      for (int j = c; j < cols; ++j) M[i][j] = M[i][j] - f * M[r][j];
    }
    ++r;
  }
  return r;
}

bool independent(Mat rows, const std::vector<Rat>& extra) {
  rows.push_back(extra);
  return rank(rows) == (int)rows.size();
}

// Greedy Henneberg-type assembly, same search as assembly_sequence in
// examples/python/englib_cert.py: from the ground (fixed directions =
// supports) or, with rigidBase, relative to d(d+1)/2 base directions.
// Returns the JSON fragment ,"assembly":[...] (and ,"base":[...]) or "".
std::string assemblyJson(const Truss& t, bool rigidBase) {
  const int n = t.n(), d = t.dim(), D = d * (d + 1) / 2;
  std::vector<std::vector<bool>> restrained(n, std::vector<bool>(d, false));
  for (auto& s : t.supports)
    for (int k = 0; k < d; ++k) if (s.restrained[k]) restrained[s.node][k] = true;
  // rigid motions: translations e_a, then rotations x_l e_k - x_k e_l (k < l)
  std::vector<Mat> modes;
  for (int a = 0; a < d; ++a) {
    Mat mode(n, std::vector<Rat>(d));
    for (int i = 0; i < n; ++i) mode[i][a] = Rat(1);
    modes.push_back(mode);
  }
  for (int k = 0; k < d; ++k)
    for (int l = k + 1; l < d; ++l) {
      Mat mode(n, std::vector<Rat>(d));
      for (int i = 0; i < n; ++i) { mode[i][k] = t.coords[i][l]; mode[i][l] = -t.coords[i][k]; }
      modes.push_back(mode);
    }
  std::vector<std::vector<int>> incident(n);
  for (int j = 0; j < (int)t.elements.size(); ++j) {
    incident[t.elements[j].first].push_back(j);
    incident[t.elements[j].second].push_back(j);
  }
  auto unit = [&](int k) { std::vector<Rat> e(d); e[k] = Rat(1); return e; };
  std::vector<bool> placed(n, false);
  int nPlaced = 0;
  std::string steps, base;
  Mat baseRows;
  struct Con { std::string json; std::vector<Rat> row; };
  auto heldBy = [&](int v) {
    std::vector<Con> cands, chosen;
    if (!rigidBase)
      for (int k = 0; k < d; ++k)
        if (restrained[v][k]) cands.push_back({"{\"direction\":" + std::to_string(k) + "}", unit(k)});
    for (int j : incident[v]) {
      int w = t.elements[j].first == v ? t.elements[j].second : t.elements[j].first;
      if (!placed[w]) continue;
      std::vector<Rat> delta(d);
      for (int i = 0; i < d; ++i) delta[i] = t.coords[w][i] - t.coords[v][i];
      cands.push_back({"{\"element\":" + std::to_string(j) + "}", delta});
    }
    for (auto& c : cands) {
      Mat rows;
      for (auto& x : chosen) rows.push_back(x.row);
      if ((int)chosen.size() < d && independent(rows, c.row)) chosen.push_back(c);
    }
    return chosen;
  };
  std::deque<int> work;
  auto place = [&](int v, const std::vector<Con>& chosen) {
    placed[v] = true; ++nPlaced;
    steps += std::string(steps.empty() ? "" : ",") + "{\"node\":" + std::to_string(v) + ",\"constraints\":[";
    for (size_t i = 0; i < chosen.size(); ++i) steps += (i ? "," : "") + chosen[i].json;
    steps += "]}";
    for (int j : incident[v])
      work.push_back(t.elements[j].first == v ? t.elements[j].second : t.elements[j].first);
  };
  for (int v = 0; v < n; ++v) work.push_back(v);
  while (nPlaced < n) {
    while (!work.empty()) {
      int v = work.front(); work.pop_front();
      if (placed[v]) continue;
      auto chosen = heldBy(v);
      if ((int)chosen.size() == d) place(v, chosen);
    }
    if (nPlaced == n) break;
    if (!rigidBase) return "";
    int best = -1;
    std::vector<Con> chosen;
    for (int v = 0; v < n; ++v) {
      if (placed[v]) continue;
      auto c = heldBy(v);
      if (best < 0 || c.size() > chosen.size()) { best = v; chosen = c; }
    }
    for (int k = 0; k < d && (int)chosen.size() < d; ++k) {
      std::vector<Rat> row;
      for (auto& mode : modes) row.push_back(mode[best][k]);
      Mat rows;
      for (auto& x : chosen) rows.push_back(x.row);
      if ((int)baseRows.size() < D && independent(rows, unit(k)) && independent(baseRows, row)) {
        chosen.push_back({"{\"direction\":" + std::to_string(k) + "}", unit(k)});
        base += std::string(base.empty() ? "" : ",") + "{\"node\":" + std::to_string(best) +
                ",\"direction\":" + std::to_string(k) + "}";
        baseRows.push_back(row);
      }
    }
    if ((int)chosen.size() < d) return "";
    place(best, chosen);
  }
  if (!rigidBase) return ",\"assembly\":[" + steps + "]";
  if ((int)baseRows.size() != D) return "";
  Mat S;  // rigid motions at the restrained directions: must have rank D
  for (int i = 0; i < n; ++i)
    for (int k = 0; k < d; ++k)
      if (restrained[i][k]) {
        std::vector<Rat> row;
        for (auto& mode : modes) row.push_back(mode[i][k]);
        S.push_back(row);
      }
  if (rank(S) < D) return "";
  return ",\"assembly\":[" + steps + "],\"base\":[" + base + "]";
}

// Assembly certificate: d small integers per node instead of a matrix.
std::string assemblyCertificate(const Truss& t) {
  std::string a = assemblyJson(t, false);
  if (a.empty()) a = assemblyJson(t, true);
  if (a.empty()) throw std::runtime_error("no assembly sequence found");
  const int m = (int)t.elements.size();
  std::string s = "{\"kind\":\"truss-stability\",\"dim\":" + std::to_string(t.dim()) +
                  ",\"coords\":" + matrixJson(t.coords) + ",\"elements\":[";
  for (int e = 0; e < m; ++e)
    s += (e ? "," : "") + std::string("{\"u\":") + std::to_string(t.elements[e].first) +
         ",\"v\":" + std::to_string(t.elements[e].second) + "}";
  return s + "],\"supports\":" + supportsJson(t) + a + "}";
}

// Exact M = L diag(D) L^T (L unit lower triangular); throws unless M is positive definite.
void ldl(const Mat& M, Mat& L, std::vector<Rat>& D) {
  const int n = (int)M.size();
  L.assign(n, std::vector<Rat>(n));
  D.assign(n, Rat(0));
  for (int i = 0; i < n; ++i) L[i][i] = Rat(1);
  for (int j = 0; j < n; ++j) {
    Rat dj = M[j][j];
    for (int k = 0; k < j; ++k) dj = dj - L[j][k] * L[j][k] * D[k];
    if (dj.num <= 0) throw std::runtime_error("not positive definite");
    D[j] = dj;
    for (int i = j + 1; i < n; ++i) {
      Rat x = M[i][j];
      for (int k = 0; k < j; ++k) x = x - L[i][k] * L[j][k] * D[k];
      L[i][j] = x / dj;
    }
  }
}

// Lyapunov certificate for x[k+1] = A x[k]: P solves A^T P A - P = -I,
// eps = 1/2, rho = 1 - 1/(2 trace P), exact LDL^T factorisations.
std::string lyapunovCertificate(const Mat& A) {
  const int n = (int)A.size(), N = n * n;
  Mat M(N, std::vector<Rat>(N));
  std::vector<Rat> rhs(N);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      const int row = i * n + j;
      for (int k = 0; k < n; ++k)
        for (int l = 0; l < n; ++l) M[row][k * n + l] = M[row][k * n + l] + A[k][i] * A[l][j];
      M[row][row] = M[row][row] - Rat(1);
      rhs[row] = Rat(i == j ? -1 : 0);
    }
  Mat Minv = inverse(M);
  Mat P(n, std::vector<Rat>(n));
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      for (int c = 0; c < N; ++c) P[i][j] = P[i][j] + Minv[i * n + j][c] * rhs[c];
  Rat tr(0);
  for (int i = 0; i < n; ++i) tr = tr + P[i][i];
  const Rat eps(1, 2), rho = Rat(1) - Rat(1) / (Rat(2) * tr);
  Mat AtPA = matmul(matmul(transpose(A), P), A), M1 = P, M2 = P;
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      M1[i][j] = P[i][j] - (i == j ? eps : Rat(0));
      M2[i][j] = rho * P[i][j] - AtPA[i][j];
    }
  Mat L1, L2;
  std::vector<Rat> D1, D2;
  ldl(M1, L1, D1);
  ldl(M2, L2, D2);
  return "{\"kind\":\"dlti-lyapunov\",\"A\":" + matrixJson(A) + ",\"P\":" + matrixJson(P) +
         ",\"epsilon\":" + eps.json() + ",\"rho\":" + rho.json() + ",\"L1\":" + matrixJson(L1) +
         ",\"D1\":" + vectorJson(D1) + ",\"L2\":" + matrixJson(L2) + ",\"D2\":" + vectorJson(D2) + "}";
}

// Continuous Lyapunov certificate: A^T P + P A = -I, eps = 1/(2 trace P^-1),
// alpha = 1/(4 trace P), exact LDL^T factorisations.
std::string ctLyapunovCertificate(const Mat& A) {
  const int n = (int)A.size(), N = n * n;
  Mat M(N, std::vector<Rat>(N));
  std::vector<Rat> rhs(N);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      const int row = i * n + j;
      for (int k = 0; k < n; ++k) {
        M[row][k * n + j] = M[row][k * n + j] + A[k][i];
        M[row][i * n + k] = M[row][i * n + k] + A[k][j];
      }
      rhs[row] = Rat(i == j ? -1 : 0);
    }
  Mat Minv = inverse(M);
  Mat P(n, std::vector<Rat>(n));
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      for (int c = 0; c < N; ++c) P[i][j] = P[i][j] + Minv[i * n + j][c] * rhs[c];
  Mat Pinv = inverse(P);
  Rat tr(0), trInv(0);
  for (int i = 0; i < n; ++i) { tr = tr + P[i][i]; trInv = trInv + Pinv[i][i]; }
  const Rat eps = Rat(1) / (Rat(2) * trInv), alpha = Rat(1) / (Rat(4) * tr);
  Mat AtP = matmul(transpose(A), P), PA = matmul(P, A), M1 = P, M2 = P;
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      M1[i][j] = P[i][j] - (i == j ? eps : Rat(0));
      M2[i][j] = -(AtP[i][j] + PA[i][j]) - Rat(2) * alpha * P[i][j];
    }
  Mat L1, L2;
  std::vector<Rat> D1, D2;
  ldl(M1, L1, D1);
  ldl(M2, L2, D2);
  return "{\"kind\":\"ctlti-lyapunov\",\"A\":" + matrixJson(A) + ",\"P\":" + matrixJson(P) +
         ",\"epsilon\":" + eps.json() + ",\"alpha\":" + alpha.json() + ",\"L1\":" + matrixJson(L1) +
         ",\"D1\":" + vectorJson(D1) + ",\"L2\":" + matrixJson(L2) + ",\"D2\":" + vectorJson(D2) + "}";
}

// ---- H-infinity (bounded-real) certificates: floating-point Riccati solve, exact check ----

// Doubling steps; bisection steps on gamma; relative margin on gamma^2; grids of gamma^2 and P.
constexpr int SDA_ITERATIONS = 100, BISECTION_STEPS = 30;
constexpr double GAMMA2_MARGIN = 0.01;
constexpr int64_t GAMMA2_GRID = 10000, P_GRID = 10000;
// Strict margins delta tried in the Riccati equation, and the one used to estimate gamma.
constexpr double DELTAS[] = {1e-3, 1e-2, 1e-4};
constexpr double ESTIMATE_DELTA = 1e-6;

using FMat = std::vector<std::vector<double>>;

FMat fmat(const Mat& X) {
  FMat Y(X.size(), std::vector<double>(X[0].size()));
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t j = 0; j < X[0].size(); ++j) Y[i][j] = (double)X[i][j].num / (double)X[i][j].den;
  return Y;
}
FMat fmm(const FMat& X, const FMat& Y) {
  FMat Z(X.size(), std::vector<double>(Y[0].size(), 0.0));
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t k = 0; k < Y.size(); ++k)
      for (size_t j = 0; j < Y[0].size(); ++j) Z[i][j] += X[i][k] * Y[k][j];
  return Z;
}
FMat ftr(const FMat& X) {
  FMat T(X[0].size(), std::vector<double>(X.size()));
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t j = 0; j < X[0].size(); ++j) T[j][i] = X[i][j];
  return T;
}
// X + s Y with s = +1 or -1.
FMat fcomb(const FMat& X, int s, const FMat& Y) {
  FMat Z = X;
  for (size_t i = 0; i < X.size(); ++i)
    for (size_t j = 0; j < X[0].size(); ++j) Z[i][j] = s > 0 ? X[i][j] + Y[i][j] : X[i][j] - Y[i][j];
  return Z;
}
FMat feye(size_t n) {
  FMat I(n, std::vector<double>(n, 0.0));
  for (size_t i = 0; i < n; ++i) I[i][i] = 1.0;
  return I;
}
double amax(const FMat& X) {
  double m = 0;
  for (const auto& r : X)
    for (double v : r) m = std::max(m, std::fabs(v));
  return m;
}

// Inverse by Gauss-Jordan elimination with partial pivoting; nullopt when singular.
std::optional<FMat> finv(const FMat& A) {
  const size_t n = A.size();
  FMat m = A;
  for (size_t i = 0; i < n; ++i) { m[i].resize(2 * n, 0.0); m[i][n + i] = 1.0; }
  for (size_t c = 0; c < n; ++c) {
    size_t piv = c;
    for (size_t r = c + 1; r < n; ++r)
      if (std::fabs(m[r][c]) > std::fabs(m[piv][c])) piv = r;
    if (m[piv][c] == 0.0) return std::nullopt;
    std::swap(m[c], m[piv]);
    const double p = m[c][c];
    for (size_t j = 0; j < 2 * n; ++j) m[c][j] = m[c][j] / p;
    for (size_t r = 0; r < n; ++r) {
      if (r == c) continue;
      const double f = m[r][c];
      for (size_t j = 0; j < 2 * n; ++j) m[r][j] = m[r][j] - f * m[c][j];
    }
  }
  FMat inv(n);
  for (size_t i = 0; i < n; ++i) inv[i].assign(m[i].begin() + n, m[i].end());
  return inv;
}

// Whether a symmetric float matrix is positive definite (Cholesky).
bool cholOk(const FMat& M) {
  const size_t n = M.size();
  FMat L(n, std::vector<double>(n, 0.0));
  for (size_t j = 0; j < n; ++j) {
    double d = M[j][j];
    for (size_t k = 0; k < j; ++k) d -= L[j][k] * L[j][k];
    if (!(d > 0)) return false;
    L[j][j] = std::sqrt(d);
    for (size_t i = j + 1; i < n; ++i) {
      double x = M[i][j];
      for (size_t k = 0; k < j; ++k) x -= L[i][k] * L[j][k];
      L[i][j] = x / L[j][j];
    }
  }
  return true;
}

struct FSys { FMat A, B, C, D; };

// The bounded-real storage P for gamma^2 = g2 (floats): the stabilising solution of
// P = A^T P A + Q + X R^-1 X^T, X = A^T P B + C^T D, R = g2 I - B^T P B - D^T D,
// Q = C^T C + delta I, by the structure-preserving doubling algorithm; nullopt when it fails.
std::optional<FMat> sda(const FSys& s, double g2, double delta) {
  const FMat &A = s.A, &B = s.B, &C = s.C, &D = s.D;
  const size_t n = A.size();
  const FMat I = feye(n), DtD = fmm(ftr(D), D);
  FMat Rb = DtD;
  for (size_t i = 0; i < Rb.size(); ++i)
    for (size_t j = 0; j < Rb.size(); ++j) Rb[i][j] = DtD[i][j] - (i == j ? g2 : 0.0);
  const auto Rbi = finv(Rb);
  if (!Rbi) return std::nullopt;
  const FMat S = fmm(ftr(C), D);
  FMat dI = I;
  for (auto& r : dI)
    for (double& v : r) v = delta * v;
  const FMat Q = fcomb(fmm(ftr(C), C), 1, dI);
  FMat Ak = fcomb(A, -1, fmm(fmm(B, *Rbi), ftr(S)));
  FMat Gk = fmm(fmm(B, *Rbi), ftr(B));
  FMat Hk = fcomb(Q, -1, fmm(fmm(S, *Rbi), ftr(S)));
  bool converged = false;
  for (int it = 0; it < SDA_ITERATIONS && !converged; ++it) {
    const auto W = finv(fcomb(I, 1, fmm(Gk, Hk)));
    if (!W) return std::nullopt;
    const FMat AW = fmm(Ak, *W), An = fmm(AW, Ak);
    const FMat Gn = fcomb(Gk, 1, fmm(fmm(AW, Gk), ftr(Ak)));
    const FMat Hn = fcomb(Hk, 1, fmm(fmm(ftr(Ak), Hk), fmm(*W, Ak)));
    const double size = amax(Hn);
    if (!std::isfinite(size) || size > 1e12) return std::nullopt;
    converged = amax(fcomb(Hn, -1, Hk)) <= 1e-13 * size;
    Ak = An; Gk = Gn; Hk = Hn;
  }
  if (!converged) return std::nullopt;
  FMat P(n, std::vector<double>(n));
  for (size_t i = 0; i < n; ++i)
    for (size_t j = 0; j < n; ++j) P[i][j] = (Hk[i][j] + Hk[j][i]) / 2;
  const FMat BtPB = fmm(fmm(ftr(B), P), B);
  FMat R = BtPB;
  for (size_t i = 0; i < R.size(); ++i)
    for (size_t j = 0; j < R.size(); ++j) R[i][j] = (i == j ? g2 : 0.0) - BtPB[i][j] - DtD[i][j];
  if (!cholOk(R) || !cholOk(P)) return std::nullopt;
  const auto Ri = finv(R);
  if (!Ri) return std::nullopt;
  const FMat X = fcomb(fmm(fmm(ftr(A), P), B), 1, S);
  const FMat res = fcomb(fcomb(fcomb(fmm(fmm(ftr(A), P), A), 1, Q), 1, fmm(fmm(X, *Ri), ftr(X))), -1, P);
  if (amax(res) > 1e-9 * amax(P)) return std::nullopt;
  return P;
}

// Floating-point estimate of the H-infinity norm: bisection on whether the Riccati solve settles.
double hinfEstimate(const FSys& s) {
  double lo = 0, hi = 1;
  while (!sda(s, hi * hi, ESTIMATE_DELTA)) {
    hi *= 2;
    if (hi > 1e9) throw std::runtime_error("no finite gain found (is A unstable?)");
  }
  for (int k = 0; k < BISECTION_STEPS; ++k) {
    const double mid = (lo + hi) / 2;
    if (sda(s, mid * mid, ESTIMATE_DELTA)) hi = mid; else lo = mid;
  }
  return hi;
}

// Cayley transform (alpha = 1): a discrete system with the same H-infinity norm and storage.
FSys cayley(const FSys& s) {
  const FMat I = feye(s.A.size());
  const auto Fm = finv(fcomb(I, -1, s.A));
  if (!Fm) throw std::runtime_error("I - A is singular");
  const double r = std::sqrt(2.0);
  FMat Bd = fmm(*Fm, s.B), CF = fmm(s.C, *Fm), Cd = CF;
  for (auto& row : Bd)
    for (double& v : row) v = r * v;
  for (auto& row : Cd)
    for (double& v : row) v = r * v;
  return {fmm(fcomb(I, 1, s.A), *Fm), Bd, Cd, fcomb(s.D, 1, fmm(CF, s.B))};
}

// The exact bounded-real matrix (discrete or continuous).
Mat brMatrix(const Mat& A, const Mat& B, const Mat& C, const Mat& D, const Mat& P, Rat g2, bool ct) {
  const size_t n = A.size(), m = B[0].size();
  const Mat CtC = matmul(transpose(C), C), CtD = matmul(transpose(C), D), DtD = matmul(transpose(D), D);
  const Mat AtP = matmul(transpose(A), P), AtPA = matmul(AtP, A), AtPB = matmul(AtP, B);
  const Mat PA = matmul(P, A), PB = matmul(P, B), BtPB = matmul(matmul(transpose(B), P), B);
  Mat M(n + m, std::vector<Rat>(n + m));
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j)
      M[i][j] = ct ? -(AtP[i][j] + PA[i][j]) - CtC[i][j] : P[i][j] - AtPA[i][j] - CtC[i][j];
    for (size_t j = 0; j < m; ++j) M[n + j][i] = M[i][n + j] = -((ct ? PB[i][j] : AtPB[i][j]) + CtD[i][j]);
  }
  for (size_t i = 0; i < m; ++i)
    for (size_t j = 0; j < m; ++j) {
      const Rat g = i == j ? g2 : Rat(0);
      M[n + i][n + j] = ct ? g - DtD[i][j] : g - (BtPB[i][j] + DtD[i][j]);
    }
  return M;
}

// Bounded-real certificate: the energy gain from w to z is at most gamma (gamma^2 rounded up on a grid).
std::string boundedRealCertificate(const Mat& A, const Mat& B, const Mat& C, const Mat& D, bool ct) {
  FSys f{fmat(A), fmat(B), fmat(C), fmat(D)};
  const FSys s = ct ? cayley(f) : f;
  const double est = hinfEstimate(s);
  const Rat g2((int64_t)std::ceil(est * est * (1 + GAMMA2_MARGIN) * GAMMA2_GRID), GAMMA2_GRID);
  const size_t n = A.size();
  for (double delta : DELTAS) {
    const auto Pf = sda(s, (double)g2.num / (double)g2.den, delta);
    if (!Pf) continue;
    auto round = [](double v) { return Rat((int64_t)std::floor(v * P_GRID + 0.5), P_GRID); };
    Mat P(n, std::vector<Rat>(n));
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j) P[i][j] = (round((*Pf)[i][j]) + round((*Pf)[j][i])) / Rat(2);
    Mat L0, LM;
    std::vector<Rat> D0, DM;
    try {
      ldl(P, L0, D0);
      ldl(brMatrix(A, B, C, D, P, g2, ct), LM, DM);
    } catch (const std::runtime_error&) {
      continue;
    }
    return std::string("{\"kind\":\"") + (ct ? "ctlti" : "dlti") + "-bounded-real\",\"A\":" +
           matrixJson(A) + ",\"B\":" + matrixJson(B) + ",\"C\":" + matrixJson(C) + ",\"D\":" +
           matrixJson(D) + ",\"P\":" + matrixJson(P) + ",\"gamma2\":" + g2.json() + ",\"L0\":" +
           matrixJson(L0) + ",\"D0\":" + vectorJson(D0) + ",\"LM\":" + matrixJson(LM) + ",\"DM\":" +
           vectorJson(DM) + "}";
  }
  throw std::runtime_error("no bounded-real certificate found");
}

// A damped oscillator (omega0^2 = 4, 2 zeta omega0 = 2, zeta = 1/2) pushed by w, position out:
// continuous (x' = v, v' = -4x - 2v + w) or sampled (h = 1/10, semi-implicit Euler).
std::vector<Mat> oscillator(bool sampled) {
  const Mat C = {{Rat(1), Rat(0)}}, D = {{Rat(0)}};
  if (!sampled) return {{{Rat(0), Rat(1)}, {Rat(-4), Rat(-2)}}, {{Rat(0)}, {Rat(1)}}, C, D};
  return {{{Rat(24, 25), Rat(2, 25)}, {Rat(-2, 5), Rat(4, 5)}}, {{Rat(1, 100)}, {Rat(1, 10)}}, C, D};
}

// Closed loop A - B K of the sampled double integrator (h = 1, K = (1/4, 7/8)).
Mat doubleIntegratorClosedLoop() {
  const Rat h(1), k1(1, 4), k2(7, 8);
  const Rat b0 = h * h / Rat(2), b1 = h;
  return {{Rat(1) - b0 * k1, h - b0 * k2}, {Rat(0) - b1 * k1, Rat(1) - b1 * k2}};
}

int main(int argc, char** argv) {
  const int panels = argc > 1 ? std::atoi(argv[1]) : 4;
  const char* home = std::getenv("ENGLIB_HOME");
  const std::string root = home ? home : "../..";
  try {
    Truss t = warren(panels);
    auto [q, r] = solve(t);
    std::ofstream("warren_cpp.json") << certificate(t, q, r);
    q[0] = q[0] + Rat(1);  // tamper with one force density
    std::ofstream("warren_cpp_tampered.json") << certificate(t, q, r);
    std::ofstream("warren_cpp_stability.json") << stabilityCertificate(t);
    std::ofstream("warren_cpp_assembly.json") << assemblyCertificate(t);
    std::ofstream("lyapunov_cpp.json") << lyapunovCertificate(doubleIntegratorClosedLoop());
    const auto osc = oscillator(false), sampled = oscillator(true);
    std::ofstream("ctlyapunov_cpp.json") << ctLyapunovCertificate(osc[0]);
    const std::string br = boundedRealCertificate(sampled[0], sampled[1], sampled[2], sampled[3], false);
    std::ofstream("bounded_real_cpp.json") << br;
    std::ofstream("bounded_real_ct_cpp.json") << boundedRealCertificate(osc[0], osc[1], osc[2], osc[3], true);
    // tamper: claim a 10 % smaller gamma^2 with the same storage matrix
    const size_t at = br.find("\"gamma2\":") + 9;
    const bool quoted = br[at] == '"';  // "n/d", or an integer
    const size_t end = quoted ? br.find('"', at + 1) + 1 : br.find_first_of(",}", at);
    int64_t gn = 0, gd = 1;
    if (quoted) std::sscanf(br.c_str() + at, "\"%" SCNd64 "/%" SCNd64, &gn, &gd);
    else std::sscanf(br.c_str() + at, "%" SCNd64, &gn);
    std::ofstream("bounded_real_cpp_tampered.json") << br.substr(0, at) + Rat(gn * 9, gd * 10).json() + br.substr(end);
  } catch (const std::exception& e) {
    std::cerr << "solver error: " << e.what() << "\n";
    return 2;
  }
  const std::string checker = root + "/scripts/englib-check";
  int good = std::system((checker + " warren_cpp.json warren_cpp_stability.json warren_cpp_assembly.json lyapunov_cpp.json"
                                    " ctlyapunov_cpp.json bounded_real_cpp.json bounded_real_ct_cpp.json").c_str());
  int bad = std::system((checker + " warren_cpp_tampered.json").c_str());
  int badGain = std::system((checker + " bounded_real_cpp_tampered.json").c_str());
  bool ok = WIFEXITED(good) && WEXITSTATUS(good) == 0 && WIFEXITED(bad) && WEXITSTATUS(bad) == 1 &&
            WIFEXITED(badGain) && WEXITSTATUS(badGain) == 1;
  std::cout << (ok ? "as expected: equilibrium, stability (inverse and assembly), Lyapunov (discrete and continuous) and"
                     " H-infinity (discrete and continuous) certificates verified, tampered rejected\n"
                   : "UNEXPECTED checker result\n");
  return ok ? 0 : 1;
}
