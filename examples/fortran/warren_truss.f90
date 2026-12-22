! Englib certificates from modern Fortran (2018): exact rationals, Lean check.
!
!   make && ./warren_truss [PANELS]
!
! The certificates of the C++, Java, Rust and TypeScript examples (except the
! assembly sequence):
!   * truss-equilibrium: exact solution of the nodal equilibrium equations;
!   * truss-stability:   exact inverse of the statics matrix [A | E];
!   * dlti-lyapunov:     stability of a sampled double integrator with feedback;
!   * ctlti-lyapunov:    stability of a damped oscillator;
!   * dlti-bounded-real, ctlti-bounded-real: the H-infinity energy gain of the
!     oscillator (sampled and continuous): a floating-point Riccati solve, the
!     storage matrix rounded to fractions and factorised exactly.
! This program is untrusted: the Lean checker decides. A tampered certificate
! must be rejected. A verified certificate concerns the stated model, not the
! safety of a real structure (DISCLAIMER.md).

module rationals
  use, intrinsic :: iso_fortran_env, only: int64
  implicit none
  integer, parameter :: i16 = selected_int_kind(38)  ! 128-bit intermediates
  type :: rat                                        ! den > 0, lowest terms
    integer(int64) :: num = 0, den = 1
  end type
  interface operator(+)
    module procedure add
  end interface
  interface operator(-)
    module procedure subtract, negate
  end interface
  interface operator(*)
    module procedure multiply
  end interface
  interface operator(/)
    module procedure divide
  end interface
  private :: add, subtract, negate, multiply, divide, wide
contains
  function make(n0, d0) result(r)
    integer(i16), intent(in) :: n0, d0
    type(rat) :: r
    integer(i16) :: n, d, a, b, t, big
    n = n0; d = d0
    if (d == 0) error stop 'zero denominator'
    if (d < 0) then
      n = -n; d = -d
    end if
    a = abs(n); b = d
    do while (b /= 0)
      t = mod(a, b); a = b; b = t
    end do
    n = n / a; d = d / a
    big = huge(0_int64)
    if (abs(n) > big .or. d > big) error stop 'rational overflow: use big integers'
    r%num = int(n, int64); r%den = int(d, int64)
  end function
  ! Build a rational from default integers.
  function q_(n, d) result(r)
    integer, intent(in) :: n
    integer, intent(in), optional :: d
    type(rat) :: r
    if (present(d)) then
      r = make(int(n, i16), int(d, i16))
    else
      r = make(int(n, i16), 1_i16)
    end if
  end function
  elemental function wide(k) result(w)
    integer(int64), intent(in) :: k
    integer(i16) :: w
    w = int(k, i16)
  end function
  function add(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    integer(i16) :: x, y
    x = wide(a%num) * wide(b%den); y = wide(b%num) * wide(a%den)
    r = make(x + y, wide(a%den) * wide(b%den))
  end function
  function negate(a) result(r)
    type(rat), intent(in) :: a
    type(rat) :: r
    r%num = -a%num; r%den = a%den
  end function
  function subtract(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    r = a + negate(b)
  end function
  function multiply(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    r = make(wide(a%num) * wide(b%num), wide(a%den) * wide(b%den))
  end function
  function divide(a, b) result(r)
    type(rat), intent(in) :: a, b
    type(rat) :: r
    if (b%num == 0) error stop 'division by zero'
    r = make(wide(a%num) * wide(b%den), wide(a%den) * wide(b%num))
  end function

  ! Solve M X = R exactly (Gauss-Jordan); stops if M is singular.
  function solve(M, R) result(X)
    type(rat), intent(in) :: M(:, :), R(:, :)
    type(rat), allocatable :: X(:, :), W(:, :), row(:)
    type(rat) :: f
    integer :: n, c, p, i, j, cols
    n = size(M, 1); cols = n + size(R, 2)
    allocate (W(n, cols), row(cols), X(n, size(R, 2)))
    W(:, :n) = M; W(:, n+1:) = R
    do c = 1, n
      p = c
      do while (W(p, c)%num == 0)
        p = p + 1
        if (p > n) error stop 'singular matrix'
      end do
      row = W(p, :); W(p, :) = W(c, :); W(c, :) = row
      f = W(c, c)
      do j = 1, cols
        W(c, j) = W(c, j) / f
      end do
      do i = 1, n
        if (i == c .or. W(i, c)%num == 0) cycle
        f = W(i, c)
        do j = c, cols
          W(i, j) = W(i, j) - f * W(c, j)
        end do
      end do
    end do
    X = W(:, n+1:)
  end function

  function identity(n) result(E)
    integer, intent(in) :: n
    type(rat) :: E(n, n)
    integer :: i
    do i = 1, n
      E(i, i) = q_(1)
    end do
  end function

  function matmul_rat(X, Y) result(Z)
    type(rat), intent(in) :: X(:, :), Y(:, :)
    type(rat) :: Z(size(X, 1), size(Y, 2))
    integer :: i, j, k
    do i = 1, size(X, 1)
      do j = 1, size(Y, 2)
        do k = 1, size(Y, 1)
          Z(i, j) = Z(i, j) + X(i, k) * Y(k, j)
        end do
      end do
    end do
  end function

  function transposed(X) result(T)
    type(rat), intent(in) :: X(:, :)
    type(rat) :: T(size(X, 2), size(X, 1))
    integer :: i, j
    do i = 1, size(X, 1)
      do j = 1, size(X, 2)
        T(j, i) = X(i, j)
      end do
    end do
  end function

  ! Exact M = L diag(D) L^T; unless M is positive definite, stops, or sets ok = .false.
  ! when ok is present.
  subroutine ldl(M, L, D, ok)
    type(rat), intent(in) :: M(:, :)
    type(rat), intent(out) :: L(:, :), D(:)
    logical, intent(out), optional :: ok
    type(rat) :: x
    integer :: i, j, k
    if (present(ok)) ok = .true.
    L = identity(size(M, 1))
    do j = 1, size(M, 1)
      x = M(j, j)
      do k = 1, j - 1
        x = x - L(j, k) * L(j, k) * D(k)
      end do
      if (x%num <= 0) then
        if (.not. present(ok)) error stop 'matrix is not positive definite'
        ok = .false.
        return
      end if
      D(j) = x
      do i = j + 1, size(M, 1)
        x = M(i, j)
        do k = 1, j - 1
          x = x - L(i, k) * L(j, k) * D(k)
        end do
        L(i, j) = x / D(j)
      end do
    end do
  end subroutine
end module

module certificates
  use rationals
  use, intrinsic :: iso_fortran_env, only: real64
  use, intrinsic :: ieee_arithmetic, only: ieee_is_finite
  implicit none
  ! H-infinity producer: doubling steps, bisection steps on gamma, relative margin on
  ! gamma^2, grids of gamma^2 and of P, the strict margins delta tried in the Riccati
  ! equation and the one used to estimate gamma.
  integer, parameter :: sda_iterations = 100, bisection_steps = 30
  real(real64), parameter :: gamma2_margin = 0.01_real64
  integer(int64), parameter :: gamma2_grid = 10000, p_grid = 10000
  real(real64), parameter :: deltas(3) = [1e-3_real64, 1e-2_real64, 1e-4_real64]
  real(real64), parameter :: estimate_delta = 1e-6_real64
  type :: truss
    integer :: dim = 2
    type(rat), allocatable :: coords(:, :), loads(:, :)  ! node, direction
    integer, allocatable :: elements(:, :)               ! (2, m), nodes from 1
    integer, allocatable :: support_node(:)              ! nodes from 1
    logical, allocatable :: restrained(:, :)             ! (dim, support)
  end type
contains
  function int_json(k) result(s)
    integer(int64), intent(in) :: k
    character(:), allocatable :: s
    character(32) :: buf
    write (buf, '(i0)') k
    s = trim(buf)
  end function
  function rat_json(r) result(s)
    type(rat), intent(in) :: r
    character(:), allocatable :: s
    if (r%den == 1) then          ! an integer as itself, n/d as "n/d"
      s = int_json(r%num)
    else
      s = '"' // int_json(r%num) // '/' // int_json(r%den) // '"'
    end if
  end function
  function vector_json(v) result(s)
    type(rat), intent(in) :: v(:)
    character(:), allocatable :: s
    integer :: i
    s = '['
    do i = 1, size(v)
      if (i > 1) s = s // ','
      s = s // rat_json(v(i))
    end do
    s = s // ']'
  end function
  function matrix_json(M) result(s)
    type(rat), intent(in) :: M(:, :)
    character(:), allocatable :: s
    integer :: i
    s = '['
    do i = 1, size(M, 1)
      if (i > 1) s = s // ','
      s = s // vector_json(M(i, :))
    end do
    s = s // ']'
  end function

  function warren(panels, load) result(t)
    integer, intent(in) :: panels, load
    type(truss) :: t
    integer :: i, n, e
    n = 2 * panels + 1
    allocate (t%coords(n, 2), t%loads(n, 2), t%elements(2, 4 * panels - 1))
    do i = 0, panels
      t%coords(i + 1, 1) = q_(2 * i)
    end do
    e = 0
    do i = 1, panels
      t%coords(panels + 1 + i, 1) = q_(2 * i - 1)
      t%coords(panels + 1 + i, 2) = q_(1)
      t%loads(panels + 1 + i, 2) = q_(load)
      call member(i, i + 1)
    end do
    do i = 1, panels - 1
      call member(panels + 1 + i, panels + 2 + i)
    end do
    do i = 1, panels
      call member(i, panels + 1 + i)
      call member(panels + 1 + i, i + 1)
    end do
    t%support_node = [1, panels + 1]
    t%restrained = reshape([.true., .true., .false., .true.], [2, 2])
  contains
    subroutine member(u, v)
      integer, intent(in) :: u, v
      e = e + 1
      t%elements(:, e) = [u, v]
    end subroutine
  end function

  ! Square statics matrix [A | E]; rows (node, direction), columns elements
  ! then restrained directions (supports are listed by increasing node).
  function statics(t) result(S)
    type(truss), intent(in) :: t
    type(rat), allocatable :: S(:, :)
    type(rat) :: delta
    integer :: d, m, e, k, j, col, u, v
    d = t%dim; m = size(t%elements, 2)
    if (m + count(t%restrained) /= d * size(t%coords, 1)) &
      error stop 'this producer handles determinate trusses (m + r = d n)'
    allocate (S(d * size(t%coords, 1), m + count(t%restrained)))
    do e = 1, m
      u = t%elements(1, e); v = t%elements(2, e)
      do k = 1, d
        delta = t%coords(v, k) - t%coords(u, k)
        S((u - 1) * d + k, e) = delta
        S((v - 1) * d + k, e) = -delta
      end do
    end do
    col = m
    do j = 1, size(t%support_node)
      do k = 1, d
        if (.not. t%restrained(k, j)) cycle
        col = col + 1
        S((t%support_node(j) - 1) * d + k, col) = q_(1)
      end do
    end do
  end function

  ! Force densities q and reactions r for the loads of t.
  subroutine equilibrium(t, q, r)
    type(truss), intent(in) :: t
    type(rat), allocatable, intent(out) :: q(:), r(:, :)
    type(rat), allocatable :: rhs(:, :), x(:, :)
    integer :: i, k, j, d, m, col
    d = t%dim; m = size(t%elements, 2)
    allocate (rhs(d * size(t%coords, 1), 1), r(size(t%coords, 1), d))
    do i = 1, size(t%coords, 1)
      do k = 1, d
        rhs((i - 1) * d + k, 1) = -t%loads(i, k)
      end do
    end do
    x = solve(statics(t), rhs)
    q = x(:m, 1)
    col = m
    do j = 1, size(t%support_node)
      do k = 1, d
        if (.not. t%restrained(k, j)) cycle
        col = col + 1
        r(t%support_node(j), k) = x(col, 1)
      end do
    end do
  end subroutine

  ! Fields shared by the truss certificates; q is added when present.
  function geometry_json(t, q) result(s)
    type(truss), intent(in) :: t
    type(rat), intent(in), optional :: q(:)
    character(:), allocatable :: s
    integer :: e, j, k
    s = '"dim":' // int_json(int(t%dim, int64)) // ',"coords":' // matrix_json(t%coords) // &
        ',"elements":['
    do e = 1, size(t%elements, 2)          ! JSON indices start at 0
      if (e > 1) s = s // ','
      s = s // '{"u":' // int_json(int(t%elements(1, e) - 1, int64)) // &
          ',"v":' // int_json(int(t%elements(2, e) - 1, int64))
      if (present(q)) s = s // ',"q":' // rat_json(q(e))
      s = s // '}'
    end do
    s = s // '],"supports":['
    do j = 1, size(t%support_node)
      if (j > 1) s = s // ','
      s = s // '{"node":' // int_json(int(t%support_node(j) - 1, int64)) // ',"restrained":['
      do k = 1, t%dim
        if (k > 1) s = s // ','
        if (t%restrained(k, j)) then
          s = s // 'true'
        else
          s = s // 'false'
        end if
      end do
      s = s // ']}'
    end do
    s = s // ']'
  end function

  function equilibrium_json(t, q, r) result(s)
    type(truss), intent(in) :: t
    type(rat), intent(in) :: q(:), r(:, :)
    character(:), allocatable :: s
    s = '{"kind":"truss-equilibrium",' // geometry_json(t, q) // ',"loads":' // &
        matrix_json(t%loads) // ',"reactions":' // matrix_json(r) // '}'
  end function

  function stability_json(t) result(s)
    type(truss), intent(in) :: t
    character(:), allocatable :: s
    type(rat), allocatable :: M(:, :)
    M = statics(t)
    s = '{"kind":"truss-stability",' // geometry_json(t) // ',"rightInverse":' // &
        matrix_json(solve(M, identity(size(M, 1)))) // '}'
  end function

  ! x[k+1] = A x[k]: P solves A^T P A - P = -I. The choices eps = 1/2 and
  ! rho = 1 - 1/(2 trace P) always work for a stable A; the checker proves it.
  function lyapunov_json(A) result(s)
    type(rat), intent(in) :: A(:, :)
    character(:), allocatable :: s
    type(rat), allocatable :: K(:, :), rhs(:, :), x(:, :)
    type(rat), dimension(size(A, 1), size(A, 1)) :: P, M1, M2, L1, L2
    type(rat) :: D1(size(A, 1)), D2(size(A, 1)), eps, rho, tr
    integer :: n, i, j, u, v, row
    n = size(A, 1)
    allocate (K(n * n, n * n), rhs(n * n, 1))
    do i = 1, n
      do j = 1, n
        row = (i - 1) * n + j
        do u = 1, n
          do v = 1, n
            K(row, (u - 1) * n + v) = A(u, i) * A(v, j)
          end do
        end do
        K(row, row) = K(row, row) - q_(1)
        if (i == j) rhs(row, 1) = q_(-1)
      end do
    end do
    x = solve(K, rhs)
    do i = 1, n
      do j = 1, n
        P(i, j) = x((i - 1) * n + j, 1)
      end do
      tr = tr + P(i, i)
    end do
    eps = q_(1, 2)
    rho = q_(1) - q_(1) / (q_(2) * tr)
    M1 = P
    M2 = matmul_rat(matmul_rat(transposed(A), P), A)
    do i = 1, n
      do j = 1, n
        M2(i, j) = rho * P(i, j) - M2(i, j)
      end do
      M1(i, i) = P(i, i) - eps
    end do
    call ldl(M1, L1, D1)
    call ldl(M2, L2, D2)
    s = '{"kind":"dlti-lyapunov","A":' // matrix_json(A) // ',"P":' // matrix_json(P) // &
        ',"epsilon":' // rat_json(eps) // ',"rho":' // rat_json(rho) // &
        ',"L1":' // matrix_json(L1) // ',"D1":' // vector_json(D1) // &
        ',"L2":' // matrix_json(L2) // ',"D2":' // vector_json(D2) // '}'
  end function

  ! dx/dt = A x: P solves A^T P + P A = -I; eps = 1/(2 trace P^-1) and
  ! alpha = 1/(4 trace P) always work for a stable A; the checker proves it.
  function ct_lyapunov_json(A) result(s)
    type(rat), intent(in) :: A(:, :)
    character(:), allocatable :: s
    type(rat), allocatable :: K(:, :), rhs(:, :), x(:, :), Pinv(:, :)
    type(rat), dimension(size(A, 1), size(A, 1)) :: P, M1, M2, L1, L2, AtP, PA
    type(rat) :: D1(size(A, 1)), D2(size(A, 1)), eps, alpha, tr, tr_inv
    integer :: n, i, j, u, row
    n = size(A, 1)
    allocate (K(n * n, n * n), rhs(n * n, 1))
    do i = 1, n
      do j = 1, n
        row = (i - 1) * n + j
        do u = 1, n
          K(row, (u - 1) * n + j) = K(row, (u - 1) * n + j) + A(u, i)
          K(row, (i - 1) * n + u) = K(row, (i - 1) * n + u) + A(u, j)
        end do
        if (i == j) rhs(row, 1) = q_(-1)
      end do
    end do
    x = solve(K, rhs)
    do i = 1, n
      do j = 1, n
        P(i, j) = x((i - 1) * n + j, 1)
      end do
    end do
    Pinv = solve(P, identity(n))
    do i = 1, n
      tr = tr + P(i, i)
      tr_inv = tr_inv + Pinv(i, i)
    end do
    eps = q_(1) / (q_(2) * tr_inv)
    alpha = q_(1) / (q_(4) * tr)
    AtP = matmul_rat(transposed(A), P)
    PA = matmul_rat(P, A)
    M1 = P
    do i = 1, n
      do j = 1, n
        M2(i, j) = -(AtP(i, j) + PA(i, j)) - q_(2) * alpha * P(i, j)
      end do
      M1(i, i) = P(i, i) - eps
    end do
    call ldl(M1, L1, D1)
    call ldl(M2, L2, D2)
    s = '{"kind":"ctlti-lyapunov","A":' // matrix_json(A) // ',"P":' // matrix_json(P) // &
        ',"epsilon":' // rat_json(eps) // ',"alpha":' // rat_json(alpha) // &
        ',"L1":' // matrix_json(L1) // ',"D1":' // vector_json(D1) // &
        ',"L2":' // matrix_json(L2) // ',"D2":' // vector_json(D2) // '}'
  end function

  ! ---- H-infinity (bounded-real) certificates: floating-point Riccati solve, exact check ----

  function fmat(X) result(Y)
    type(rat), intent(in) :: X(:, :)
    real(real64) :: Y(size(X, 1), size(X, 2))
    integer :: i, j
    do i = 1, size(X, 1)
      do j = 1, size(X, 2)
        Y(i, j) = real(X(i, j)%num, real64) / real(X(i, j)%den, real64)
      end do
    end do
  end function

  ! Product with the same summation order in every language (k ascending).
  function fmm(X, Y) result(Z)
    real(real64), intent(in) :: X(:, :), Y(:, :)
    real(real64) :: Z(size(X, 1), size(Y, 2))
    integer :: i, j, k
    Z = 0
    do i = 1, size(X, 1)
      do k = 1, size(Y, 1)
        do j = 1, size(Y, 2)
          Z(i, j) = Z(i, j) + X(i, k) * Y(k, j)
        end do
      end do
    end do
  end function

  function feye(n) result(E)
    integer, intent(in) :: n
    real(real64) :: E(n, n)
    integer :: i
    E = 0
    do i = 1, n
      E(i, i) = 1
    end do
  end function

  ! Inverse by Gauss-Jordan elimination with partial pivoting; ok = .false. when singular.
  function finv(A, ok) result(X)
    real(real64), intent(in) :: A(:, :)
    logical, intent(out) :: ok
    real(real64) :: X(size(A, 1), size(A, 1))
    real(real64) :: m(size(A, 1), 2 * size(A, 1)), tmp(2 * size(A, 1)), p, f
    integer :: n, c, r, piv
    n = size(A, 1)
    m(:, :n) = A
    m(:, n+1:) = feye(n)
    ok = .false.
    X = 0
    do c = 1, n
      piv = c
      do r = c + 1, n
        if (abs(m(r, c)) > abs(m(piv, c))) piv = r
      end do
      if (.not. abs(m(piv, c)) > 0) return  ! singular
      tmp = m(c, :); m(c, :) = m(piv, :); m(piv, :) = tmp
      p = m(c, c)
      m(c, :) = m(c, :) / p
      do r = 1, n
        if (r == c) cycle
        f = m(r, c)
        m(r, :) = m(r, :) - f * m(c, :)
      end do
    end do
    X = m(:, n+1:)
    ok = .true.
  end function

  ! Whether a symmetric float matrix is positive definite (Cholesky).
  logical function chol_ok(M)
    real(real64), intent(in) :: M(:, :)
    real(real64) :: L(size(M, 1), size(M, 1)), d, x
    integer :: i, j, k
    L = 0
    chol_ok = .false.
    do j = 1, size(M, 1)
      d = M(j, j)
      do k = 1, j - 1
        d = d - L(j, k) * L(j, k)
      end do
      if (.not. d > 0) return
      L(j, j) = sqrt(d)
      do i = j + 1, size(M, 1)
        x = M(i, j)
        do k = 1, j - 1
          x = x - L(i, k) * L(j, k)
        end do
        L(i, j) = x / L(j, j)
      end do
    end do
    chol_ok = .true.
  end function

  ! The bounded-real storage P for gamma^2 = g2 (floats): the stabilising solution of
  ! P = A^T P A + Q + X R^-1 X^T, X = A^T P B + C^T D, R = g2 I - B^T P B - D^T D,
  ! Q = C^T C + delta I, by the structure-preserving doubling algorithm. Returns .false.
  ! when it fails (then gamma is too small).
  logical function sda(A, B, C, D, g2, delta, P)
    real(real64), intent(in) :: A(:, :), B(:, :), C(:, :), D(:, :), g2, delta
    real(real64), intent(out) :: P(size(A, 1), size(A, 1))
    real(real64), allocatable :: DtD(:, :), Rb(:, :), Rbi(:, :), S(:, :), Q(:, :), Ak(:, :), &
        Gk(:, :), Hk(:, :), W(:, :), AW(:, :), An(:, :), Gn(:, :), Hn(:, :), R(:, :), Ri(:, :), &
        X(:, :), res(:, :)
    real(real64) :: I(size(A, 1), size(A, 1)), size_h
    logical :: ok, converged
    integer :: n, m, it, u
    n = size(A, 1); m = size(B, 2)
    sda = .false.
    P = 0
    I = feye(n)
    DtD = fmm(transpose(D), D)
    Rb = DtD
    do u = 1, m
      Rb(u, u) = DtD(u, u) - g2
    end do
    Rbi = finv(Rb, ok)
    if (.not. ok) return
    S = fmm(transpose(C), D)
    Q = fmm(transpose(C), C) + delta * I
    Ak = A - fmm(fmm(B, Rbi), transpose(S))
    Gk = fmm(fmm(B, Rbi), transpose(B))
    Hk = Q - fmm(fmm(S, Rbi), transpose(S))
    converged = .false.
    do it = 1, sda_iterations
      W = finv(I + fmm(Gk, Hk), ok)
      if (.not. ok) return
      AW = fmm(Ak, W)
      An = fmm(AW, Ak)
      Gn = Gk + fmm(fmm(AW, Gk), transpose(Ak))
      Hn = Hk + fmm(fmm(transpose(Ak), Hk), fmm(W, Ak))
      size_h = maxval(abs(Hn))
      if (.not. ieee_is_finite(size_h) .or. size_h > 1e12_real64) return
      converged = maxval(abs(Hn - Hk)) <= 1e-13_real64 * size_h
      Ak = An; Gk = Gn; Hk = Hn
      if (converged) exit
    end do
    if (.not. converged) return
    P = (Hk + transpose(Hk)) / 2
    R = -fmm(fmm(transpose(B), P), B)
    do u = 1, m
      R(u, u) = g2 + R(u, u)
    end do
    R = R - DtD
    if (.not. chol_ok(R) .or. .not. chol_ok(P)) return
    Ri = finv(R, ok)
    if (.not. ok) return
    X = fmm(fmm(transpose(A), P), B) + S
    res = fmm(fmm(transpose(A), P), A) + Q + fmm(fmm(X, Ri), transpose(X)) - P
    sda = maxval(abs(res)) <= 1e-9_real64 * maxval(abs(P))
  end function

  ! Floating-point estimate of the H-infinity norm: bisection on whether the Riccati solve
  ! settles.
  real(real64) function hinf_estimate(A, B, C, D)
    real(real64), intent(in) :: A(:, :), B(:, :), C(:, :), D(:, :)
    real(real64) :: lo, hi, mid, P(size(A, 1), size(A, 1))
    integer :: k
    lo = 0; hi = 1
    do while (.not. sda(A, B, C, D, hi * hi, estimate_delta, P))
      hi = hi * 2
      if (hi > 1e9_real64) error stop 'no finite gain found (is A unstable?)'
    end do
    do k = 1, bisection_steps
      mid = (lo + hi) / 2
      if (sda(A, B, C, D, mid * mid, estimate_delta, P)) then
        hi = mid
      else
        lo = mid
      end if
    end do
    hinf_estimate = hi
  end function

  ! The exact bounded-real matrix (discrete or continuous).
  function br_matrix(A, B, C, D, P, g2, ct) result(M)
    type(rat), intent(in) :: A(:, :), B(:, :), C(:, :), D(:, :), P(:, :), g2
    logical, intent(in) :: ct
    type(rat) :: M(size(A, 1) + size(B, 2), size(A, 1) + size(B, 2))
    type(rat), allocatable :: CtC(:, :), CtD(:, :), DtD(:, :), AtP(:, :), X(:, :), Y(:, :)
    integer :: n, nw, i, j
    n = size(A, 1); nw = size(B, 2)
    CtC = matmul_rat(transposed(C), C)
    CtD = matmul_rat(transposed(C), D)
    DtD = matmul_rat(transposed(D), D)
    AtP = matmul_rat(transposed(A), P)
    if (ct) then
      X = matmul_rat(P, B)                           ! P B
      Y = DtD
    else
      X = matmul_rat(AtP, B)                         ! A^T P B
      Y = matmul_rat(matmul_rat(transposed(B), P), B)
    end if
    do i = 1, n
      do j = 1, n
        if (ct) then
          M(i, j) = -(AtP(i, j) + matmul_dot(P, A, i, j)) - CtC(i, j)
        else
          M(i, j) = P(i, j) - matmul_dot(AtP, A, i, j) - CtC(i, j)
        end if
      end do
      do j = 1, nw
        M(i, n + j) = -(X(i, j) + CtD(i, j))
        M(n + j, i) = M(i, n + j)
      end do
    end do
    do i = 1, nw
      do j = 1, nw
        if (ct) then
          M(n + i, n + j) = -DtD(i, j)
        else
          M(n + i, n + j) = -(Y(i, j) + DtD(i, j))
        end if
      end do
      M(n + i, n + i) = g2 + M(n + i, n + i)
    end do
  end function

  ! Entry (i, j) of the exact product X Y.
  function matmul_dot(X, Y, i, j) result(z)
    type(rat), intent(in) :: X(:, :), Y(:, :)
    integer, intent(in) :: i, j
    type(rat) :: z
    integer :: k
    do k = 1, size(Y, 1)
      z = z + X(i, k) * Y(k, j)
    end do
  end function

  ! Bounded-real certificate: the energy gain from w to z is at most gamma (gamma^2 rounded up
  ! on a grid with a relative margin). For ct, through the Cayley transform (alpha = 1).
  function bounded_real_json(A, B, C, D, ct) result(s)
    type(rat), intent(in) :: A(:, :), B(:, :), C(:, :), D(:, :)
    logical, intent(in) :: ct
    character(:), allocatable :: s
    real(real64), allocatable :: Af(:, :), Bf(:, :), Cf(:, :), Df(:, :), Fm(:, :), Id(:, :)
    real(real64) :: est, Pf(size(A, 1), size(A, 1))
    type(rat) :: g2, P(size(A, 1), size(A, 1)), L0(size(A, 1), size(A, 1)), D0(size(A, 1))
    type(rat), allocatable :: M(:, :), LM(:, :), DM(:)
    logical :: ok, ok0, okm
    integer :: n, i, j, t
    n = size(A, 1)
    Af = fmat(A); Bf = fmat(B); Cf = fmat(C); Df = fmat(D)
    if (ct) then
      Id = feye(n)
      Fm = finv(Id - Af, ok)
      if (.not. ok) error stop 'I - A is singular'
      Df = Df + fmm(fmm(Cf, Fm), Bf)
      Cf = sqrt(2.0_real64) * fmm(Cf, Fm)
      Bf = sqrt(2.0_real64) * fmm(Fm, Bf)
      Af = fmm(Id + Af, Fm)
    end if
    est = hinf_estimate(Af, Bf, Cf, Df)
    g2 = make(int(ceiling(est * est * (1 + gamma2_margin) * gamma2_grid, int64), i16), &
              int(gamma2_grid, i16))
    do t = 1, size(deltas)
      if (.not. sda(Af, Bf, Cf, Df, real(g2%num, real64) / real(g2%den, real64), deltas(t), &
                    Pf)) cycle
      do i = 1, n
        do j = 1, n
          P(i, j) = (grid(Pf(i, j)) + grid(Pf(j, i))) / q_(2)
        end do
      end do
      M = br_matrix(A, B, C, D, P, g2, ct)
      allocate (LM(size(M, 1), size(M, 1)), DM(size(M, 1)))
      call ldl(P, L0, D0, ok0)
      call ldl(M, LM, DM, okm)
      if (ok0 .and. okm) then
        s = '{"kind":"' // merge('ctlti', 'dlti ', ct)
        s = trim(s) // '-bounded-real","A":' // matrix_json(A) // ',"B":' // matrix_json(B) // &
            ',"C":' // matrix_json(C) // ',"D":' // matrix_json(D) // ',"P":' // &
            matrix_json(P) // ',"gamma2":' // rat_json(g2) // ',"L0":' // matrix_json(L0) // &
            ',"D0":' // vector_json(D0) // ',"LM":' // matrix_json(LM) // ',"DM":' // &
            vector_json(DM) // '}'
        return
      end if
      deallocate (LM, DM)
    end do
    error stop 'no bounded-real certificate found'
  contains
    function grid(v) result(r)
      real(real64), intent(in) :: v
      type(rat) :: r
      r = make(int(floor(v * p_grid + 0.5_real64, int64), i16), int(p_grid, i16))
    end function
  end function

  ! A damped oscillator (omega0^2 = 4, 2 zeta omega0 = 2, zeta = 1/2) pushed by w, position out:
  ! continuous (x' = v, v' = -4x - 2v + w) or sampled (h = 1/10, semi-implicit Euler).
  subroutine oscillator(sampled, A, B, C, D)
    logical, intent(in) :: sampled
    type(rat), intent(out) :: A(2, 2), B(2, 1), C(1, 2), D(1, 1)
    C(1, :) = [q_(1), q_(0)]
    D(1, 1) = q_(0)
    if (sampled) then
      A(1, :) = [q_(24, 25), q_(2, 25)]; A(2, :) = [q_(-2, 5), q_(4, 5)]
      B(:, 1) = [q_(1, 100), q_(1, 10)]
    else
      A(1, :) = [q_(0), q_(1)]; A(2, :) = [q_(-4), q_(-2)]
      B(:, 1) = [q_(0), q_(1)]
    end if
  end subroutine

  ! The certificate s with gamma2 replaced by gamma2 * f (a tampered copy).
  function scale_gamma2(s, f) result(t)
    character(*), intent(in) :: s
    type(rat), intent(in) :: f
    character(:), allocatable :: t
    integer :: at, end, c
    type(rat) :: g
    at = index(s, '"gamma2":') + 9
    if (s(at:at) == '"') then          ! "n/d": end at the closing quote
      end = at + index(s(at + 1:), '"')
      c = index(s(at:end), '/') + at - 1
      read (s(at + 1:c - 1), *) g%num
      read (s(c + 1:end - 1), *) g%den
    else                               ! an integer: end at its last digit
      end = at + scan(s(at:), ',}') - 2
      read (s(at:end), *) g%num
      g%den = 1
    end if
    t = s(:at - 1) // rat_json(g * f) // s(end + 1:)
  end function

  ! Closed loop A - B K of a double integrator with sampling period h.
  function closed_loop(h, k1, k2) result(A)
    type(rat), intent(in) :: h, k1, k2
    type(rat) :: A(2, 2), b1, b2
    b1 = h * h / q_(2); b2 = h
    A(1, 1) = q_(1) - b1 * k1; A(1, 2) = h - b1 * k2
    A(2, 1) = -(b2 * k1);      A(2, 2) = q_(1) - b2 * k2
  end function

  subroutine save_text(name, text)
    character(*), intent(in) :: name, text
    integer :: unit
    open (newunit=unit, file=name, access='stream', form='unformatted', &
          status='replace', action='write')
    write (unit) text
    close (unit)
  end subroutine
end module

program main
  use certificates
  implicit none
  type(truss) :: t
  type(rat), allocatable :: q(:), r(:, :)
  character(4096) :: home
  character(32) :: arg
  character(:), allocatable :: checker
  type(rat) :: A(2, 2), B(2, 1), C(1, 2), D(1, 1)
  character(:), allocatable :: br
  integer :: panels, status, good, bad, bad_gain
  panels = 4
  if (command_argument_count() > 0) then
    call get_command_argument(1, arg)
    read (arg, *) panels
  end if
  call get_environment_variable('ENGLIB_HOME', home, status=status)
  if (status /= 0) home = '../..'
  checker = '"' // trim(home) // '/scripts/englib-check" '
  t = warren(panels, load=-10)
  call equilibrium(t, q, r)
  call save_text('warren_fortran.json', equilibrium_json(t, q, r))
  q(1) = q(1) + q_(1)  ! tamper with one force density
  call save_text('warren_fortran_tampered.json', equilibrium_json(t, q, r))
  call save_text('warren_fortran_stability.json', stability_json(t))
  call save_text('lyapunov_fortran.json', lyapunov_json(closed_loop(q_(1), q_(1, 4), q_(7, 8))))
  call oscillator(.false., A, B, C, D)
  call save_text('ctlyapunov_fortran.json', ct_lyapunov_json(A))
  call save_text('bounded_real_ct_fortran.json', bounded_real_json(A, B, C, D, .true.))
  call oscillator(.true., A, B, C, D)
  br = bounded_real_json(A, B, C, D, .false.)
  call save_text('bounded_real_fortran.json', br)
  ! tamper: claim a 10 % smaller gamma^2 with the same storage matrix
  call save_text('bounded_real_fortran_tampered.json', scale_gamma2(br, q_(9, 10)))
  call execute_command_line(checker // 'warren_fortran.json warren_fortran_stability.json ' // &
                            'lyapunov_fortran.json ctlyapunov_fortran.json ' // &
                            'bounded_real_fortran.json bounded_real_ct_fortran.json', exitstat=good)
  call execute_command_line(checker // 'warren_fortran_tampered.json', exitstat=bad)
  call execute_command_line(checker // 'bounded_real_fortran_tampered.json', exitstat=bad_gain)
  if (good /= 0 .or. bad /= 1 .or. bad_gain /= 1) error stop 'UNEXPECTED checker result'
  print '(a)', 'as expected: equilibrium, stability, Lyapunov (discrete and continuous) and ' // &
    'H-infinity (discrete and continuous) certificates verified, tampered rejected'
end program
