! englib.f90: write Englib certificates from Fortran (2008) and check them. One module, no
! dependencies (POSIX shell for the checker).
!
!   use englib
!   type(json) :: cert
!   type(result) :: r
!   cert = obj([kv("kind", "noise-dose"), kv("country", "US"), kv("law", "29-cfr-1910-95"), &
!               kv("periods", arr([obj([kv("level", q(90)), kv("hours", q(4))]), &
!                                  obj([kv("level", q(95)), kv("hours", q(2))])]))])
!   r = check(cert)                         ! r%ok, r%verdict, r%error
!
! obj([kv(key, value), ...]) is a JSON object (keys kept in order), arr([...]) an array; a value
! is a json, a string, an integer or a logical (kv takes all four; in an array, wrap strings and
! integers as str(s) and int(n)). The checker reads every number exactly: an integer as it
! is, a real(real64) as the decimal written for it (17 significant digits, which give the same
! real back), and q(n, d) as the exact fraction n/d in lowest terms, written "n/d" (or n when d
! is 1). In an array, wrap reals as num(x). Infinities and NaN are refused.
!
! check() and check_all() write the certificates to a temporary folder and run the checker with
! --json:
!   * the container image given, else the one in ENGLIB_IMAGE, run with docker (or the program
!     in ENGLIB_CONTAINER_TOOL, such as podman);
!   * else the program in ENGLIB_CHECK, else ENGLIB_HOME/scripts/englib-check, else the
!     program in the constant built_check (empty here; the CMake package sets it to the checker
!     it downloaded), else englib-check on the PATH.
! They stop with a message when the checker cannot run. A refused certificate is not an error:
! r%ok is .false. and r%error says why.
!
! Arrays in files (docs/certificate-format.md, "Arrays in files"): wherever a certificate gives
! an array of numbers, it may give instead the reference that array_file returns after writing
! a NumPy .npy file (real(real64) as float64, integers as int64; vectors or matrices) in the
! certificate's folder:
!   mass = array_file(dir, 'arrays/mass.npy', [1.0_real64, 2.0_real64, 0.5_real64])
! Such a certificate is written to that folder and checked there with check_files(dir, names);
! sha256_hex gives the SHA-256 of any bytes.
!
! A proved certificate means the stated model and data meet the check of its kind, not that a
! real object is safe. See DISCLAIMER.md.

module englib
  use, intrinsic :: iso_fortran_env, only: int64, real64
  use, intrinsic :: ieee_arithmetic, only: ieee_is_finite
  implicit none
  private
  public :: json, result, obj, arr, kv, q, str, int, num, check, check_all, check_files
  public :: array_file, sha256_hex

  !> The checker that check() runs when neither ENGLIB_CHECK nor ENGLIB_HOME is set: empty
  !> here (then englib-check on the PATH); the CMake package writes its own copy of this file
  !> with the path of the checker it downloaded.
  character(*), parameter :: built_check = ''

  !> A JSON value, kept as its compact text.
  type :: json
    character(:), allocatable :: text
  end type

  !> The checker's answer for one certificate.
  type :: result
    logical :: ok = .false.                  ! proved (or complies); .false.: refused
    character(:), allocatable :: kind        ! the certificate kind
    character(:), allocatable :: verdict     ! for kinds with a verdict, such as "complies"
    character(:), allocatable :: error       ! why it was refused, often with a fix
    character(:), allocatable :: line        ! the checker's whole line of JSON
  end type

  !> A member "key": value of an object.
  interface kv
    module procedure kv_json, kv_str, kv_int, kv_int64, kv_bool, kv_real
  end interface

  !> An exact fraction: q(n) is n/1, q(n, d) is n/d in lowest terms.
  interface q
    module procedure q1, q2, q1_64, q2_64
  end interface

  !> An integer as a JSON value (the intrinsic int still works on reals and other kinds).
  interface int
    module procedure int_json, int64_json
  end interface

  !> Writes an array as a NumPy .npy file and returns its reference (see array_file_real).
  interface array_file
    module procedure array_file_real, array_file_int64, array_file_int, array_file_real_matrix, &
      array_file_int64_matrix
  end interface

  !> A real(real64) as a JSON number, read exactly as the decimal written.
  interface num
    module procedure real_json
  end interface

contains

  function str(s) result(j)
    character(*), intent(in) :: s
    type(json) :: j
    integer :: i
    character(6) :: u
    j%text = '"'
    do i = 1, len(s)
      select case (s(i:i))
      case ('"', '\')
        j%text = j%text // '\' // s(i:i)
      case (achar(10))
        j%text = j%text // '\n'
      case (achar(9))
        j%text = j%text // '\t'
      case (achar(0):achar(8), achar(11):achar(31))
        write (u, '("\u", z4.4)') iachar(s(i:i))
        j%text = j%text // u
      case default
        j%text = j%text // s(i:i)
      end select
    end do
    j%text = j%text // '"'
  end function

  function int_json(n) result(j)
    integer, intent(in) :: n
    type(json) :: j
    j%text = itoa(int(n, int64))
  end function

  function int64_json(n) result(j)
    integer(int64), intent(in) :: n
    type(json) :: j
    j%text = itoa(n)
  end function

  function q2_64(n, d) result(j)
    integer(int64), intent(in) :: n, d
    type(json) :: j
    integer(int64) :: a, b, t, nn, dd
    if (d == 0) error stop "englib q: zero denominator"
    nn = sign(1_int64, d) * n
    dd = abs(d)
    a = abs(nn)
    b = dd
    do while (b /= 0)
      t = mod(a, b)
      a = b
      b = t
    end do
    if (a > 1) then
      nn = nn / a
      dd = dd / a
    end if
    if (dd == 1) then              ! an integer as itself, n/d as "n/d"
      j%text = itoa(nn)
    else
      j%text = '"' // itoa(nn) // '/' // itoa(dd) // '"'
    end if
  end function

  function q1_64(n) result(j)
    integer(int64), intent(in) :: n
    type(json) :: j
    j = q2_64(n, 1_int64)
  end function

  function q2(n, d) result(j)
    integer, intent(in) :: n, d
    type(json) :: j
    j = q2_64(int(n, int64), int(d, int64))
  end function

  function q1(n) result(j)
    integer, intent(in) :: n
    type(json) :: j
    j = q2_64(int(n, int64), 1_int64)
  end function

  function kv_json(key, v) result(j)
    character(*), intent(in) :: key
    type(json), intent(in) :: v
    type(json) :: j
    type(json) :: k
    k = str(key)
    j%text = k%text // ':' // v%text
  end function

  function kv_str(key, v) result(j)
    character(*), intent(in) :: key, v
    type(json) :: j
    j = kv_json(key, str(v))
  end function

  function kv_int(key, v) result(j)
    character(*), intent(in) :: key
    integer, intent(in) :: v
    type(json) :: j
    j = kv_json(key, int_json(v))
  end function

  function kv_int64(key, v) result(j)
    character(*), intent(in) :: key
    integer(int64), intent(in) :: v
    type(json) :: j
    j = kv_json(key, int64_json(v))
  end function

  !> A real as a JSON number: 17 significant digits, which give the same real64 back (the
  !> checker reads exactly the decimal written). Stops on an infinity or NaN.
  function real_json(x) result(j)
    real(real64), intent(in) :: x
    type(json) :: j
    character(32) :: buf
    if (.not. ieee_is_finite(x)) error stop 'englib: infinite or NaN numbers have no exact value'
    write (buf, '(es25.16e3)') x
    j%text = trim(adjustl(buf))
  end function

  function kv_real(key, v) result(j)
    character(*), intent(in) :: key
    real(real64), intent(in) :: v
    type(json) :: j
    j = kv_json(key, real_json(v))
  end function

  function kv_bool(key, v) result(j)
    character(*), intent(in) :: key
    logical, intent(in) :: v
    type(json) :: j
    type(json) :: b
    b%text = merge('true ', 'false', v)
    b%text = trim(b%text)
    j = kv_json(key, b)
  end function

  !> An object from members kv(key, value).
  function obj(members) result(j)
    type(json), intent(in) :: members(:)
    type(json) :: j
    j%text = '{' // joined(members) // '}'
  end function

  !> An array.
  function arr(items) result(j)
    type(json), intent(in) :: items(:)
    type(json) :: j
    j%text = '[' // joined(items) // ']'
  end function

  function joined(items) result(s)
    type(json), intent(in) :: items(:)
    character(:), allocatable :: s
    integer :: i
    s = ''
    do i = 1, size(items)
      if (i > 1) s = s // ','
      s = s // items(i)%text
    end do
  end function

  function itoa(n) result(s)
    integer(int64), intent(in) :: n
    character(:), allocatable :: s
    character(24) :: buf
    write (buf, '(i0)') n
    s = trim(buf)
  end function

  function env(name) result(v)
    character(*), intent(in) :: name
    character(:), allocatable :: v
    integer :: n, stat
    call get_environment_variable(name, length=n, status=stat)
    if (stat /= 0 .or. n == 0) then
      v = ''
      return
    end if
    allocate (character(n) :: v)
    call get_environment_variable(name, v)
  end function

  function shell_quote(s) result(r)
    character(*), intent(in) :: s
    character(:), allocatable :: r
    integer :: i
    r = "'"
    do i = 1, len(s)
      if (s(i:i) == "'") then
        r = r // "'\''"
      else
        r = r // s(i:i)
      end if
    end do
    r = r // "'"
  end function

  !> The value of a top-level key in one line of the checker's JSON ('' if absent).
  function field(line, key) result(v)
    character(*), intent(in) :: line, key
    character(:), allocatable :: v
    integer :: p, e, code
    v = ''
    p = index(line, '"' // key // '"')
    if (p == 0) return
    p = p + len(key) + 2
    p = p + index(line(p:), ':')
    do while (p <= len(line))
      if (line(p:p) /= ' ') exit
      p = p + 1
    end do
    if (p > len(line)) return
    if (line(p:p) /= '"') then
      e = p
      do while (e <= len(line))
        if (line(e:e) == ',' .or. line(e:e) == '}') exit
        e = e + 1
      end do
      v = trim(line(p:e - 1))
      return
    end if
    p = p + 1
    do while (p <= len(line))
      if (line(p:p) == '"') exit
      if (line(p:p) == '\' .and. p < len(line)) then
        p = p + 1
        select case (line(p:p))
        case ('n')
          v = v // achar(10)
        case ('t')
          v = v // achar(9)
        case ('u')
          read (line(p + 1:p + 4), '(z4)') code
          v = v // utf8(code)
          p = p + 4
        case default
          v = v // line(p:p)
        end select
      else
        v = v // line(p:p)
      end if
      p = p + 1
    end do
  end function

  function utf8(code) result(s)
    integer, intent(in) :: code
    character(:), allocatable :: s
    if (code < 128) then
      s = achar(code)
    else if (code < 2048) then
      s = achar(192 + code / 64) // achar(128 + mod(code, 64))
    else
      s = achar(224 + code / 4096) // achar(128 + mod(code / 64, 64)) // achar(128 + mod(code, 64))
    end if
  end function

  !> The SHA-256 digest (FIPS 180-4) of a string of bytes, as 64 lowercase hexadecimal digits.
  !> Written here so that the module needs no library; it hashes the whole string in memory.
  !> 32-bit words are kept in 64-bit integers and reduced modulo 2**32 after each sum.
  function sha256_hex(bytes) result(hex)
    character(*), intent(in) :: bytes
    character(64) :: hex
    !> FIPS 180-4, 4.2.2: the first 32 bits of the fractional parts of the cube roots of the
    !> first 64 primes.
    integer(int64), parameter :: k(64) = [ &
      int(z'428a2f98', int64), int(z'71374491', int64), int(z'b5c0fbcf', int64), &
      int(z'e9b5dba5', int64), int(z'3956c25b', int64), int(z'59f111f1', int64), &
      int(z'923f82a4', int64), int(z'ab1c5ed5', int64), int(z'd807aa98', int64), &
      int(z'12835b01', int64), int(z'243185be', int64), int(z'550c7dc3', int64), &
      int(z'72be5d74', int64), int(z'80deb1fe', int64), int(z'9bdc06a7', int64), &
      int(z'c19bf174', int64), int(z'e49b69c1', int64), int(z'efbe4786', int64), &
      int(z'0fc19dc6', int64), int(z'240ca1cc', int64), int(z'2de92c6f', int64), &
      int(z'4a7484aa', int64), int(z'5cb0a9dc', int64), int(z'76f988da', int64), &
      int(z'983e5152', int64), int(z'a831c66d', int64), int(z'b00327c8', int64), &
      int(z'bf597fc7', int64), int(z'c6e00bf3', int64), int(z'd5a79147', int64), &
      int(z'06ca6351', int64), int(z'14292967', int64), int(z'27b70a85', int64), &
      int(z'2e1b2138', int64), int(z'4d2c6dfc', int64), int(z'53380d13', int64), &
      int(z'650a7354', int64), int(z'766a0abb', int64), int(z'81c2c92e', int64), &
      int(z'92722c85', int64), int(z'a2bfe8a1', int64), int(z'a81a664b', int64), &
      int(z'c24b8b70', int64), int(z'c76c51a3', int64), int(z'd192e819', int64), &
      int(z'd6990624', int64), int(z'f40e3585', int64), int(z'106aa070', int64), &
      int(z'19a4c116', int64), int(z'1e376c08', int64), int(z'2748774c', int64), &
      int(z'34b0bcb5', int64), int(z'391c0cb3', int64), int(z'4ed8aa4a', int64), &
      int(z'5b9cca4f', int64), int(z'682e6ff3', int64), int(z'748f82ee', int64), &
      int(z'78a5636f', int64), int(z'84c87814', int64), int(z'8cc70208', int64), &
      int(z'90befffa', int64), int(z'a4506ceb', int64), int(z'bef9a3f7', int64), &
      int(z'c67178f2', int64)]
    !> FIPS 180-4, 5.3.3: the first 32 bits of the fractional parts of the square roots of the
    !> first 8 primes.
    integer(int64), parameter :: h0(8) = [ &
      int(z'6a09e667', int64), int(z'bb67ae85', int64), int(z'3c6ef372', int64), &
      int(z'a54ff53a', int64), int(z'510e527f', int64), int(z'9b05688c', int64), &
      int(z'1f83d9ab', int64), int(z'5be0cd19', int64)]
    integer(int64), parameter :: mask = int(z'FFFFFFFF', int64)   ! the low 32 bits
    integer, parameter :: block = 64, length_bytes = 8   ! 512-bit blocks, 64-bit length
    character(16), parameter :: digits = '0123456789abcdef'
    character(:), allocatable :: m
    integer(int64) :: h(8), w(64), a, b, c, d, e, f, g, hh, t1, t2, bits
    integer :: n, at, t, i
    n = len(bytes)
    allocate (character((n + length_bytes) / block * block + block) :: m)
    m = bytes // char(128) // repeat(achar(0), len(m) - n - 1)   ! padding (5.1.1): 1, then 0s
    bits = int(n, int64) * 8
    do i = 1, length_bytes
      m(len(m) - i + 1:len(m) - i + 1) = char(int(ibits(bits, 8 * (i - 1), 8), kind(0)))
    end do
    h = h0
    do at = 0, len(m) - block, block   ! 6.2.2, block by block
      do t = 1, 16
        w(t) = 0
        do i = 1, 4
          w(t) = ior(ishft(w(t), 8), iand(int(ichar(m(at + 4 * t - 4 + i:at + 4 * t - 4 + i)), &
                                              int64), 255_int64))
        end do
      end do
      do t = 17, 64
        w(t) = iand(w(t - 16) + ieor(ieor(rotr(w(t - 15), 7), rotr(w(t - 15), 18)), &
                                     ishft(w(t - 15), -3)) + w(t - 7) + &
                    ieor(ieor(rotr(w(t - 2), 17), rotr(w(t - 2), 19)), ishft(w(t - 2), -10)), mask)
      end do
      a = h(1); b = h(2); c = h(3); d = h(4); e = h(5); f = h(6); g = h(7); hh = h(8)
      do t = 1, 64
        t1 = iand(hh + ieor(ieor(rotr(e, 6), rotr(e, 11)), rotr(e, 25)) + &
                  ieor(iand(e, f), iand(ieor(e, mask), g)) + k(t) + w(t), mask)
        t2 = iand(ieor(ieor(rotr(a, 2), rotr(a, 13)), rotr(a, 22)) + &
                  ieor(ieor(iand(a, b), iand(a, c)), iand(b, c)), mask)
        hh = g; g = f; f = e; e = iand(d + t1, mask); d = c; c = b; b = a; a = iand(t1 + t2, mask)
      end do
      h = iand(h + [a, b, c, d, e, f, g, hh], mask)
    end do
    do i = 1, 8
      do t = 1, 8
        at = int(ibits(h(i), 32 - 4 * t, 4), kind(0)) + 1
        hex(8 * i - 8 + t:8 * i - 8 + t) = digits(at:at)
      end do
    end do
  contains
    !> x (a 32-bit word) rotated right by r bits.
    pure function rotr(x, r) result(y)
      integer(int64), intent(in) :: x
      integer, intent(in) :: r
      integer(int64) :: y
      y = ior(ishft(x, -r), iand(ishft(x, 32 - r), mask))
    end function
  end function

  !> The n low bytes of x, little-endian, as a string.
  function little_endian(x, n) result(s)
    integer(int64), intent(in) :: x
    integer, intent(in) :: n
    character(n) :: s
    integer :: i
    do i = 1, n
      s(i:i) = char(int(ibits(x, 8 * (i - 1), 8), kind(0)))
    end do
  end function

  !> Writes data (little-endian elements, C order) as the NumPy file dir/name, format version
  !> 1.0 with the element type descr and the given shape, as the Python helper array_file does,
  !> and returns the reference {"file": name, "sha256": ...}. name is relative, without '..';
  !> its folder is made if missing (with mkdir -p).
  function write_npy(dir, name, descr, shape, data) result(ref)
    character(*), intent(in) :: dir, name, descr, data
    integer, intent(in) :: shape(:)
    type(json) :: ref
    ! NumPy format 1.0: magic (6 bytes), version (2), header length (2), header ending in a
    ! newline and padded with spaces so that the data start at a multiple of 64 bytes.
    integer, parameter :: prefix = 10, align = 64
    character(:), allocatable :: header, dims, path, blob
    integer :: i, u, slash
    if (len(name) == 0) error stop 'englib array_file: no file name'
    if (name(1:1) == '/' .or. index('/' // name // '/', '/../') > 0) &
      error stop 'englib array_file: the name must be relative, without ..'
    dims = ''
    do i = 1, size(shape)
      if (i > 1) dims = dims // ', '
      dims = dims // itoa(int(shape(i), int64))
    end do
    if (size(shape) == 1) dims = dims // ','
    header = "{'descr': '" // descr // "', 'fortran_order': False, 'shape': (" // dims // "), }"
    header = header // repeat(' ', mod(align - mod(prefix + len(header) + 1, align), align)) // &
             achar(10)
    path = dir // '/' // name
    slash = index(path, '/', back=.true.)
    call execute_command_line('mkdir -p ' // shell_quote(path(:slash - 1)))
    blob = char(147) // 'NUMPY' // achar(1) // achar(0) // &
           little_endian(int(len(header), int64), 2) // header // data
    open (newunit=u, file=path, access='stream', form='unformatted', status='replace', &
          action='write')
    write (u) blob
    close (u)
    ref = obj([kv('file', name), kv('sha256', sha256_hex(blob))])
  end function

  !> Writes values as the NumPy file dir/name of float64 numbers and returns the reference to
  !> put in a certificate in place of the array: {"file": name, "sha256": ...}. shape is
  !> [size(values)] when absent (any shape whose product is size(values) works; C order). name
  !> is relative to the certificate's folder dir, without '..'. The checker reads each real
  !> exactly as the binary fraction it is (0.1 is not 1/10): only dyadic fractions such as 7/8
  !> are kept exactly. Stops on an infinity or NaN.
  function array_file_real(dir, name, values, shape) result(ref)
    character(*), intent(in) :: dir, name
    real(real64), intent(in) :: values(:)
    integer, intent(in), optional :: shape(:)
    type(json) :: ref
    character(8 * size(values)) :: data
    integer :: i
    do i = 1, size(values)
      if (.not. ieee_is_finite(values(i))) &
        error stop 'englib: infinite or NaN numbers have no exact value'
      data(8 * i - 7:8 * i) = little_endian(transfer(values(i), 0_int64), 8)
    end do
    ref = write_npy(dir, name, '<f8', npy_shape(size(values), shape), data)
  end function

  !> Writes values as the NumPy file dir/name of int64 numbers and returns its reference, as
  !> array_file does for reals (for indices, counts and other integers).
  function array_file_int64(dir, name, values, shape) result(ref)
    character(*), intent(in) :: dir, name
    integer(int64), intent(in) :: values(:)
    integer, intent(in), optional :: shape(:)
    type(json) :: ref
    character(8 * size(values)) :: data
    integer :: i
    do i = 1, size(values)
      data(8 * i - 7:8 * i) = little_endian(values(i), 8)
    end do
    ref = write_npy(dir, name, '<i8', npy_shape(size(values), shape), data)
  end function

  !> Default integers, written as int64 (see array_file_int64).
  function array_file_int(dir, name, values, shape) result(ref)
    character(*), intent(in) :: dir, name
    integer, intent(in) :: values(:)
    integer, intent(in), optional :: shape(:)
    type(json) :: ref
    ref = array_file_int64(dir, name, int(values, int64), shape)
  end function

  !> A matrix of reals, written row by row as the checker reads it (A(i, j) is row i, column
  !> j), as array_file does.
  function array_file_real_matrix(dir, name, a) result(ref)
    character(*), intent(in) :: dir, name
    real(real64), intent(in) :: a(:, :)
    type(json) :: ref
    ref = array_file_real(dir, name, reshape(transpose(a), [size(a)]), shape(a))
  end function

  !> A matrix of int64, written row by row (A(i, j) is row i, column j), as array_file does.
  function array_file_int64_matrix(dir, name, a) result(ref)
    character(*), intent(in) :: dir, name
    integer(int64), intent(in) :: a(:, :)
    type(json) :: ref
    ref = array_file_int64(dir, name, reshape(transpose(a), [size(a)]), shape(a))
  end function

  !> The shape of an array of n values: shape if given (its product must be n), else [n].
  function npy_shape(n, shape) result(s)
    integer, intent(in) :: n
    integer, intent(in), optional :: shape(:)
    integer, allocatable :: s(:)
    s = [n]
    if (present(shape)) s = shape
    if (product(s) /= n) error stop 'englib array_file: the shape and the size differ'
  end function

  !> Checks certificate files already written in the folder dir, with the array files they
  !> refer to (paths relative to dir): one result per name (trailing blanks ignored), in order.
  !> With a container image, dir is mounted read-only as the container's /work, so the names
  !> must not leave it. Stops with a message when the checker cannot run, as check_all does.
  function check_files(dir, names, image) result(rs)
    character(*), intent(in) :: dir, names(:)
    character(*), intent(in), optional :: image
    type(result), allocatable :: rs(:)
    character(:), allocatable :: img, cmd, files, checker, home, line, answers
    integer :: j, u, stat, code, n
    integer(int64) :: tick
    character(4096) :: buf
    img = ''
    if (present(image)) img = trim(image)
    if (img == '') img = env('ENGLIB_IMAGE')
    files = ''
    do j = 1, size(names)
      if (img /= '') then
        files = files // ' ' // shell_quote(trim(names(j)))
      else
        files = files // ' ' // shell_quote(dir // '/' // trim(names(j)))
      end if
    end do
    if (img /= '') then
      cmd = env('ENGLIB_CONTAINER_TOOL')
      if (cmd == '') cmd = 'docker'
      cmd = shell_quote(cmd) // ' run --rm -v "$(cd ' // shell_quote(dir) // &
            ' && pwd)":/work:ro ' // shell_quote(img) // ' --json' // files
    else
      checker = env('ENGLIB_CHECK')
      home = env('ENGLIB_HOME')
      if (checker == '' .and. home /= '') checker = home // '/scripts/englib-check'
      if (checker == '') checker = built_check
      if (checker == '') checker = 'englib-check'
      cmd = shell_quote(checker) // ' --json' // files
    end if
    call system_clock(tick)
    answers = '/tmp/englib-answers-' // itoa(tick)
    call execute_command_line(cmd // ' > ' // answers // ' 2>/dev/null', exitstat=code)
    allocate (rs(size(names)))
    n = 0
    open (newunit=u, file=answers, status='old', action='read', iostat=stat)
    do while (stat == 0 .and. n < size(names))
      line = ''
      do
        read (u, '(a)', advance='no', iostat=stat, size=j) buf
        line = line // buf(:j)
        if (stat /= 0) exit
      end do
      if (is_iostat_end(stat)) exit
      stat = 0
      if (len_trim(line) == 0) cycle
      n = n + 1
      rs(n)%ok = field(line, 'ok') == 'true'
      rs(n)%kind = field(line, 'kind')
      rs(n)%verdict = field(line, 'verdict')
      rs(n)%error = field(line, 'error')
      rs(n)%line = line
    end do
    if (stat == 0 .or. is_iostat_end(stat)) close (u)
    call execute_command_line('rm -f ' // answers)
    if (code /= 0 .and. code /= 1) error stop "englib check: the checker did not run"
    if (n /= size(names)) &
      error stop "englib check: the checker gave no answer for some certificates"
  end function

  !> Checks certificates with the Lean checker; one result per certificate, in order. They are
  !> written to a temporary folder, removed afterwards, so they cannot refer to array files:
  !> write those certificates to a folder and use check_files.
  function check_all(certs, image) result(rs)
    type(json), intent(in) :: certs(:)
    character(*), intent(in), optional :: image
    type(result), allocatable :: rs(:)
    character(:), allocatable :: dir
    character(32) :: names(size(certs))
    integer :: j, u, stat
    integer(int64) :: tick
    call system_clock(tick)
    dir = '/tmp/englib-' // itoa(tick)
    call execute_command_line('mkdir -m 755 ' // dir, exitstat=stat)
    if (stat /= 0) error stop "englib check: no temporary folder"
    do j = 1, size(certs)
      names(j) = 'cert' // itoa(int(j, int64)) // '.json'
      open (newunit=u, file=dir // '/' // trim(names(j)), status='replace', action='write')
      write (u, '(a)') certs(j)%text
      close (u)
    end do
    call execute_command_line('chmod 644 ' // dir // '/*.json')
    rs = check_files(dir, names, image)
    call execute_command_line('rm -rf ' // dir)
  end function

  !> Checks one certificate.
  function check(cert, image) result(r)
    type(json), intent(in) :: cert
    character(*), intent(in), optional :: image
    type(result) :: r
    type(result), allocatable :: rs(:)
    rs = check_all([cert], image)
    r = rs(1)
  end function

end module englib
