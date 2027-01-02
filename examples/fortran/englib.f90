! englib.f90: write Englib certificates from Fortran (2008) and check them. One module, no
! dependencies (POSIX shell for the checker).
!
!   use englib
!   type(json) :: cert
!   cert = obj([kv("kind", "noise-dose"), kv("country", "US"), kv("law", "29-cfr-1910-95"), &
!               kv("periods", arr([obj([kv("level", q(90)), kv("hours", q(4))]), &
!                                  obj([kv("level", q(95)), kv("hours", q(2))])]))])
!   call require(cert)                      ! nothing if it is proved, else stops with a message
!   r = check(cert)                         ! or look yourself: r%ok, r%verdict, r%error
!
! A proof about a function, stored in a file, guards each call (docs/other-languages.md):
!   type(proof) :: pump
!   call pump%load("englib_proofs/pump.json")
!   call pump%require([flow, vibration])    ! stops if the inputs are outside the proved ranges
!   answer = network(flow, vibration)
!
! require and load stop the program (error stop) when something is not proved. With the optional
! arguments stat and errmsg they return instead, as allocate does: stat is englib_ok (0) or
!   englib_not_proven       the checker refused the certificate; the claim may still be true
!   englib_outside_proof    this call is not covered: an input outside of the ranges, or NaN
!   englib_stale_proof      the stored proof is missing, damaged, edited or not the one expected
!   englib_checker_missing  the checker is missing or gave no clear answer: nothing was decided
!   englib_invalid_input    the call itself is wrong, such as a wrong number of inputs
! and errmsg (character(:), allocatable) says why.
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
! They stop with a message when the checker cannot run. For them, a refused certificate is not an
! error: r%ok is .false. and r%error says why.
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
  use, intrinsic :: iso_fortran_env, only: int32, int64, output_unit, real32, real64
  use, intrinsic :: ieee_arithmetic, only: ieee_is_finite
  implicit none
  private
  public :: json, result, obj, arr, kv, q, str, int, num, check, check_all, check_files
  public :: array_file, sha256_hex
  public :: require, proof
  public :: englib_ok, englib_not_proven, englib_outside_proof, englib_stale_proof
  public :: englib_checker_missing, englib_invalid_input

  !> The values of stat; see the top of the file.
  integer, parameter :: englib_ok = 0, englib_not_proven = 1, englib_outside_proof = 2, &
    englib_stale_proof = 3, englib_checker_missing = 4, englib_invalid_input = 5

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

  !> A text of any length, for arrays of them.
  type :: string
    character(:), allocatable :: s
  end type

  !> A stored proof: a function meets a claim for all inputs in the proved ranges. load reads it;
  !> then require or covers check the inputs of each call. A proof that is not loaded covers
  !> nothing. The numbers are compared exactly as they are given: so give them in the kind that the
  !> function reads (real32 for a proof in binary32), after any rounding of your program.
  type :: proof
    character(:), allocatable :: name        ! the name of the function
    character(:), allocatable :: claim       ! what is proved, such as "normal > alarm"
    character(:), allocatable :: arithmetic  ! "real" (rounding is not covered), a number format
                                             ! such as "binary32", or "integers"
    character(:), allocatable :: subject     ! one SHA-256 for everything that was proved
    type(string), allocatable, private :: inputs(:), evidence(:)
    !> The ranges for doubles: a real64 is in the exact range if and only if it is in this one.
    real(real64), allocatable, private :: low(:), high(:)
  contains
    procedure :: load => load_proof
    procedure :: show => show_proof
    procedure, private :: require64_0, require64_1, require64_2, require32_0, require32_1, &
      require32_2, covers64_0, covers64_1, covers64_2, covers32_0, covers32_1, covers32_2
    !> call p%require(x [, stat, errmsg]): stops, or sets stat, unless x is in the proved ranges.
    !> x is one number (for one input), an array with a number for each input, or a matrix with
    !> one call in each column.
    generic :: require => require64_0, require64_1, require64_2, require32_0, require32_1, &
      require32_2
    !> p%covers(x): whether x is in the proved ranges; for a matrix, an array with one answer for
    !> each column. NaN is in no range, also when the program is compiled with -ffast-math.
    generic :: covers => covers64_0, covers64_1, covers64_2, covers32_0, covers32_1, covers32_2
  end type

  !> call require(certificate [, verdict, image, stat, errmsg]): stops, or sets stat, unless the
  !> certificate (a json, or the name of a file) is proved. See require_json and require_file.
  interface require
    module procedure require_json, require_file
  end interface

  !> A value of a JSON text that is read: the kind is { [ " 0 (a number), t (true or false) or n
  !> (null). `up` is the object or list that holds it, `next` the first value after it and all
  !> that it holds.
  type :: node
    character :: kind = ' '
    integer :: up = 0, next = 0
    character(:), allocatable :: key, text
  end type

  !> A strict reader of JSON. `why` says what is wrong, or is empty.
  type :: reader
    character(:), allocatable :: s, why
    type(string), allocatable :: keep(:)     ! the fields of the outer object to keep, or none: all
    type(node), allocatable :: n(:)
    integer :: at = 1, count = 0
  end type

  !> A fraction of any size: natural numbers in base 10**9, the lowest digit first, without zeros
  !> at the end.
  type :: fraction
    logical :: negative = .false.
    integer(int64), allocatable :: num(:), den(:)
  end type
  integer(int64), parameter :: base = 1000000000_int64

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

  pure function itoa(n) result(s)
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
    character(:), allocatable :: why
    call run_checker(dir, names, rs, why, image)
    if (why /= '') error stop 'englib check: ' // why
  end function

  !> The work of check_files. why says that the checker cannot run, or is empty.
  subroutine run_checker(dir, names, rs, why, image)
    character(*), intent(in) :: dir, names(:)
    type(result), allocatable, intent(out) :: rs(:)
    character(:), allocatable, intent(out) :: why
    character(*), intent(in), optional :: image
    character(:), allocatable :: img, cmd, files, checker, home, line, folder
    integer :: j, u, stat, code, n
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
            ' && pwd)":/work:ro ' // shell_quote(img) // ' --json'
    else
      checker = env('ENGLIB_CHECK')
      home = env('ENGLIB_HOME')
      if (checker == '' .and. home /= '') checker = home // '/scripts/englib-check'
      if (checker == '') checker = built_check
      if (checker == '') checker = 'englib-check'
      cmd = shell_quote(checker) // ' --json'
    end if
    allocate (rs(size(names)))
    folder = new_folder()
    if (folder == '') then
      why = 'no temporary folder can be made'
      return
    end if
    code = -1
    call execute_command_line(cmd // files // ' > ' // folder // '/answers 2>/dev/null', &
                              exitstat=code, cmdstat=stat)
    if (stat /= 0 .and. code <= 1) code = -1         ! gfortran gives 127 here if it is missing
    n = 0
    open (newunit=u, file=folder // '/answers', status='old', action='read', iostat=stat)
    if (stat == 0) then
      do while (n < size(names))
        line = ''
        do
          read (u, '(a)', advance='no', iostat=stat, size=j) buf
          line = line // buf(:j)
          if (stat /= 0) exit
        end do
        if (.not. is_iostat_eor(stat)) exit
        if (len_trim(line) == 0) cycle
        n = n + 1
        rs(n)%ok = field(line, 'ok') == 'true'
        rs(n)%kind = field(line, 'kind')
        rs(n)%verdict = field(line, 'verdict')
        rs(n)%error = field(line, 'error')
        rs(n)%line = line
      end do
      close (u)
    end if
    call execute_command_line('rm -rf ' // folder)
    why = ''
    if (code == 126 .or. code == 127) then
      why = 'the Englib checker was not found (' // cmd // '): install it (pip install ' // &
            'englib-check), or set ENGLIB_CHECK to its path'
    else if (code /= 0 .and. code /= 1) then
      why = 'the Englib checker did not run (exit status ' // itoa(int(code, int64)) // '): ' // cmd
    else if (n /= size(names)) then
      why = 'the Englib checker gave no answer for some certificates: ' // cmd
    end if
  end subroutine

  !> A new folder for temporary files, which others cannot have made; '' if there is none.
  function new_folder() result(dir)
    character(:), allocatable :: dir
    integer(int64) :: tick
    integer :: try, stat, cmdstat
    integer, parameter :: tries = 100          ! other processes may take the same name
    call system_clock(tick)
    do try = 1, tries
      dir = '/tmp/englib-' // itoa(tick) // '-' // itoa(int(try, int64))
      call execute_command_line('mkdir -m 755 ' // dir // ' 2>/dev/null', exitstat=stat, &
                                cmdstat=cmdstat)
      if (stat == 0 .and. cmdstat == 0) return
    end do
    dir = ''
  end function

  !> Checks certificates with the Lean checker; one result per certificate, in order. They are
  !> written to a temporary folder, removed afterwards, so they cannot refer to array files:
  !> write those certificates to a folder and use check_files.
  function check_all(certs, image) result(rs)
    type(json), intent(in) :: certs(:)
    character(*), intent(in), optional :: image
    type(result), allocatable :: rs(:)
    character(:), allocatable :: why
    call run_texts(certs, rs, why, image)
    if (why /= '') error stop 'englib check: ' // why
  end function

  !> The work of check_all; see run_checker.
  subroutine run_texts(certs, rs, why, image)
    type(json), intent(in) :: certs(:)
    type(result), allocatable, intent(out) :: rs(:)
    character(:), allocatable, intent(out) :: why
    character(*), intent(in), optional :: image
    character(:), allocatable :: dir
    character(32) :: names(size(certs))
    integer :: j, u
    dir = new_folder()
    if (dir == '') then
      why = 'no temporary folder can be made'
      return
    end if
    do j = 1, size(certs)
      names(j) = 'cert' // itoa(int(j, int64)) // '.json'
      open (newunit=u, file=dir // '/' // trim(names(j)), status='replace', action='write')
      write (u, '(a)') certs(j)%text
      close (u)
    end do
    call execute_command_line('chmod 644 ' // dir // '/*.json')
    call run_checker(dir, names, rs, why, image)
    call execute_command_line('rm -rf ' // dir)
  end subroutine

  !> Checks one certificate.
  function check(cert, image) result(r)
    type(json), intent(in) :: cert
    character(*), intent(in), optional :: image
    type(result) :: r
    type(result), allocatable :: rs(:)
    rs = check_all([cert], image)
    r = rs(1)
  end function

  !> Stops the program unless the certificate is proved, or sets stat if it is present. Some
  !> certificates prove bad news, such as the verdicts ALARM and mechanism (docs/verdicts.json):
  !> they fail too, unless verdict says that this is expected. With verdict, any other one fails.
  subroutine require_json(cert, verdict, image, stat, errmsg)
    type(json), intent(in) :: cert
    character(*), intent(in), optional :: verdict, image
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    type(result), allocatable :: rs(:)
    character(:), allocatable :: why
    call run_texts([cert], rs, why, image)
    call judge(rs, 'the certificate', why, verdict, stat, errmsg)
  end subroutine

  !> The same for a file: a certificate, with the array files beside it, or a stored proof.
  subroutine require_file(file, verdict, image, stat, errmsg)
    character(*), intent(in) :: file
    character(*), intent(in), optional :: verdict, image
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    type(result), allocatable :: rs(:)
    type(string), allocatable :: files(:)
    type(proof) :: p
    character(:), allocatable :: why, bytes
    call read_file(trim(file), bytes, why)
    if (why /= '') then
      call finish(englib_invalid_input, 'require: ' // trim(file) // ' ' // why, stat, errmsg)
      return
    end if
    files = words(trim(file(index(file, '/', back=.true.) + 1:)), achar(0))
    if (index(bytes, '"englibProof"') > 0) then
      call read_proof(trim(file), p, files, why)
      if (why /= '') then
        call finish(englib_stale_proof, why, stat, errmsg)
        return
      end if
    end if
    call run_checker(folder_of(trim(file)), fixed(files), rs, why, image)
    call judge(rs, trim(file), why, verdict, stat, errmsg)
  end subroutine

  !> The end of require, with the answers of the checker.
  subroutine judge(rs, what, missing, verdict, stat, errmsg)
    type(result), intent(in) :: rs(:)
    character(*), intent(in) :: what, missing
    character(*), intent(in), optional :: verdict
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    integer :: i
    if (missing /= '') then
      call finish(englib_checker_missing, missing, stat, errmsg)
      return
    end if
    do i = 1, size(rs)
      if (.not. rs(i)%ok) then
        call finish(englib_not_proven, what // ' (' // rs(i)%kind // ') is not proved: ' // &
                    rs(i)%error, stat, errmsg)
        return
      end if
      if (present(verdict)) then
        if (rs(i)%verdict == verdict) cycle
        call finish(englib_not_proven, what // ' (' // rs(i)%kind // '): the verdict is "' // &
                    rs(i)%verdict // '", and "' // verdict // '" was expected', stat, errmsg)
        return
      end if
      select case (rs(i)%verdict)
      case ('ALARM', 'ambiguous', 'k-bounded', 'mechanism', 'passive-with-shortage', &
            'cannot-balance', 'no-shakedown', 'supercritical', 'unsat-over-reals', &
            'requirement-violated', 'infeasible', &
            'limits-in-conflict', 'hypothesis-rejected', &
            'probability-too-high')
        call finish(englib_not_proven, what // ' (' // rs(i)%kind // ') is right, and its ' // &
                    'verdict is "' // rs(i)%verdict // '" (if you expect this, add verdict="' // &
                    rs(i)%verdict // '")', stat, errmsg)
        return
      end select
    end do
    call finish(englib_ok, '', stat, errmsg)
  end subroutine

  !> Gives stat and errmsg back, or stops the program at a failure if stat is not present.
  subroutine finish(code, message, stat, errmsg)
    integer, intent(in) :: code
    character(*), intent(in) :: message
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    if (present(errmsg)) errmsg = message
    if (present(stat)) then
      stat = code
    else if (code /= englib_ok) then
      error stop 'englib: ' // message
    end if
  end subroutine

  ! ---------------------------------------------------------------------------------------------
  ! Stored proofs (docs/stored-proofs.md)
  ! ---------------------------------------------------------------------------------------------

  !> Reads a stored proof (a file that Python's englib.proved wrote, say). Stops the program, or
  !> sets stat, if the file is missing, damaged, edited or does not agree with its certificates
  !> (englib_stale_proof).
  !>
  !> mode: "check" runs the checker again on the certificates, so nothing in the files is trusted;
  !> "stored" does not, and trusts them, for a program in service. Without mode, the environment
  !> variable ENGLIB_MODE gives it, else it is "check".
  !> inputs: the names of the inputs that your program gives, in its order; another order in the
  !> proof is an error, so a swap is noticed.
  !> subject: the SHA-256 that your program expects in the file; another one is stale.
  !>
  !> It does not know which function you guard, and does not compare the network and the claim with
  !> those of the certificate.
  subroutine load_proof(self, file, mode, inputs, subject, stat, errmsg)
    class(proof), intent(out) :: self
    character(*), intent(in) :: file
    character(*), intent(in), optional :: mode, inputs(:), subject
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    type(proof) :: p
    type(string), allocatable :: files(:)
    type(result), allocatable :: rs(:)
    character(:), allocatable :: how, why
    logical :: same
    integer :: i, code
    how = env('ENGLIB_MODE')
    if (how == '' .or. how == 'auto') how = 'check'   ! auto: Python can search a proof again
    if (present(mode)) how = trim(mode)
    if (how /= 'check' .and. how /= 'stored') then
      call finish(englib_invalid_input, 'load: the mode is "check" or "stored", not "' // how // &
                  '"', stat, errmsg)
      return
    end if
    call read_proof(trim(file), p, files, why)
    code = englib_stale_proof
    if (why == '' .and. present(subject)) then
      if (p%subject /= subject) why = 'the stored proof ' // trim(file) // ' is not the one ' // &
        'that this program expects: its subject is ' // p%subject
    end if
    if (why == '' .and. present(inputs)) then
      same = size(inputs) == size(p%inputs)
      do i = 1, merge(size(inputs), 0, same)
        same = same .and. trim(inputs(i)) == p%inputs(i)%s
      end do
      code = englib_invalid_input
      if (.not. same) why = 'load: the inputs of the proof ' // p%name // ' are, in order: ' // &
        joined_names(p%inputs)
    end if
    if (why == '' .and. how == 'check') then
      code = englib_checker_missing
      call run_checker(folder_of(trim(file)), fixed(files), rs, why)
      do i = 1, merge(size(rs), 0, why == '')
        if (rs(i)%ok .or. why /= '') cycle
        code = englib_not_proven
        why = files(i)%s // ' is not proved: ' // rs(i)%error
      end do
    end if
    if (why /= '') then
      call finish(code, why, stat, errmsg)
      return
    end if
    self%name = p%name
    self%claim = p%claim
    self%arithmetic = p%arithmetic
    self%subject = p%subject
    self%inputs = p%inputs
    self%evidence = p%evidence
    self%low = p%low
    self%high = p%high
    call finish(englib_ok, '', stat, errmsg)
  end subroutine

  !> Prints the claim, the ranges, and what the proof assumes and must be checked by other means.
  subroutine show_proof(self, unit)
    class(proof), intent(in) :: self
    integer, intent(in), optional :: unit
    integer :: u, i
    u = output_unit
    if (present(unit)) u = unit
    if (.not. allocated(self%low)) then
      write (u, '(a)') 'no stored proof is loaded'
      return
    end if
    write (u, '(a)') 'Stored proof "' // self%name // '": ' // self%claim, 'for all'
    do i = 1, size(self%low)
      write (u, '(a)') '  ' // self%inputs(i)%s // ' from ' // shown(self%low(i), .false.) // &
        ' to ' // shown(self%high(i), .false.)
    end do
    write (u, '(a)') 'Arithmetic: ' // self%arithmetic, 'Not proved, to check by other means:'
    write (u, '(a)') ('  - ' // self%evidence(i)%s, i=1, size(self%evidence))
  end subroutine

  !> The first number of x that is not in its range, with one call in each column: input i of call
  !> j, or i = 0 if all are inside.
  pure subroutine look64(self, n, m, x, i, j)
    class(proof), intent(in) :: self
    integer, intent(in) :: n, m
    real(real64), intent(in) :: x(n, m)
    integer, intent(out) :: i, j
    do j = 1, m
      do i = 1, n
        if (.not. inside(self, i, x(i, j))) return
      end do
    end do
    i = 0
  end subroutine

  pure subroutine look32(self, n, m, x, i, j)
    class(proof), intent(in) :: self
    integer, intent(in) :: n, m
    real(real32), intent(in) :: x(n, m)
    integer, intent(out) :: i, j
    do j = 1, m
      do i = 1, n
        if (.not. inside(self, i, widened(x(i, j)))) return
      end do
    end do
    i = 0
  end subroutine

  !> Whether x is in the range of input i. The places are compared, not the numbers: so NaN is
  !> outside, and tiny numbers count, whatever the compiler options.
  pure logical function inside(self, i, x)
    class(proof), intent(in) :: self
    integer, intent(in) :: i
    real(real64), intent(in) :: x
    inside = place(self%low(i)) <= place(x) .and. place(x) <= place(self%high(i))
  end function

  !> The end of require: input i of call j is outside, or i = 0. x is its value.
  subroutine outcome(self, i, j, calls, x, single, stat, errmsg)
    class(proof), intent(in) :: self
    integer, intent(in) :: i, j, calls
    real(real64), intent(in) :: x
    logical, intent(in) :: single
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    character(:), allocatable :: call_
    if (i == 0) then
      call finish(englib_ok, '', stat, errmsg)
      return
    end if
    call_ = ''
    if (calls > 1) call_ = ' (column ' // itoa(int(j, int64)) // ')'
    call finish(englib_outside_proof, self%inputs(i)%s // ' = ' // shown(x, single) // call_ // &
                ' is outside the proved range, ' // shown(self%low(i), .false.) // ' to ' // &
                shown(self%high(i), .false.) // ': nothing is proved for this call (' // &
                self%name // ')', stat, errmsg)
  end subroutine

  subroutine require64_2(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x(:, :)
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    integer :: i, j
    if (refused(self, size(x, 1), stat, errmsg)) return
    call look64(self, size(x, 1), size(x, 2), x, i, j)
    if (i == 0) then
      call outcome(self, 0, 0, 0, 0.0_real64, .false., stat, errmsg)
    else
      call outcome(self, i, j, size(x, 2), x(i, j), .false., stat, errmsg)
    end if
  end subroutine

  subroutine require32_2(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x(:, :)
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    integer :: i, j
    if (refused(self, size(x, 1), stat, errmsg)) return
    call look32(self, size(x, 1), size(x, 2), x, i, j)
    if (i == 0) then
      call outcome(self, 0, 0, 0, 0.0_real64, .true., stat, errmsg)
    else
      call outcome(self, i, j, size(x, 2), widened(x(i, j)), .true., stat, errmsg)
    end if
  end subroutine

  !> Whether require cannot compare n numbers: no proof is loaded, or it has another number of
  !> inputs. Then it stops the program or sets stat.
  logical function refused(self, n, stat, errmsg)
    class(proof), intent(in) :: self
    integer, intent(in) :: n
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    refused = .true.
    if (.not. allocated(self%low)) then
      call finish(englib_stale_proof, 'no stored proof is loaded', stat, errmsg)
      return
    end if
    refused = n /= size(self%low)
    if (refused) call finish(englib_invalid_input, 'the proof ' // self%name // ' has ' // &
      itoa(size(self%low, kind=int64)) // ' inputs (' // joined_names(self%inputs) // '), not ' // &
      itoa(int(n, int64)), stat, errmsg)
  end function

  subroutine require64_1(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x(:)
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    integer :: i, j
    if (refused(self, size(x), stat, errmsg)) return
    call look64(self, size(x), 1, x, i, j)
    call outcome(self, i, 1, 1, x(max(i, 1)), .false., stat, errmsg)
  end subroutine

  subroutine require64_0(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    call require64_1(self, [x], stat, errmsg)
  end subroutine

  subroutine require32_1(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x(:)
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    integer :: i, j
    if (refused(self, size(x), stat, errmsg)) return
    call look32(self, size(x), 1, x, i, j)
    call outcome(self, i, 1, 1, widened(x(max(i, 1))), .true., stat, errmsg)
  end subroutine

  subroutine require32_0(self, x, stat, errmsg)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x
    integer, intent(out), optional :: stat
    character(:), allocatable, intent(out), optional :: errmsg
    call require32_1(self, [x], stat, errmsg)
  end subroutine

  pure function covers64_2(self, x) result(ok)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x(:, :)
    logical :: ok(size(x, 2))
    integer :: i, j, k
    ok = allocated(self%low)
    if (.not. allocated(self%low)) return
    if (size(x, 1) /= size(self%low)) error stop 'englib covers: wrong number of inputs'
    do k = 1, size(x, 2)
      call look64(self, size(x, 1), 1, x(:, k:k), i, j)
      ok(k) = i == 0
    end do
  end function

  pure function covers32_2(self, x) result(ok)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x(:, :)
    logical :: ok(size(x, 2))
    integer :: i, j, k
    ok = allocated(self%low)
    if (.not. allocated(self%low)) return
    if (size(x, 1) /= size(self%low)) error stop 'englib covers: wrong number of inputs'
    do k = 1, size(x, 2)
      call look32(self, size(x, 1), 1, x(:, k:k), i, j)
      ok(k) = i == 0
    end do
  end function

  pure logical function covers64_1(self, x)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x(:)
    integer :: i, j
    covers64_1 = .false.
    if (.not. allocated(self%low)) return
    if (size(x) /= size(self%low)) error stop 'englib covers: wrong number of inputs'
    call look64(self, size(x), 1, x, i, j)
    covers64_1 = i == 0
  end function

  pure logical function covers64_0(self, x)
    class(proof), intent(in) :: self
    real(real64), intent(in) :: x
    covers64_0 = covers64_1(self, [x])
  end function

  pure logical function covers32_1(self, x)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x(:)
    integer :: i, j
    covers32_1 = .false.
    if (.not. allocated(self%low)) return
    if (size(x) /= size(self%low)) error stop 'englib covers: wrong number of inputs'
    call look32(self, size(x), 1, x, i, j)
    covers32_1 = i == 0
  end function

  pure logical function covers32_0(self, x)
    class(proof), intent(in) :: self
    real(real32), intent(in) :: x
    covers32_0 = covers32_1(self, [x])
  end function

  !> Reads a stored proof and the names of its certificates, by the rules of docs/stored-proofs.md.
  !> why says what is wrong, or is empty.
  subroutine read_proof(file, p, files, why)
    character(*), intent(in) :: file
    type(proof), intent(out) :: p
    type(string), allocatable, intent(out) :: files(:)
    character(:), allocatable, intent(out) :: why
    call consistent(file, p, files, why)
    if (why /= '') why = 'the stored proof ' // file // ' cannot be used: ' // why
  end subroutine

  subroutine consistent(file, p, files, why)
    character(*), intent(in) :: file
    type(proof), intent(out) :: p
    type(string), allocatable, intent(out) :: files(:)
    character(:), allocatable, intent(out) :: why
    character(*), parameter :: fields = 'englibProof name function subject parts domain claim ' // &
      'arithmetic evidence summary checker certificates'
    type(reader) :: d
    character(:), allocatable :: bytes, function_, lines, low, high, name
    type(string), allocatable :: clauses(:)
    type(fraction), allocatable :: lows(:), highs(:)
    integer :: parts, claim, domain, certs, i, k, n
    logical :: exists
    inquire (file=file, exist=exists)
    if (wrong(exists, 'there is no such file (prove the claim first)', why)) return
    call read_file(file, bytes, why)
    if (why /= '') return
    call parse(d, bytes)
    why = d%why
    if (why /= '') return
    i = child(d, 1, 'englibProof')
    if (wrong(i > 0, 'it is not a stored proof', why)) return
    if (wrong(d%n(i)%kind == '0', 'it is not a stored proof', why)) return
    if (wrong(d%n(i)%text == '1', 'its format is version ' // d%n(i)%text // &
              ', and this program reads version 1', why)) return
    d%why = ''
    if (child(d, 1, 'networkFile') > 0) then
      call only(d, 1, fields // ' networkFile')
      call only(d, child(d, 1, 'networkFile'), 'file sha256')
    else
      call only(d, 1, fields)
    end if
    call only(d, get(d, 1, 'checker'), 'englib commit lean')
    p%name = text(d, get(d, 1, 'name'))
    p%subject = text(d, get(d, 1, 'subject'))
    p%arithmetic = text(d, get(d, 1, 'arithmetic'))
    lines = text(d, get(d, 1, 'summary'))
    p%evidence = texts(d, get(d, 1, 'evidence'))

    ! The SHA-256 of each part, and one for all of them, sorted by key.
    function_ = text(d, get(d, 1, 'function'))
    parts = get(d, 1, 'parts')
    claim = get(d, 1, 'claim')
    if (d%why == '' .and. function_ /= 'network' .and. function_ /= 'formula') &
      d%why = 'it is about neither a network nor a formula'
    call only(d, parts, 'arithmetic claim domain ' // function_)
    call only(d, claim, 'text clauses')
    lines = 'arithmetic ' // text(d, get(d, parts, 'arithmetic')) // achar(10) // &
            'claim ' // text(d, get(d, parts, 'claim')) // achar(10) // &
            'domain ' // text(d, get(d, parts, 'domain')) // achar(10) // &
            function_ // ' ' // text(d, get(d, parts, function_)) // achar(10)
    why = d%why
    if (why /= '') return
    if (wrong(sha256_hex(lines) == p%subject, 'its subject does not agree with its parts', &
              why)) return
    if (wrong(text(d, get(d, parts, 'arithmetic')) == p%arithmetic, 'its arithmetic was edited', &
              why)) return
    p%claim = text(d, get(d, claim, 'text'))
    clauses = texts(d, get(d, claim, 'clauses'))
    if (d%why == '' .and. size(clauses) == 0) d%why = 'it claims nothing'
    lines = p%claim // achar(10)
    do i = 1, size(clauses)
      lines = lines // clauses(i)%s // achar(10)
    end do
    why = d%why
    if (why /= '') return
    if (wrong(sha256_hex(lines) == text(d, get(d, parts, 'claim')), 'its claim was edited', &
              why)) return

    ! The domain: the exact ends, and the nearest doubles inside.
    domain = get(d, 1, 'domain')
    n = items(d, domain)
    why = d%why
    if (why /= '') return
    if (wrong(n > 0, 'it has no inputs', why)) return
    allocate (p%inputs(n), p%low(n), p%high(n), lows(n), highs(n))
    lines = ''
    i = domain + 1
    do k = 1, n
      call only(d, i, 'name low high lowDouble highDouble')
      name = text(d, get(d, i, 'name'))
      low = text(d, get(d, i, 'low'))
      high = text(d, get(d, i, 'high'))
      p%inputs(k)%s = name
      p%low(k) = double_of(d, get(d, i, 'lowDouble'))
      p%high(k) = double_of(d, get(d, i, 'highDouble'))
      why = d%why
      if (why /= '') return
      if (wrong(index(name, achar(10)) == 0, 'an input has a strange name', why)) return
      if (.not. lowest_terms(low, lows(k))) why = low // ' is not a fraction in lowest terms'
      if (.not. lowest_terms(high, highs(k))) why = high // ' is not a fraction in lowest terms'
      if (why /= '') return
      if (wrong(compare(lows(k), highs(k)) <= 0, 'the range of ' // name // ' is empty', &
                why)) return
      if (wrong(next_inside(p%low(k), lows(k), 1) .and. next_inside(p%high(k), highs(k), -1), &
                'the ends of ' // name // ' for doubles were edited', why)) return
      lines = lines // low // ' ' // high // ' ' // name // achar(10)
      i = d%n(i)%next
    end do
    if (wrong(all_different(p%inputs), 'two inputs have the same name', why)) return
    if (wrong(sha256_hex(lines) == text(d, get(d, parts, 'domain')), 'its domain was edited', &
              why)) return

    ! Each certificate: its bytes, and the box and the arithmetic that it is about.
    certs = get(d, 1, 'certificates')
    n = items(d, certs)
    why = d%why
    if (why /= '') return
    if (wrong(n > 0, 'it has no certificate', why)) return
    allocate (files(n))
    i = certs + 1
    do k = 1, n
      call only(d, i, 'file sha256 kind')
      name = text(d, get(d, i, 'file'))
      why = d%why
      if (why /= '') return
      if (wrong(len(name) > 0 .and. scan(name, '/\:' // achar(0)) == 0 .and. name /= '.' .and. &
                name /= '..', '"' // name // '" is not the name of a file beside it', why)) return
      files(k)%s = name
      call agree(folder_of(file) // '/' // name, text(d, get(d, i, 'sha256')), &
                 text(d, get(d, i, 'kind')), p%arithmetic, lows, highs, why)
      if (why == '') why = d%why
      if (why /= '') then
        why = 'its certificate ' // name // ' ' // why
        return
      end if
      i = d%n(i)%next
    end do
  end subroutine

  !> Whether a certificate has the SHA-256 and the kind given, and covers the ranges and the
  !> arithmetic.
  subroutine agree(file, sha, kind, arithmetic, lows, highs, why)
    character(*), intent(in) :: file, sha, kind, arithmetic
    type(fraction), intent(in) :: lows(:), highs(:)
    character(:), allocatable, intent(out) :: why
    type(reader) :: c
    type(fraction) :: low, high
    character(:), allocatable :: bytes, format
    integer :: i, j, k
    logical :: robust, inside
    call read_file(file, bytes, why)
    if (why /= '') return
    if (wrong(sha256_hex(bytes) == sha, 'was changed', why)) return
    c%keep = words('kind inputs inputLow inputHigh format integers float', ' ')
    call parse(c, bytes)
    why = c%why
    if (why /= '') return
    if (wrong(text(c, get(c, 1, 'kind')) == kind, 'is of another kind', why)) return
    robust = kind == 'robust'
    select case (kind)
    case ('robust', 'relu-bounds', 'relu-float-bounds', 'relu-proof', 'relu-deployed', &
          'net-graph-bounds', 'net-graph-float-bounds', 'net-graph-proof', 'net-graph-deployed')
    case default
      why = 'is of the kind ' // kind // ', which cannot be used'
      return
    end select
    if (robust) then
      i = get(c, 1, 'inputs')
      j = i
    else
      i = get(c, 1, 'inputLow')
      j = get(c, 1, 'inputHigh')
    end if
    inside = items(c, i) == size(lows)
    if (items(c, j) /= size(highs)) inside = .false.
    i = i + 1
    j = j + 1
    do k = 1, merge(size(lows), 0, inside .and. c%why == '')
      if (robust) then
        low = number(c, get(c, i, 'lo'))
        high = number(c, get(c, j, 'hi'))
      else
        low = number(c, i)
        high = number(c, j)
      end if
      inside = compare(low, lows(k)) <= 0 .and. compare(highs(k), high) <= 0
      if (c%why /= '' .or. .not. inside) exit
      i = c%n(i)%next
      j = c%n(j)%next
    end do
    why = c%why
    if (why /= '') return
    if (wrong(inside, 'is about a narrower domain than the proof', why)) return
    if (child(c, 1, 'integers') > 0) then
      format = 'integers'
    else if (kind == 'relu-deployed') then
      format = text(c, get(c, get(c, 1, 'float'), 'format'))
    else if (index(kind, 'float') > 0 .or. index(kind, 'deployed') > 0) then
      format = text(c, get(c, 1, 'format'))
    else
      format = 'real'
    end if
    why = c%why
    if (why /= '') return
    if (wrong(format == arithmetic, 'is about another arithmetic', why)) return
  end subroutine

  !> .true., and the reason in why, unless ok.
  logical function wrong(ok, reason, why)
    logical, intent(in) :: ok
    character(*), intent(in) :: reason
    character(:), allocatable, intent(inout) :: why
    wrong = .not. ok
    why = ''
    if (wrong) why = reason
  end function

  logical function all_different(names)
    type(string), intent(in) :: names(:)
    integer :: i, j
    all_different = .false.
    do i = 2, size(names)
      do j = 1, i - 1
        if (same_text(names(i)%s, names(j)%s)) return
      end do
    end do
    all_different = .true.
  end function

  !> Equal texts, also in their length: == ignores blanks at the end.
  pure logical function same_text(a, b)
    character(*), intent(in) :: a, b
    same_text = len(a) == len(b)
    if (same_text) same_text = a == b
  end function

  function joined_names(names) result(s)
    type(string), intent(in) :: names(:)
    character(:), allocatable :: s
    integer :: i
    s = ''
    do i = 1, size(names)
      if (i > 1) s = s // ', '
      s = s // names(i)%s
    end do
  end function

  !> The texts with one length, filled with blanks.
  function fixed(files) result(names)
    type(string), intent(in) :: files(:)
    character(:), allocatable :: names(:)
    integer :: i, wide
    wide = 1
    do i = 1, size(files)
      wide = max(wide, len(files(i)%s))
    end do
    allocate (character(wide) :: names(size(files)))
    do i = 1, size(files)
      names(i) = files(i)%s
    end do
  end function

  !> The folder of a file ('.' if it has none).
  function folder_of(file) result(dir)
    character(*), intent(in) :: file
    character(:), allocatable :: dir
    dir = file(:index(file, '/', back=.true.))
    if (dir == '') dir = './'
    dir = dir // '.'
  end function

  !> The parts of a text between separators.
  function words(t, separator) result(w)
    character(*), intent(in) :: t
    character, intent(in) :: separator
    type(string), allocatable :: w(:)
    integer :: i, n, from, to
    n = 1
    do i = 1, len(t)
      if (t(i:i) == separator) n = n + 1
    end do
    allocate (w(n))
    from = 1
    do i = 1, n
      to = index(t(from:) // separator, separator) + from - 2
      w(i)%s = t(from:to)
      from = to + 2
    end do
  end function

  subroutine read_file(file, bytes, why)
    character(*), intent(in) :: file
    character(:), allocatable, intent(out) :: bytes, why
    integer :: u, stat
    integer(int64) :: n
    why = ''
    open (newunit=u, file=file, access='stream', form='unformatted', status='old', &
          action='read', iostat=stat)
    if (stat == 0) then
      inquire (unit=u, size=n)
      allocate (character(max(n, 0_int64)) :: bytes)
      if (n > 0) read (u, iostat=stat) bytes
      close (u)
    end if
    if (stat /= 0) why = 'cannot be read'
  end subroutine

  ! --- JSON -------------------------------------------------------------------------------------

  !> Reads the JSON text s: strictly, without rounding a number. It refuses repeated fields, NaN,
  !> infinities, deep nesting and bytes that are not UTF-8. Of the outer object it keeps only the
  !> fields in d%keep, if there are any, so the weights of a large network take no memory.
  subroutine parse(d, s)
    type(reader), intent(inout) :: d
    character(*), intent(in) :: s
    integer, parameter :: some = 64
    d%s = s
    d%why = ''
    if (.not. allocated(d%keep)) allocate (d%keep(0))
    allocate (d%n(some))
    call value(d, 0, '', .true., 0)
    call space(d)
    if (d%why == '' .and. d%at <= len(d%s)) call bad(d)
  end subroutine

  recursive subroutine value(d, up, key, keep, depth)
    type(reader), intent(inout) :: d
    integer, intent(in) :: up, depth
    character(*), intent(in) :: key
    logical, intent(in) :: keep
    integer, parameter :: max_depth = 1000
    type(string), allocatable :: seen(:), more(:)
    character(:), allocatable :: t
    character :: c, close
    logical :: kept
    integer :: me, i, n
    call space(d)
    c = peek(d)
    if (index('-0123456789', c) > 0) c = '0'
    if (c == 'f') c = 't'
    me = 0
    if (keep) then
      call add(d, c, up, key)
      me = d%count
    end if
    select case (c)
    case ('{', '[')
      if (depth >= max_depth) then
        d%why = 'it is nested too deeply'
        return
      end if
      close = merge('}', ']', c == '{')
      d%at = d%at + 1
      call space(d)
      if (peek(d) == close) then
        d%at = d%at + 1
      else
        n = 0
        allocate (seen(8))
        do
          kept = keep
          t = ''
          if (c == '{') then
            call space(d)
            call quoted(d, t)
            call space(d)
            call expect(d, ':')
            if (d%why /= '') return
            do i = 1, n
              if (same_text(seen(i)%s, t)) d%why = 'the field ' // t // ' is repeated'
            end do
            if (n == size(seen)) then
              allocate (more(2 * n))
              more(:n) = seen
              call move_alloc(more, seen)
            end if
            n = n + 1
            seen(n)%s = t
            if (depth == 0 .and. size(d%keep) > 0) then
              kept = .false.
              do i = 1, size(d%keep)
                kept = kept .or. same_text(d%keep(i)%s, t)
              end do
            end if
          end if
          call value(d, me, t, kept, depth + 1)
          call space(d)
          if (d%why /= '') return
          if (peek(d) /= ',') exit
          d%at = d%at + 1
        end do
        call expect(d, close)
      end if
    case ('"')
      call quoted(d, t)
      if (keep) d%n(me)%text = t
    case ('0')
      i = d%at
      call read_number(d)
      if (keep) d%n(me)%text = d%s(i:d%at - 1)
    case ('t', 'n')
      do i = 4, 5
        if (d%at + i - 1 > len(d%s)) exit
        t = d%s(d%at:d%at + i - 1)
        if (same_text(t, 'true') .or. same_text(t, 'null') .or. same_text(t, 'false')) then
          d%at = d%at + i
          c = ' '
          exit
        end if
      end do
      if (c /= ' ') call bad(d)
    case default
      call bad(d)
    end select
    if (keep) d%n(me)%next = d%count + 1
  end subroutine

  subroutine add(d, kind, up, key)
    type(reader), intent(inout) :: d
    character, intent(in) :: kind
    integer, intent(in) :: up
    character(*), intent(in) :: key
    type(node), allocatable :: more(:)
    if (d%count == size(d%n)) then
      allocate (more(2 * d%count))
      more(:d%count) = d%n
      call move_alloc(more, d%n)
    end if
    d%count = d%count + 1
    d%n(d%count)%kind = kind
    d%n(d%count)%up = up
    d%n(d%count)%key = key
  end subroutine

  !> The next character, or achar(0) at the end of the text.
  pure character function peek(d)
    type(reader), intent(in) :: d
    peek = achar(0)
    if (d%at <= len(d%s)) peek = d%s(d%at:d%at)
  end function

  subroutine space(d)
    type(reader), intent(inout) :: d
    do while (d%at <= len(d%s))
      if (scan(d%s(d%at:d%at), ' ' // achar(9) // achar(10) // achar(13)) == 0) return
      d%at = d%at + 1
    end do
  end subroutine

  subroutine bad(d)
    type(reader), intent(inout) :: d
    if (d%why == '') d%why = 'is not JSON (byte ' // itoa(int(d%at, int64)) // ')'
  end subroutine

  subroutine expect(d, c)
    type(reader), intent(inout) :: d
    character, intent(in) :: c
    if (d%at > len(d%s) .or. peek(d) /= c) then
      call bad(d)
    else
      d%at = d%at + 1
    end if
  end subroutine

  subroutine digits(d)
    type(reader), intent(inout) :: d
    integer :: n
    n = verify(d%s(d%at:), '0123456789') - 1
    if (n < 0) n = len(d%s) - d%at + 1
    if (n == 0) call bad(d)
    d%at = d%at + n
  end subroutine

  subroutine read_number(d)
    type(reader), intent(inout) :: d
    if (peek(d) == '-') d%at = d%at + 1
    if (peek(d) == '0') then
      d%at = d%at + 1
    else
      call digits(d)
    end if
    if (peek(d) == '.') then
      d%at = d%at + 1
      call digits(d)
    end if
    if (peek(d) == 'e' .or. peek(d) == 'E') then
      d%at = d%at + 1
      if (peek(d) == '+' .or. peek(d) == '-') d%at = d%at + 1
      call digits(d)
    end if
  end subroutine

  !> A text in quotes, without its escapes.
  subroutine quoted(d, t)
    type(reader), intent(inout) :: d
    character(:), allocatable, intent(out) :: t
    integer :: from, k, v, w
    character(*), parameter :: codes = '"\/bfnrt'
    character(*), parameter :: means = '"\/' // achar(8) // achar(12) // achar(10) // achar(13) // &
      achar(9)
    t = ''
    call expect(d, '"')
    from = d%at
    do while (d%why == '')
      select case (peek(d))
      case ('"')
        t = t // d%s(from:d%at - 1)
        d%at = d%at + 1
        return
      case ('\')
        t = t // d%s(from:d%at - 1)
        d%at = d%at + 1
        k = index(codes, peek(d))
        if (k > 0) then
          t = t // means(k:k)
          d%at = d%at + 1
        else
          call expect(d, 'u')
          call hex4(d, v)
          if (v >= 56320 .and. v < 57344) call bad(d)       ! DC00 to DFFF: a second half alone
          if (v >= 55296 .and. v < 56320) then              ! D800 to DBFF: two halves
            call expect(d, '\')
            call expect(d, 'u')
            call hex4(d, w)
            if (w < 56320 .or. w >= 57344) call bad(d)
            v = 65536 + (v - 55296) * 1024 + (w - 56320)
          end if
          if (d%why /= '') return
          if (v < 65536) then
            t = t // utf8(v)
          else
            t = t // char(240 + v / 262144) // char(128 + mod(v / 4096, 64)) // &
                char(128 + mod(v / 64, 64)) // char(128 + mod(v, 64))
          end if
        end if
        from = d%at
      case (achar(0):achar(31))                             ! also the end of the text
        call bad(d)
      case default
        call character_(d)
      end select
    end do
  end subroutine

  subroutine hex4(d, v)
    type(reader), intent(inout) :: d
    integer, intent(out) :: v
    integer :: i, k
    v = 0
    do i = 1, 4
      k = index('0123456789abcdef0123456789ABCDEF', peek(d))
      if (k == 0) then
        call bad(d)
        return
      end if
      v = 16 * v + mod(k - 1, 16)
      d%at = d%at + 1
    end do
  end subroutine

  !> One character: ASCII, or well-formed UTF-8 (Unicode, table 3-7).
  subroutine character_(d)
    type(reader), intent(inout) :: d
    integer :: a, b, i, more, low, high
    a = byte(d, 0)
    if (a < 128) then
      d%at = d%at + 1
      return
    end if
    more = 0
    if (a >= 194 .and. a <= 223) more = 1
    if (a >= 224 .and. a <= 239) more = 2
    if (a >= 240 .and. a <= 244) more = 3
    low = 128
    high = 191
    if (a == 224) low = 160
    if (a == 237) high = 159
    if (a == 240) low = 144
    if (a == 244) high = 143
    if (more == 0) call bad(d)
    do i = 1, more
      b = byte(d, i)
      if (b < low .or. b > high) call bad(d)
      low = 128
      high = 191
    end do
    d%at = d%at + more + 1
  end subroutine

  !> The byte i places further, or -1 after the end.
  pure integer function byte(d, i)
    type(reader), intent(in) :: d
    integer, intent(in) :: i
    byte = -1
    if (d%at + i <= len(d%s)) byte = iand(ichar(d%s(d%at + i:d%at + i)), 255)
  end function

  !> The field key of the object at place p, or 0. Its values follow it, up to its `next`.
  pure integer function child(d, p, key)
    type(reader), intent(in) :: d
    integer, intent(in) :: p
    character(*), intent(in) :: key
    child = 0
    if (p < 1) return
    if (d%n(p)%kind /= '{') return
    child = p + 1
    do while (child < d%n(p)%next)
      if (same_text(d%n(child)%key, key)) return
      child = d%n(child)%next
    end do
    child = 0
  end function

  !> The same; if there is none, d%why says so.
  integer function get(d, p, key)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    character(*), intent(in) :: key
    get = child(d, p, key)
    if (get == 0 .and. d%why == '') d%why = 'has no field ' // key
  end function

  !> d%why says so unless the object at p has these fields (separated by blanks) and no others.
  subroutine only(d, p, names)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    character(*), intent(in) :: names
    type(string), allocatable :: name(:)
    integer :: i, k
    if (d%why /= '') return
    name = words(names, ' ')
    do k = 1, size(name)
      i = get(d, p, name(k)%s)
    end do
    if (d%why /= '') return
    i = p + 1
    do while (i < d%n(p)%next)
      if (index(' ' // names // ' ', ' ' // d%n(i)%key // ' ') == 0 .or. &
          index(d%n(i)%key, ' ') > 0) d%why = 'has an unknown field ' // d%n(i)%key
      i = d%n(i)%next
    end do
  end subroutine

  !> The text at p.
  function text(d, p) result(t)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    character(:), allocatable :: t
    t = ''
    if (p > 0) then
      if (d%n(p)%kind == '"') then
        t = d%n(p)%text
        return
      end if
    end if
    if (d%why == '') d%why = 'has something else in place of a text'
  end function

  !> How many values the list at p has.
  integer function items(d, p)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    integer :: i
    items = 0
    if (p > 0) then
      if (d%n(p)%kind == '[') then
        i = p + 1
        do while (i < d%n(p)%next)
          items = items + 1
          i = d%n(i)%next
        end do
        return
      end if
    end if
    if (d%why == '') d%why = 'has something else in place of a list'
  end function

  function texts(d, p) result(t)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    type(string), allocatable :: t(:)
    integer :: i, k
    allocate (t(items(d, p)))
    i = p + 1
    do k = 1, size(t)
      t(k)%s = text(d, i)
      i = d%n(i)%next
    end do
  end function

  !> The number at p, a JSON number, as the nearest double.
  real(real64) function double_of(d, p) result(x)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    integer :: stat
    x = 0
    stat = 1
    if (p > 0) then
      if (d%n(p)%kind == '0') read (d%n(p)%text, *, iostat=stat) x
    end if
    if (stat /= 0 .and. d%why == '') d%why = 'has something else in place of a number'
  end function

  !> The number at p of a certificate, exactly: a JSON number or a text "n/d".
  function number(d, p) result(r)
    type(reader), intent(inout) :: d
    integer, intent(in) :: p
    type(fraction) :: r
    logical :: ok
    ok = .false.
    if (p > 0) then
      if (d%n(p)%kind == '"') ok = ratio(d%n(p)%text, r)
      if (d%n(p)%kind == '0') ok = decimal(d%n(p)%text, r)
    end if
    if (ok) return
    ok = ratio('0', r)
    if (d%why == '') d%why = 'has something else in place of a number'
  end function

  ! --- Exact numbers ----------------------------------------------------------------------------

  !> The place of a finite real64 among all of them: a <= b exactly when place(a) <= place(b), and
  !> -0 and 0 have the same place. It compares bits, so it stays right with -ffast-math, which
  !> lets a compiler assume that there is no NaN and a processor read tiny numbers as 0.
  pure integer(int64) function place(x)
    real(real64), intent(in) :: x
    place = transfer(x, 0_int64)
    if (place < 0) place = (-huge(0_int64) - 1) - place
  end function

  pure logical function finite(x)
    real(real64), intent(in) :: x
    finite = ibits(transfer(x, 0_int64), 52, 11) /= 2047    ! the exponent of infinities and NaN
  end function

  !> A real32 as a real64, exactly, also where the processor reads tiny numbers as 0.
  pure real(real64) function widened(x)
    real(real32), intent(in) :: x
    integer(int32) :: bits, tiny_
    bits = transfer(x, 0_int32)
    tiny_ = ibits(bits, 0, 23)
    if (ibits(bits, 23, 8) == 0 .and. tiny_ /= 0) then      ! a multiple of 2**(-149)
      widened = real(tiny_, real64) * 2.0_real64**(-149)
      if (bits < 0) widened = -widened
    else
      widened = real(x, real64)
    end if
  end function

  !> Whether x is the nearest real64 to the end r of a range, inside the range: the least one at or
  !> above a low end (side 1), the greatest one at or below a high end (side -1).
  pure logical function next_inside(x, r, side)
    real(real64), intent(in) :: x
    type(fraction), intent(in) :: r
    integer, intent(in) :: side
    integer(int64) :: next
    real(real64) :: y
    next_inside = .false.
    if (.not. finite(x)) return
    if (side * compare(of_double(x), r) < 0) return
    next = place(x) - side
    if (next < 0) next = (-huge(0_int64) - 1) - next
    y = transfer(next, y)                                   ! the one before it, outside
    next_inside = .true.
    if (finite(y)) next_inside = side * compare(of_double(y), r) < 0
  end function

  !> The number that a finite real64 holds: a whole number times a power of 2.
  pure function of_double(x) result(r)
    real(real64), intent(in) :: x
    type(fraction) :: r
    integer(int64) :: bits, m
    integer :: e
    bits = transfer(x, 0_int64)
    e = int(ibits(bits, 52, 11), kind(0))
    m = ibits(bits, 0, 52)
    if (e > 0) m = ibset(m, 52)
    e = max(e, 1) - 1075
    r%negative = bits < 0
    allocate (r%num, source=times(natural(itoa(m)), two_to(max(e, 0))))
    allocate (r%den, source=two_to(max(-e, 0)))
  end function

  !> Whether t is a text "n" or "n/d"; r is this number.
  logical function ratio(t, r)
    character(*), intent(in) :: t
    type(fraction), intent(out) :: r
    integer :: from, slash
    ratio = .false.
    r%negative = index(t, '-') == 1
    from = merge(2, 1, r%negative)
    slash = index(t, '/')
    if (slash == 0) slash = len(t) + 1
    if (slash <= from .or. slash == len(t)) return
    if (verify(t(from:slash - 1), '0123456789') > 0) return
    r%num = natural(t(from:slash - 1))
    r%den = [1_int64]
    if (slash < len(t)) then
      if (verify(t(slash + 1:), '0123456789') > 0) return
      r%den = natural(t(slash + 1:))
    end if
    ratio = size(r%den) > 0
  end function

  !> The same, if it is written in lowest terms: no zeros in front, no "-0", no "/1".
  logical function lowest_terms(t, r)
    character(*), intent(in) :: t
    type(fraction), intent(out) :: r
    integer :: from, slash
    lowest_terms = ratio(t, r)
    if (.not. lowest_terms .or. same_text(t, '0')) return
    from = merge(2, 1, r%negative)
    slash = index(t, '/')
    lowest_terms = t(from:from) /= '0'
    if (slash > 0 .and. lowest_terms) lowest_terms = t(slash + 1:slash + 1) /= '0' .and. &
      .not. is_one(r%den) .and. coprime(r%num, r%den)
  end function

  !> A JSON number as the decimal that is written. .false. if its exponent is far beyond any number
  !> format.
  logical function decimal(t, r)
    character(*), intent(in) :: t
    type(fraction), intent(out) :: r
    integer, parameter :: max_exponent_digits = 5
    character(:), allocatable :: digit
    integer :: from, e, point, ten, stat
    decimal = .false.
    r%negative = t(1:1) == '-'
    from = merge(2, 1, r%negative)
    e = scan(t, 'eE')
    ten = 0
    if (e > 0) then
      if (len(t) - e > max_exponent_digits + 1) return
      read (t(e + 1:), *, iostat=stat) ten
      if (stat /= 0) return
    else
      e = len(t) + 1
    end if
    digit = t(from:e - 1)
    point = index(digit, '.')
    if (point > 0) then
      ten = ten - (len(digit) - point)
      digit = digit(:point - 1) // digit(point + 1:)
    end if
    r%num = natural(digit)
    r%den = [1_int64]
    if (ten > 0) r%num = times(r%num, natural('1' // repeat('0', ten)))
    if (ten < 0) r%den = natural('1' // repeat('0', -ten))
    decimal = .true.
  end function

  pure function natural(t) result(a)
    character(*), intent(in) :: t
    integer(int64), allocatable :: a(:)
    integer :: i, last, stat
    integer, parameter :: wide = 9                          ! digits in base 10**9
    allocate (a((len(t) + wide - 1) / wide))
    do i = 1, size(a)
      last = len(t) - wide * (i - 1)
      read (t(max(1, last - wide + 1):last), '(i9)', iostat=stat) a(i)
    end do
    call trim_zeros(a)
  end function

  pure subroutine trim_zeros(a)
    integer(int64), allocatable, intent(inout) :: a(:)
    integer :: n
    n = size(a)
    do while (n > 0)
      if (a(n) /= 0) exit
      n = n - 1
    end do
    if (n < size(a)) a = a(:n)
  end subroutine

  pure function times(a, b) result(c)
    integer(int64), intent(in) :: a(:), b(:)
    integer(int64), allocatable :: c(:)
    integer(int64) :: carry
    integer :: i, j
    allocate (c(size(a) + size(b)))
    c = 0
    do i = 1, size(a)
      carry = 0
      do j = 1, size(b)
        carry = carry + c(i + j - 1) + a(i) * b(j)
        c(i + j - 1) = mod(carry, base)
        carry = carry / base
      end do
      c(i + size(b)) = carry
    end do
    call trim_zeros(c)
  end function

  pure function two_to(k) result(a)
    integer, intent(in) :: k
    integer(int64), allocatable :: a(:)
    integer :: rest
    integer, parameter :: step = 29                         ! 2**29 is below 10**9
    a = [1_int64]
    rest = k
    do while (rest > 0)
      a = times(a, [ishft(1_int64, min(rest, step))])
      rest = rest - step
    end do
  end function

  pure logical function is_one(a)
    integer(int64), intent(in) :: a(:)
    is_one = .false.
    if (size(a) == 1) is_one = a(1) == 1
  end function

  !> -1, 0 or 1, for natural numbers.
  pure integer function compare_natural(a, b)
    integer(int64), intent(in) :: a(:), b(:)
    integer :: i
    compare_natural = sign(1, size(a) - size(b))
    if (size(a) /= size(b)) return
    do i = size(a), 1, -1
      if (a(i) == b(i)) cycle
      compare_natural = merge(1, -1, a(i) > b(i))
      return
    end do
    compare_natural = 0
  end function

  !> -1, 0 or 1, for fractions.
  pure integer function compare(a, b)
    type(fraction), intent(in) :: a, b
    logical :: below_a, below_b
    below_a = a%negative .and. size(a%num) > 0
    below_b = b%negative .and. size(b%num) > 0
    if (below_a .neqv. below_b) then
      compare = merge(-1, 1, below_a)
    else
      compare = compare_natural(times(a%num, b%den), times(b%num, a%den))
      if (below_a) compare = -compare
    end if
  end function

  !> Whether two positive numbers have no common divisor above 1 (the binary algorithm).
  pure logical function coprime(x, y)
    integer(int64), intent(in) :: x(:), y(:)
    integer(int64), allocatable :: a(:), b(:), t(:)
    integer :: order
    a = x
    b = y
    coprime = .false.
    if (mod(a(1), 2_int64) == 0 .and. mod(b(1), 2_int64) == 0) return
    call drop_twos(a)
    call drop_twos(b)
    do
      order = compare_natural(a, b)
      if (order == 0) exit
      if (order < 0) then
        t = a
        a = b
        b = t
      end if
      if (is_one(b)) exit
      call subtract(a, b)
      call drop_twos(a)
    end do
    coprime = is_one(b)
  end function

  pure subroutine drop_twos(a)
    integer(int64), allocatable, intent(inout) :: a(:)
    integer :: i, k
    do while (mod(a(1), 2_int64) == 0)
      k = min(trailz(a(1)), 9)                              ! 2**9 divides 10**9
      do i = 1, size(a)
        if (i < size(a)) then
          a(i) = ishft(a(i), -k) + ishft(base, -k) * iand(a(i + 1), ishft(1_int64, k) - 1)
        else
          a(i) = ishft(a(i), -k)
        end if
      end do
      call trim_zeros(a)
    end do
  end subroutine

  !> a - b, for a at least b.
  pure subroutine subtract(a, b)
    integer(int64), allocatable, intent(inout) :: a(:)
    integer(int64), intent(in) :: b(:)
    integer :: i
    do i = 1, size(a)
      if (i <= size(b)) a(i) = a(i) - b(i)
      if (a(i) < 0) then
        a(i) = a(i) + base
        a(i + 1) = a(i + 1) - 1
      end if
    end do
    call trim_zeros(a)
  end subroutine

  !> The shortest text of a number that reads back as the same real64 (or real32).
  function shown(x, single) result(t)
    real(real64), intent(in) :: x
    logical, intent(in) :: single
    character(:), allocatable :: t, digit
    character(40) :: buf
    character(16) :: form
    real(real64) :: y
    real(real32) :: y32
    integer :: n, e, stat
    if (.not. finite(x)) then
      t = 'NaN'
      if (ibits(transfer(x, 0_int64), 0, 52) == 0) &
        t = merge('-Infinity', 'Infinity ', transfer(x, 0_int64) < 0)
      t = trim(t)
      return
    end if
    if (place(x) == 0) then
      t = '0'
      return
    end if
    do n = 1, 17
      write (form, '("(es40.", i0, "e3)")') n - 1
      write (buf, form) x
      if (single) then
        read (buf, *, iostat=stat) y32
        if (place(widened(y32)) == place(x)) exit
      else
        read (buf, *, iostat=stat) y
        if (place(y) == place(x)) exit
      end if
    end do
    buf = adjustl(buf)
    t = ''
    if (buf(1:1) == '-') t = '-'
    buf = buf(len(t) + 1:)
    read (buf(index(buf, 'E') + 1:), *) e
    digit = buf(1:1) // buf(3:index(buf, 'E') - 1)
    n = len(digit)
    if (e >= 0 .and. e < 15) then                           ! 25000 or 6.2
      if (n <= e + 1) then
        t = t // digit // repeat('0', e + 1 - n)
      else
        t = t // digit(:e + 1) // '.' // digit(e + 2:)
      end if
    else if (e < 0 .and. e > -5) then
      t = t // '0.' // repeat('0', -e - 1) // digit
    else
      t = t // digit(1:1)
      if (n > 1) t = t // '.' // digit(2:)
      t = t // 'e' // itoa(int(e, int64))
    end if
  end function

end module englib
