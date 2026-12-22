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
! A proved certificate means the stated model and data meet the check of its kind, not that a
! real object is safe. See DISCLAIMER.md.

module englib
  use, intrinsic :: iso_fortran_env, only: int64, real64
  use, intrinsic :: ieee_arithmetic, only: ieee_is_finite
  implicit none
  private
  public :: json, result, obj, arr, kv, q, str, int, num, check, check_all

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

  !> Checks certificates with the Lean checker; one result per certificate, in order.
  function check_all(certs, image) result(rs)
    type(json), intent(in) :: certs(:)
    character(*), intent(in), optional :: image
    type(result), allocatable :: rs(:)
    character(:), allocatable :: img, dir, cmd, files, checker, home, name, line
    integer :: j, u, stat, code, n
    integer(int64) :: tick
    character(4096) :: buf
    img = ''
    if (present(image)) img = trim(image)
    if (img == '') img = env('ENGLIB_IMAGE')
    call system_clock(tick)
    dir = '/tmp/englib-' // itoa(tick)
    call execute_command_line('mkdir -m 755 ' // dir, exitstat=stat)
    if (stat /= 0) error stop "englib check: no temporary folder"
    files = ''
    do j = 1, size(certs)
      name = 'cert' // itoa(int(j, int64)) // '.json'
      open (newunit=u, file=dir // '/' // name, status='replace', action='write')
      write (u, '(a)') certs(j)%text
      close (u)
      if (img /= '') then
        files = files // ' ' // name
      else
        files = files // ' ' // dir // '/' // name
      end if
    end do
    call execute_command_line('chmod 644 ' // dir // '/*.json')
    if (img /= '') then
      cmd = env('ENGLIB_CONTAINER_TOOL')
      if (cmd == '') cmd = 'docker'
      cmd = shell_quote(cmd) // ' run --rm -v ' // dir // ':/work:ro ' // shell_quote(img) // &
            ' --json' // files
    else
      checker = env('ENGLIB_CHECK')
      home = env('ENGLIB_HOME')
      if (checker == '' .and. home /= '') checker = home // '/scripts/englib-check'
      if (checker == '') checker = built_check
      if (checker == '') checker = 'englib-check'
      cmd = shell_quote(checker) // ' --json' // files
    end if
    call execute_command_line(cmd // ' > ' // dir // '/answers 2>/dev/null', exitstat=code)
    allocate (rs(size(certs)))
    n = 0
    open (newunit=u, file=dir // '/answers', status='old', action='read', iostat=stat)
    do while (stat == 0 .and. n < size(certs))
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
    call execute_command_line('rm -rf ' // dir)
    if (code /= 0 .and. code /= 1) error stop "englib check: the checker did not run"
    if (n /= size(certs)) error stop "englib check: the checker gave no answer for some certificates"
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
