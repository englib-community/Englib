! Tests of require and of the stored proofs of englib.f90: every case of
! ../stored-proofs/cases.json, the checks with several kinds of number, and the failures.
!
!   make stored_proofs_test && ./stored_proofs_test     (needs the checker, see englib.f90)
!   ./stored_proofs_test FOLDER     compares the reader with a list: FOLDER/expected.txt holds lines
!                                   "p0.json ok" or "p0.json stale"

program stored_proofs_test
  use, intrinsic :: iso_fortran_env, only: int32, int64, real32, real64
  use englib
  implicit none
  character(*), parameter :: samples = '../stored-proofs/'
  integer :: failures = 0
  character(256) :: folder

  call get_command_argument(1, folder)
  if (folder /= '') then
    call files(trim(folder))
  else
    call cases()
    call guards()
    call checker()
  end if
  if (failures > 0) error stop 'some tests failed'
  print '(a)', 'all tests passed'

contains

  subroutine expect(ok, what)
    logical, intent(in) :: ok
    character(*), intent(in) :: what
    if (ok) return
    failures = failures + 1
    print '(2a)', 'FAILED: ', what
  end subroutine

  !> The cases of cases.json. It is read line by line, in the layout of make_samples.py: the module
  !> has no general JSON reader for its users.
  subroutine cases()
    character(256) :: line
    character(:), allocatable :: file, subject, key, message
    type(proof) :: p
    real(real64) :: x(2)
    integer :: u, stat, n, code, passed, optional_, before
    logical :: read_, loaded, is_optional
    open (newunit=u, file=samples // 'cases.json', status='old', action='read')
    passed = 0
    optional_ = 0
    file = ''
    subject = ''
    n = 0
    before = 0
    read_ = .false.
    loaded = .false.
    is_optional = .false.
    do
      read (u, '(a)', iostat=stat) line
      if (stat /= 0) exit
      key = part(line, 1)
      select case (key)
      case ('file')
        file = part(line, 2)
        subject = ''
        n = 0
        loaded = .false.
        is_optional = .false.
        before = failures
      case ('subject')
        subject = part(line, 2)
      case ('read')
        read_ = index(line, 'true') > 0
      case ('optional')
        is_optional = .true.
      case ('inside')
        if (.not. loaded) call load_case(p, file, subject, read_)
        loaded = .true.
        call expect(n == 2, file // ': two inputs')
        n = 0
        call expect(p%covers(x) .eqv. index(line, 'true') > 0, file // ': covers')
        call p%require(x, code, message)
        call expect((code == englib_ok) .eqv. index(line, 'true') > 0, file // ': ' // message)
      case ('flow', 'vibration', 'w', 'L')
        n = n + 1
        x(n) = number(line)
      end select
      if (line(1:2) == ' }') then            ! the end of a case
        if (.not. (loaded .or. is_optional)) call load_case(p, file, subject, read_)
        if (is_optional) then                ! the network and the clauses are not compared
          optional_ = optional_ + 1
        else
          passed = passed + merge(1, 0, failures == before)
        end if
      end if
    end do
    close (u)
    print '(i0, a, i0, a)', passed, ' cases passed, ', optional_, ' optional ones left out'
    call expect(passed + optional_ == 20, 'the number of cases')
  end subroutine

  subroutine load_case(p, file, subject, read_)
    type(proof), intent(out) :: p
    character(*), intent(in) :: file, subject
    logical, intent(in) :: read_
    integer :: code
    character(:), allocatable :: message
    if (subject == '') then
      call p%load(samples // file, mode='stored', stat=code, errmsg=message)
    else
      call p%load(samples // file, mode='stored', subject=subject, stat=code, errmsg=message)
    end if
    call expect(code == merge(englib_ok, englib_stale_proof, read_), file // ': ' // message)
  end subroutine

  !> The k-th text in quotes of a line, or ''.
  function part(line, k) result(t)
    character(*), intent(in) :: line
    integer, intent(in) :: k
    character(:), allocatable :: t
    integer :: i, at, n
    t = ''
    at = 0
    do i = 1, 2 * k - 1
      n = index(line(at + 1:), '"')
      if (n == 0) return
      at = at + n
    end do
    n = index(line(at + 1:), '"')
    t = line(at + 1:at + n - 1)
  end function

  real(real64) function number(line) result(x)
    character(*), intent(in) :: line
    character(:), allocatable :: t
    t = trim(adjustl(line(index(line, ':') + 1:)))
    if (t(len(t):) == ',') t = t(:len(t) - 1)
    select case (t)
    case ('"NaN"')
      x = nan64()
    case ('"Infinity"')
      x = infinity64()
    case ('"-Infinity"')
      x = -infinity64()
    case default
      read (t, *) x
    end select
  end function

  ! From their bits: the tests also run with options that let the compiler assume that there are
  ! none of these.
  real(real64) function nan64()
    nan64 = transfer(int(z'7FF8000000000000', int64), 1.0_real64)
  end function

  real(real64) function infinity64()
    infinity64 = transfer(int(z'7FF0000000000000', int64), 1.0_real64)
  end function

  subroutine guards()
    type(proof) :: p, none, beam
    integer :: code
    character(:), allocatable :: message
    real(real64), parameter :: past = 0.300000011920929_real64   ! the real64 after the end
    real(real32) :: tiny_, nan
    call p%load(samples // 'pump.json', mode='stored', inputs=['flow     ', 'vibration'])
    call expect(p%name == 'pump' .and. p%claim == 'normal > alarm' .and. &
                p%arithmetic == 'binary32', 'what is proved')
    call expect(.not. p%covers([0.5_real64, past]) .and. &
                p%covers([0.5_real32, real(past, real32)]), 'real32 and real64')
    call expect(all(p%covers(reshape([0.5, 0.1, 2.0, 0.1, 1.0, 0.3], [2, 3])) .eqv. &
                    [.true., .false., .true.]), 'one call in each column')
    call p%require(reshape([0.5, 0.1, 2.0, 0.1], [2, 2]), code, message)
    call expect(code == englib_outside_proof .and. index(message, 'flow = 2 (column 2)') == 1, &
                message)
    call p%require([0.5, 0.4], code, message)
    call expect(index(message, 'vibration = 0.4 is outside') == 1, message)
    call p%require([0.5, -1.25e-7], code, message)
    call expect(index(message, 'vibration = -1.25e-7 is outside') == 1, message)
    nan = transfer(int(z'7FC00000', int32), nan)
    call expect(.not. p%covers([0.5, nan]) .and. .not. p%covers([0.5_real64, nan64()]), 'NaN')
    call p%require([nan64(), 0.0_real64], code, message)
    call expect(code == englib_outside_proof .and. index(message, 'flow = NaN') == 1, message)
    tiny_ = transfer(int(z'80000001', int32), tiny_)             ! the greatest real32 below 0
    call expect(.not. p%covers([tiny_, 0.0]) .and. p%covers([-0.0, 0.0]), 'just below 0, and -0')
    call p%require(0.5, code, message)
    call expect(code == englib_invalid_input, 'too few inputs')
    call none%require([0.5, 0.1], code, message)
    call expect(code == englib_stale_proof .and. .not. none%covers([0.5, 0.1]), 'not loaded')
    call beam%load(samples // 'beam.json', mode='stored', inputs=['L', 'w'], stat=code, &
                   errmsg=message)
    call expect(code == englib_invalid_input .and. .not. beam%covers([22e3, 6.0]), 'swapped')
    call beam%load(samples // 'beam.json', mode='sotred', stat=code)
    call expect(code == englib_invalid_input, 'a mode that does not exist')
  end subroutine

  subroutine checker()
    type(proof) :: p
    integer :: code
    character(:), allocatable :: message
    call require(day(90))
    call require(day(100), stat=code, errmsg=message)
    call expect(code == englib_not_proven .and. len(message) > 0, 'a louder day')
    call require(day(90), verdict='other', stat=code)
    call expect(code == englib_not_proven, 'another verdict')
    call require(samples // 'beam.ec0b4cdea0a9.cert.json')
    call require(samples // 'pump.json')
    call require(samples // 'refuse_subject.json', stat=code)
    call expect(code == englib_stale_proof, 'a stored proof that is stale')
    call require('nothing.json', stat=code)
    call expect(code == englib_invalid_input, 'no such file')
    call p%load(samples // 'pump.json', mode='check')
    call expect(p%covers([0.5, 0.1]), 'the mode check')
  end subroutine

  type(json) function day(level)
    integer, intent(in) :: level
    day = obj([kv('kind', 'noise-dose'), kv('country', 'US'), kv('law', '29-cfr-1910-95'), &
               kv('periods', arr([obj([kv('level', q(level)), kv('hours', q(4))])]))])
  end function

  subroutine files(folder)
    character(*), intent(in) :: folder
    type(proof) :: p
    character(80) :: name, expected
    character(:), allocatable :: message
    integer :: u, stat, code, n
    open (newunit=u, file=folder // '/expected.txt', status='old', action='read')
    n = 0
    do
      read (u, *, iostat=stat) name, expected
      if (stat /= 0) exit
      n = n + 1
      call p%load(folder // '/' // trim(name), mode='stored', stat=code, errmsg=message)
      call expect(code == merge(englib_ok, englib_stale_proof, expected == 'ok'), &
                  trim(name) // ' ' // trim(expected) // ' ' // message)
    end do
    close (u)
    print '(i0, a, i0, a)', n, ' files, ', failures, ' wrong'
  end subroutine

end program
