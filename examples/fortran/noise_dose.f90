! A compliance certificate from Fortran with englib.f90: a day of occupational noise under US
! law 29 CFR 1910.95, Table G-16 (the rule is in Englib, cited by clause; the country is a
! parameter). The same certificate as python/englib_cert's noise_dose_certificate.
!
!   make noise_dose && ./noise_dose [IMAGE]
!
! The checker is the container image IMAGE (for example
! ghcr.io/englib-community/englib-check:0.8.0) or ENGLIB_IMAGE, else ENGLIB_CHECK,
! ENGLIB_HOME/scripts/englib-check or englib-check on the PATH (see englib.f90).
!
! "complies" means the hours and levels given meet the table as transcribed (not yet reviewed
! by a lawyer); it says nothing about the real exposure of a worker. See DISCLAIMER.md.
!
! It then tries the arrays in NumPy files: arrays_in_files writes explicit_step_fortran.json
! and lyapunov_npy_fortran.json here, with their arrays in arrays/, and a copy whose file does
! not match its SHA-256, which the checker must refuse.

program noise_dose
  use, intrinsic :: iso_fortran_env, only: int64, real64
  use englib
  implicit none
  type(json) :: day, louder
  type(result), allocatable :: results(:)
  character(256) :: image
  integer :: i

  call get_command_argument(1, image)
  day = noise_day([90, 95], [4, 2])
  louder = noise_day([90, 96], [4, 2])
  print '(a)', day%text
  results = check_all([day, louder], image)
  do i = 1, size(results)
    print '(a, 1x, a, 1x, a)', merge('PROVED ', 'REFUSED', results(i)%ok), &
      results(i)%verdict, results(i)%error
  end do
  if (.not. (results(1)%ok .and. .not. results(2)%ok)) error stop 1   ! louder day: refused
  if (.not. arrays_in_files(trim(image))) error stop 1

contains

  !> Arrays in NumPy files (array_file, check_files of englib.f90). Whether sha256_hex gives the
  !> published SHA-256 of '' and of 'abc', and the checker proves both certificates and refuses
  !> the one whose array file does not match its hash.
  logical function arrays_in_files(image) result(ok)
    character(*), intent(in) :: image
    character(*), parameter :: dir = '.'
    character(40), parameter :: names(3) = [character(40) :: 'explicit_step_fortran.json', &
      'lyapunov_npy_fortran.json', 'explicit_step_fortran_tampered.json']
    type(json) :: stiffness, step, other, tampered, lyapunov, certs(3)
    type(result), allocatable :: rs(:)
    character(:), allocatable :: original
    integer :: i, u, n
    ok = sha256_hex('') == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855' &
         .and. sha256_hex('abc') == &
         'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
    if (.not. ok) then
      print '(a)', 'SHA-256 differs from its known values'
      return
    end if
    ! explicit-step: a chain of 4 unit masses joined and held at both ends by unit springs; the
    ! upper triangle of its stiffness matrix as (row, column, value) triplets. Each row of |K|
    ! adds up to at most 4, so the row bound proves any step below 1; the step is 1/2.
    stiffness = obj([ &
      kv('rows', array_file(dir, 'arrays/explicit_step_rows.npy', [0, 0, 1, 1, 2, 2, 3])), &
      kv('cols', array_file(dir, 'arrays/explicit_step_cols.npy', [0, 1, 1, 2, 2, 3, 3])), &
      kv('values', array_file(dir, 'arrays/explicit_step_values.npy', &
                              [2, -1, 2, -1, 2, -1, 2] * 1.0_real64))])
    step = obj([kv('kind', 'explicit-step'), kv('step', 0.5_real64), &
                kv('mass', array_file(dir, 'arrays/explicit_step_mass.npy', &
                                      [1, 1, 1, 1] * 1.0_real64)), &
                kv('stiffness', stiffness)])
    ! A copy whose masses are in another file, given with the SHA-256 of the first one.
    other = array_file(dir, 'arrays/explicit_step_mass_tampered.npy', &
                          [1.0_real64, 1.0_real64, 1.0_real64, 0.25_real64])
    open (newunit=u, file=dir // '/arrays/explicit_step_mass.npy', access='stream', &
          form='unformatted', status='old', action='read')
    inquire (unit=u, size=n)
    allocate (character(n) :: original)
    read (u) original
    close (u)
    tampered = obj([kv('kind', 'explicit-step'), kv('step', 0.5_real64), &
                    kv('mass', obj([kv('file', 'arrays/explicit_step_mass_tampered.npy'), &
                                    kv('sha256', sha256_hex(original))])), &
                    kv('stiffness', stiffness)])
    ! dlti-lyapunov: the matrix A of the closed loop of warren_truss.f90 (lyapunov_fortran.json)
    ! in a 2 x 2 file; its entries are dyadic fractions, which a real64 holds exactly.
    lyapunov = obj([kv('kind', 'dlti-lyapunov'), &
      kv('A', array_file(dir, 'arrays/lyapunov_A.npy', &
                         reshape([0.875_real64, -0.25_real64, 0.5625_real64, 0.125_real64], &
                                 [2, 2]))), &
      kv('P', arr([arr([q(281, 108), q(85, 72)]), arr([q(85, 72), q(97, 48)])])), &
      kv('epsilon', q(1, 2)), kv('rho', q(1781, 1997)), &
      kv('L1', arr([arr([int(1), int(0)]), arr([q(255, 454), int(1)])])), &
      kv('D1', arr([q(227, 108), q(4673, 5448)])), &
      kv('L2', arr([arr([int(1), int(0)]), arr([q(-51, 287), int(1)])])), &
      kv('D2', arr([q(1435, 1997), q(869717, 1146278)]))])
    certs = [step, lyapunov, tampered]
    do i = 1, size(names)
      open (newunit=u, file=dir // '/' // trim(names(i)), status='replace', action='write')
      write (u, '(a)') certs(i)%text
      close (u)
    end do
    rs = check_files(dir, names, image)
    do i = 1, size(rs)
      print '(a, 1x, a, 1x, a)', merge('PROVED ', 'REFUSED', rs(i)%ok), trim(names(i)), &
        rs(i)%error
    end do
    ok = rs(1)%ok .and. rs(2)%ok .and. .not. rs(3)%ok
  end function

  !> A working day: levels in dBA and hours, period by period.
  function noise_day(levels, hours) result(day)
    integer, intent(in) :: levels(:), hours(:)
    type(json) :: day
    type(json) :: periods(size(levels))
    integer :: k
    do k = 1, size(levels)
      periods(k) = obj([kv("level", levels(k)), kv("hours", hours(k))])
    end do
    day = obj([kv("kind", "noise-dose"), kv("country", "US"), kv("law", "29-cfr-1910-95"), &
               kv("periods", arr(periods))])
  end function

end program
