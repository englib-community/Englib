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

program noise_dose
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

contains

  !> A working day: levels in dBA and hours, period by period.
  function noise_day(levels, hours) result(day)
    integer, intent(in) :: levels(:), hours(:)
    type(json) :: day
    type(json) :: periods(size(levels))
    integer :: k
    do k = 1, size(levels)
      periods(k) = obj([kv("level", q(levels(k))), kv("hours", q(hours(k)))])
    end do
    day = obj([kv("kind", "noise-dose"), kv("country", "US"), kv("law", "29-cfr-1910-95"), &
               kv("periods", arr(periods))])
  end function

end program
