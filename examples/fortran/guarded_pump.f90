! A small neural network watches a pump. It was proved once, with Python, that for a flow from 0 to
! 1 and a vibration from 0 to 0.3 it never raises the alarm; the proof is stored in
! ../stored-proofs/pump.json. This program guards the network with it: a call outside these ranges
! is refused, because nothing is proved there. See docs/other-languages.md.
!
!   make guarded_pump && ./guarded_pump
!
! Inside the ranges the answer is proved for this network as it runs in real32; that the network is
! an accurate model of the pump is another question. See DISCLAIMER.md.

program guarded_pump
  use, intrinsic :: iso_fortran_env, only: real32
  use englib
  implicit none
  type(proof) :: pump
  real(real32) :: y(2)
  integer :: stat
  character(:), allocatable :: message

  ! mode="stored" trusts the files; without it, load runs the checker on them once.
  call pump%load("../stored-proofs/pump.json", mode="stored")

  y = answer(0.5, 0.2)
  print '(2a, f4.1, a, f5.1)', pump%claim, ':', y(1), ' >', y(2)

  ! Without stat, require stops the program with this message.
  call pump%require([0.5, 0.4], stat, message)
  print '(a)', message
  if (stat /= englib_outside_proof) error stop 'the call outside was not refused'

contains

  !> The network, which only runs inside the proved ranges: [normal, alarm], the greater one wins.
  function answer(flow, vibration) result(y)
    real(real32), intent(in) :: flow, vibration
    real(real32) :: y(2), a, b
    call pump%require([flow, vibration])
    a = max(0.0, 2 * flow - vibration + 0.5)
    b = max(0.0, -flow + 3 * vibration - 0.25)
    y = [-a + 0.5 * b + 3.5, a + 2 * b - 2]
  end function

end program
