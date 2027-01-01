"""Is there really no better cutting plan? A proof of an integer program, checked.

A bar of 10 m is cut into pieces of 3 m (x of them) and 4 m (y of them): 3 x + 4 y <= 10 with
whole x and y. A piece of 3 m earns 3 and a piece of 4 m earns 5. Two long pieces earn 10; two
short ones and a long one earn 11. Is there anything better? The proof splits on y: with at most
one long piece the bar itself allows 11, and with two or more there is no room for a short one.
It is written in the VIPR format that exact integer solvers use, and the checker verifies each
step.

Topic: Money, projects and planning
Question: Can any cutting plan of the bar earn more than the one found?
"""

from englib_cert import check, vipr_certificate

PROOF = """VER 1.0
VAR 2
x y
INT 2
0 1
OBJ max
2 0 3 1 5
CON 3 2
x_low G 0 1 0 1
y_low G 0 1 1 1
bar L 10 2 0 3 1 4
RTP range 11 11
SOL 1
plan 2 0 2 1 1
DER 7
few L 1 1 1 1 { asm } -1
many G 2 1 1 1 { asm } -1
with_few L 11 OBJ { lin 2 2 1 3 1 } -1
no_short L 0 1 0 1 { rnd 2 2 1/3 4 -4/3 } -1
two_long L 2 1 1 1 { rnd 2 2 1/4 0 -3/4 } -1
with_many L 11 OBJ { lin 2 6 3 7 5 } -1
best L 11 OBJ { uns 5 3 8 4 } -1
"""


def certificate() -> dict:
    return vipr_certificate(PROOF)


def main() -> int:
    result = check([certificate()])[0]
    print(result.verdict if result.ok else result.error)
    return 0 if result.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
