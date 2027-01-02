import unittest
from fractions import Fraction

from englib_cert import check, robot_separation_certificate

CELL = {"person_speed": 2, "error": "1/20", "clearance": "1/10"}
BRAKES = {"reaction": "1/10", "deceleration": 5}


def simulate(cert, dt=1e-4):
    """The true distance when the robot stands still: both move towards each other at full speed,
    and the sensor shows the distance too large."""
    number = lambda x: float(Fraction(str(x)))      # noqa: E731
    person, error, reaction, brake = (number(cert[k]) for k in
                                      ("personSpeed", "error", "reaction", "deceleration"))
    fields = [(number(f["distance"]), number(f["speed"])) for f in cert["fields"]]
    targets = [v for _, v in fields] + [0.0]
    gap, speed, t, seen = fields[0][0] + 1, fields[0][1], 0.0, []
    while speed > 0:
        while len(seen) < len(fields) and gap + error <= fields[len(seen)][0]:
            seen.append(t)
        target = targets[sum(t >= s + reaction for s in seen)]
        speed = max(target, speed - brake * dt) if speed > target else speed
        gap -= (person + speed) * dt
        t += dt
    return gap


class RobotSeparationTest(unittest.TestCase):
    def test_smallest_fields_hold_in_a_simulation(self):
        for speeds in ([0.5], [1.5, 0.5], [2, 1, 0.25]):
            cert = robot_separation_certificate(speeds=speeds, **CELL, **BRAKES)
            result = check([cert])[0]
            self.assertEqual(result.verdict, "separation-kept", result.error)
            self.assertGreaterEqual(simulate(cert), 0.1 - 1e-3)

    def test_one_centimetre_less_is_refused(self):
        cert = robot_separation_certificate(speeds=[1.5, 0.5], **CELL, **BRAKES)
        for k, name in ((0, "the next field"), (1, "the clearance")):
            wrong = [Fraction(str(f["distance"])) for f in cert["fields"]]
            wrong[k] -= Fraction(1, 100)
            refused = check([robot_separation_certificate(speeds=[1.5, 0.5], distances=wrong,
                                                          **CELL, **BRAKES)])[0]
            self.assertIn(f"fields[{k}]", refused.error)
            self.assertIn(name, refused.error)

    def test_measured(self):
        cert = robot_separation_certificate(speeds=[1.5], measured=[("3/10", "1/4")], **CELL)
        self.assertEqual(cert["fields"][0]["distance"], 1)
        self.assertTrue(check([cert])[0].ok)
        del cert["fields"][0]["measured"]
        self.assertIn("reaction", check([cert])[0].error)


if __name__ == "__main__":
    unittest.main()
