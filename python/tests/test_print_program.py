"""The producer of ``print-program`` certificates, and the checker's answers on small programs
(needs the checker, as the other tests)."""

import hashlib
import unittest

from englib_cert import check, print_program_certificate

START = "G21\nG90\nM82\nM140 S60\nM104 S200\nM190 S60\nM109 S200\nG28\nG92 E0\n"


def make(program: str, **kw) -> dict:
    """A printer of 220 × 220 × 250 mm, 200 mm/s at most, 15 mm³/s, a filament of 1.75 mm."""
    args = dict(start=(0, 0, 10), home=(0, 0, 0), volume=((0, 0, 0), (220, 220, 250)),
                max_feed=12000, filament_diameter="1.75", max_flow=15, max_hotend=260,
                max_bed=110, min_extrusion_temp=180, max_retraction=5)
    args.update(kw)
    return print_program_certificate(program, **args)


def verdict(program: str, **kw):
    """The answer of the checker: ``(accepted, message)``."""
    res = check([make(program, **kw)])[0]
    return res.ok, (res.verdict if res.ok else str(res.error))


class Producer(unittest.TestCase):
    def test_decimals_stay_exact(self):
        cert = make("G21\nG1 X1 F100", filament_diameter="1.75")
        self.assertEqual(cert["printer"]["filamentDiameter"], 1.75)
        text = "G21 G1 X1 F100\n"
        self.assertEqual(make(text)["programSha256"], hashlib.sha256(text.encode()).hexdigest())
        self.assertNotIn("programSha256", make(text, tie_to_file=False))


class Checker(unittest.TestCase):
    def test_a_line_is_accepted(self):
        ok, msg = verdict(START + "G1 Z0.2 F600\nG1 X50 Y0 E1 F1500\nM30\n")
        self.assertTrue(ok, msg)

    def test_refusals_with_their_line(self):
        cases = [
            (START + "G1 X50 F13000\n", "line 10: the feed 13000 mm/min is above the limit"),
            (START + "G1 X250 F1000\n", "line 10: the nozzle leaves the build volume"),
            (START.replace("M109 S200", "M104 S200") + "G1 E1 F300\n",
             "line 10: the filament moves before the nozzle has reached 180 degrees"),
            (START + "G1 X50 E40 F6000\n", "line 10: the flow is above the limit"),
            (START + "G1 E-6 F300\n", "line 10: the filament is pulled back by more than"),
            (START.replace("S200\nM190", "S300\nM190"), "above the limit 260"),
            (START + "G2 X5 Y5 I1 J0\n", "G2 is not in the subset"),
            (START + "G1 X1.0005 F100\n", "at most 3 decimals"),
        ]
        for program, expected in cases:
            ok, msg = verdict(program)
            self.assertFalse(ok, program)
            self.assertIn(expected, msg)

    def test_refilling_is_no_flow(self):
        retract = START + "G1 E1 F300\nM83\nG1 E-1 F6000\nG1 E1 F6000\n"
        self.assertTrue(verdict(retract)[0])
        self.assertFalse(verdict(START + "M83\nG1 E-1 F300\nG1 E3 F6000\n")[0])


if __name__ == "__main__":
    unittest.main()
