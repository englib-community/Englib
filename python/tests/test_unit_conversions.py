import unittest
from fractions import Fraction

from englib_cert import UnitMismatch, check, unit_consistency_certificate, unit_conversion

QUANTITIES = [{"name": "t_c", "unit": "°C"}, {"name": "t_k", "unit": "K"},
              {"name": "t_f", "unit": "°F"}, {"name": "p_g", "unit": "barg"},
              {"name": "p", "unit": "Pa"}]
GAUGE = [{"symbol": "barg", "value": 1, "unit": "bar", "offset": 1.01325}]


def certificate(conversions, equations=(), **options):
    return unit_consistency_certificate(QUANTITIES, list(equations), units=GAUGE,
                                        conversions=conversions, **options)


def conversion(source, target, coefficient, offset=0):
    return {"from": source, "to": target, "coefficient": coefficient, "offset": offset}


class UnitConversionTest(unittest.TestCase):
    def test_exact_conversions(self):
        self.assertEqual(unit_conversion("°C", "°F"), (Fraction(9, 5), 0, Fraction(32)))
        self.assertEqual(unit_conversion("°F", "K"), (Fraction(5, 9), 0, Fraction(45967, 180)))
        cert = certificate([conversion("t_c", "t_k", 1, 273.15),
                            conversion("t_c", "t_f", "9/5", 32),
                            conversion("p_g", "p", 100000, 101325)])
        self.assertEqual(check([cert])[0].verdict, "consistent")

    def test_wrong_offset_is_refused(self):
        with self.assertRaises(UnitMismatch):
            certificate([conversion("t_c", "t_k", 1, 273)])
        cert = certificate([conversion("t_c", "t_k", 1, 273)], strict=False)
        self.assertIn("the units require", check([cert])[0].error)

    def test_celsius_is_not_a_factor(self):
        equation = {"lhs": "t_k", "terms": [{"coefficient": 1,
                                             "factors": [{"quantity": "t_c"}]}]}
        with self.assertRaises(UnitMismatch):
            certificate([], [equation])
        cert = certificate([], [equation], strict=False)
        self.assertIn("does not start at zero", check([cert])[0].error)

    def test_customary_units(self):
        self.assertEqual(unit_conversion("psi", "Pa")[0],
                         Fraction(44482216152605, 10**13) / Fraction(254, 10**4) ** 2)
        self.assertEqual(unit_conversion("knot", "km/h")[0], Fraction("1.852"))

    def test_catalogue_symbol_keeps_its_value(self):
        cert = certificate([conversion("t_c", "t_k", 1, 273.15)])
        cert["units"].append({"symbol": "ft", "value": 0.3, "unit": "m"})
        self.assertIn("another value", check([cert])[0].error)


if __name__ == "__main__":
    unittest.main()
