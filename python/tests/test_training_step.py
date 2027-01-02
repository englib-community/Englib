import unittest

from englib_cert import check, training_step_certificate


def certificate(**changes):
    """One neuron ``y = w x + b`` at (1, 0), the example (2 → 0), rate 1/10."""
    fields = {"layers": [([[1]], [0])], "inputs": [[2]], "targets": [[0]], "rate": "1/10",
              "new_layers": [([["3/5"]], ["-1/5"])], "tolerance": 0}
    fields.update(changes)
    return training_step_certificate(**fields)


def result(cert):
    return check([cert])[0]


class TrainingStepTest(unittest.TestCase):
    def test_exact_step(self):
        self.assertEqual(result(certificate()).verdict, "step-verified")

    def test_wrong_weight_is_refused(self):
        refused = result(certificate(new_layers=[([["7/10"]], ["-1/5"])]))
        self.assertIn("neuron 0 of layer 0", refused.error)
        self.assertTrue(result(certificate(new_layers=[([["7/10"]], ["-1/5"])],
                                           tolerance="1/10")).ok)

    def test_momentum_and_decay(self):
        # v' = v/2 + g + w/10 with g = (4, 2)
        cert = certificate(momentum="1/2", weight_decay="1/10", velocity=[([[2]], [2])],
                           new_velocity=[([["51/10"]], [3])],
                           new_layers=[([["49/100"]], ["-3/10"])])
        self.assertTrue(result(cert).ok)
        cert["newVelocity"][0]["bias"] = [2]
        self.assertIn("newVelocity", result(cert).error)

    def test_hidden_layer(self):
        # h = max(0, x), y = 2 h: at x = 1, y = 2, gradient (output layer) 2 and 2, hidden 4 and 4
        cert = certificate(layers=[([[1]], [0]), ([[2]], [0])], inputs=[[1]],
                           new_layers=[([["3/5"]], ["-2/5"]), ([["9/5"]], ["-1/5"])])
        self.assertTrue(result(cert).ok)

    def test_shapes(self):
        for bad in ({"inputs": [[1, 2]]}, {"targets": [[0, 0]]}, {"inputs": [], "targets": []},
                    {"new_layers": [([[1, 1]], [0])]}):
            self.assertFalse(result(certificate(**bad)).ok, bad)


if __name__ == "__main__":
    unittest.main()
