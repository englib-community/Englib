- **Contact with dry friction** (`friction-contact`, `Mechanical.Contact.Friction`): rigid bodies that
  touch on flat patches, in the plane and in space, with the exact round friction cone. A certificate
  proves that contact forces can balance every load in a polytope, for every friction coefficient at
  least the one given; or, by a virtual motion, that no contact forces can (verdict `cannot-balance`,
  bad news); or force closure of a grasp. The page says what statics of rigid bodies does not decide.
- Python: `friction_contact_certificate`, `force_closure_certificate` and `friction_limits`, which brackets
  the least friction or the largest load. Examples: a ladder, a screw, a block between walls, a milling
  fixture, a robot hand, a stone arch.
