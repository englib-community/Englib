/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.UnitCheck
public import Englib.Core.UnitCheck

/-!
# Units of measurement in equations: what a verified certificate means

The theorem about verified `unit-consistency` certificates, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedUnitConsistency.physical`, `Cert.VerifiedUnitConsistency.converts`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.UnitCheck

/-- **Every term of every equation computes its physical term.** For all numbers of the
quantities in their units, the code's term times the size of the left side's unit is the
physical term in coherent SI units, within the relative error allowed (exactly, with 0), and the
dimensions of the term and the left side agree. -/
theorem VerifiedUnitConsistency.physical (V : VerifiedUnitConsistency) {q : Equation}
    (hq : q ∈ V.eqs) {t : Term} (ht : t ∈ q.terms) (l : List (Factor × ℝ))
    (hl : l.map Prod.fst = t.factors) :
    (∀ i, (t.kd.add (sumDims t.factors)).getD i 0 = q.d.getD i 0) ∧
    |t.coef.val * (l.map fun fx => fx.2 ^ fx.1.p).prod * q.s.val -
        t.k.val * (l.map fun fx => (fx.2 * fx.1.s.val) ^ fx.1.p).prod| ≤
      (t.tol : ℝ) * |t.k.val * (l.map fun fx => (fx.2 * fx.1.s.val) ^ fx.1.p).prod| := by
  have h := List.all_eq_true.1 V.ok q hq
  simp only [Equation.ok, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  exact Term.physical (h.2 t ht) h.1 l hl

/-- **Every conversion gives the same physical value**: for every number `x` of the quantity
converted from, the code's number read in its unit is `x` read in its own, within the relative
error allowed (exactly, with 0). -/
theorem VerifiedUnitConsistency.converts (V : VerifiedUnitConsistency) {c : Conversion}
    (hc : c ∈ V.convs) (x : ℝ) :
    (∀ i, c.df.getD i 0 = c.dt.getD i 0) ∧
    |(c.coef.val * x + c.offset) * c.st.val + c.ot - (x * c.sf.val + c.of)| ≤
      (c.tol : ℝ) * (|x * c.sf.val| + |(c.of : ℝ) - c.ot|) :=
  Conversion.physical (List.all_eq_true.1 V.convOk c hc) x

end Englib.Cert
