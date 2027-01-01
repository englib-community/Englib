/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Barrier
public import Englib.Core.Dynamics.Barrier

/-!
# Barrier certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBarrier.safe`: in continuous time.
* `Cert.VerifiedBarrier.safe_step`: in discrete time.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.MvPoly Englib.Barrier

namespace Englib.Cert

/-- A motion `ẋ(t) = f(x(t))` on `[0, T]` that starts in an initial set is in no unsafe set at
any time of `[0, T]`. -/
theorem VerifiedBarrier.safe (W : VerifiedBarrier) (hW : W.discrete = false)
    {x : ℝ → Fin W.n → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    {I : Region} (hI : I ∈ W.cert.initial) (h0 : I.Mem (env (x 0)))
    {U : Region} (hU : U ∈ W.cert.unsafeSets) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ¬ U.Mem (env (x t)) :=
  (Barrier.Cert.valid_of_ok (hW ▸ W.valid)).safe hx hI h0 hU ht

/-- A motion `x[k+1] = f(x[k])` that starts in an initial set is in no unsafe set at any step. -/
theorem VerifiedBarrier.safe_step (W : VerifiedBarrier) (hW : W.discrete = true)
    {x : ℕ → Fin W.n → ℝ} (hx : ∀ k, x (k + 1) = fun j => ev (W.f j) (env (x k)))
    {I : Region} (hI : I ∈ W.cert.initial) (h0 : I.Mem (env (x 0)))
    {U : Region} (hU : U ∈ W.cert.unsafeSets) (k : ℕ) : ¬ U.Mem (env (x k)) :=
  (Barrier.Cert.valid_of_ok (hW ▸ W.valid)).safe_step hx hI h0 hU k

end Englib.Cert
