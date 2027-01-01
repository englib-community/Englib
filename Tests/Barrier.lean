/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Core.Dynamics.Barrier

/-!
# Tests: barrier certificates

`ẋ = -x` started with `|x| ≤ 1` never reaches `x ≥ 2`: `B = x² − 1`.
-/

namespace Englib.Tests.Barrier

open Englib.Cert

meta def accepts (s : String) : Bool := (verifyBarrierJson s).toOption.isSome

/-- The certificate, with the start of the unsafe set `x ≥ 2` and the rate left open. -/
meta def decay (u rate : String) : String :=
  s!"\{\"kind\":\"barrier\",\
  \"f\":[[\{\"c\":-1,\"e\":[1]}]],\
  \"B\":[\{\"c\":-1,\"e\":[0]},\{\"c\":1,\"e\":[2]}],\
  \"lambda\":{rate},\"epsilon\":1,\
  \"initial\":[\{\"g\":[[\{\"c\":1,\"e\":[0]},\{\"c\":-1,\"e\":[2]}]],\
    \"multipliers\":[\{\"z\":[[]],\"L\":[[1]],\"D\":[1]}],\"gram\":\{\"z\":[],\"L\":[],\"D\":[]}}],\
  \"unsafeSets\":[\{\"g\":[[\{\"c\":{u},\"e\":[0]},\{\"c\":1,\"e\":[1]}]],\
    \"multipliers\":[\{\"z\":[[]],\"L\":[[1]],\"D\":[4]}],\
    \"gram\":\{\"z\":[[],[1]],\"L\":[[1,0],[\"-1/3\",1]],\"D\":[6,\"1/3\"]}}],\
  \"decrease\":\{\"z\":[[1]],\"L\":[[1]],\"D\":[2]}}"

#guard accepts (decay "-2" "0")
-- An unsafe set that reaches into the initial one is refused.
#guard !accepts (decay "\"-1/2\"" "0")
#guard !accepts (decay "-2" "3")

end Englib.Tests.Barrier
