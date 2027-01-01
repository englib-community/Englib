/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Core.Signal.Requirement

/-!
# Tests: requirements with times

"Whenever stop is pressed, the speed is at most 0.1 within 2 s."
-/

namespace Englib.Tests.SignalRequirement

open Englib.Cert

/-- The verdict: holds, violated, or refused. -/
meta def verdict (s : String) : Option Bool :=
  (verifySignalRequirementJson s).toOption.map (·.holds)

/-- The stop requirement over `[0, to]`, with the speeds at the four samples. -/
meta def stop (upTo speeds : String) : String :=
  s!"\{\"kind\":\"signal-requirement\",\"times\":[0,1,2,3],\
  \"signals\":[\{\"name\":\"stop\",\"values\":[0,1,1,1]},\
  \{\"name\":\"speed\",\"values\":[{speeds}]}],\
  \"requirement\":\{\"op\":\"always\",\"from\":0,\"to\":{upTo},\"of\":\
  \{\"op\":\"implies\",\"if\":\{\"op\":\"atLeast\",\"signal\":\"stop\",\"value\":1},\
  \"then\":\{\"op\":\"eventually\",\"from\":0,\"to\":2,\"of\":\
  \{\"op\":\"atMost\",\"signal\":\"speed\",\"value\":\"1/10\"}}}}}"

#guard verdict (stop "1" "2,2,0,0") = some true
#guard verdict (stop "1" "2,2,2,2") = some false
-- The record ends before the window does.
#guard verdict (stop "5" "2,2,0,0") = none

/-- The valve is open only if a command was seen at most 1 s before. -/
meta def valve (command : String) : String :=
  s!"\{\"kind\":\"signal-requirement\",\"times\":[0,1,2,3],\
  \"signals\":[\{\"name\":\"command\",\"values\":[{command}]},\
  \{\"name\":\"valve\",\"values\":[0,1,1,0]}],\
  \"requirement\":\{\"op\":\"always\",\"from\":0,\"to\":3,\"of\":\
  \{\"op\":\"implies\",\"if\":\{\"op\":\"atLeast\",\"signal\":\"valve\",\"value\":1},\
  \"then\":\{\"op\":\"once\",\"from\":0,\"to\":1,\"of\":\
  \{\"op\":\"atLeast\",\"signal\":\"command\",\"value\":1}}}}}"

#guard verdict (valve "1,1,0,0") = some true
-- At 2 s the command is 2 s old.
#guard verdict (valve "1,0,0,0") = some false

end Englib.Tests.SignalRequirement
