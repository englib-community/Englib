/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Experiment.Covering.Meaning

/-!
# Tests: `covering-array`

A published plan with a constraint (NIST SP 800-142, figure 8), which lacks two pairs as printed;
plans with a test left out, compared with a plain search; impossible combinations in one and in two
steps; the lower bound; malformed certificates. Checked when `Tests` is built.
-/

open Englib Covering

namespace Englib.Tests.Covering

/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyCoveringJson s with | .ok _ => "" | .error e => e
def passes (s : String) : Bool := why s == ""
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1

/- The plan of figure 8: Internet Explorer runs on XP only. -/
def nistTests : List String := ["XP IE IPv4 Intel MySQL", "XP Firefox IPv6 AMD Sybase",
  "XP IE IPv6 Intel Oracle", "OSX Firefox IPv4 AMD MySQL", "OSX Firefox IPv4 Intel Sybase",
  "OSX Firefox IPv6 AMD Oracle", "RHL Firefox IPv6 Intel MySQL", "RHL Firefox IPv4 Intel Oracle",
  "XP IE IPv4 AMD Sybase"]
def quote (s : String) : String := "\"" ++ s ++ "\""
def nist (tests : List String) (more : String := "") : String :=
  let f (n ls : String) := "{\"name\":" ++ quote n ++ ",\"levels\":[" ++
    ",".intercalate ((ls.splitOn " ").map quote) ++ "]}"
  "{\"kind\":\"covering-array\",\"strength\":2,\"factors\":[" ++ ",".intercalate [
    f "OS" "XP OSX RHL", f "Browser" "IE Firefox", f "Protocol" "IPv4 IPv6", f "CPU" "Intel AMD",
    f "DBMS" "MySQL Sybase Oracle"] ++ "],\"forbidden\":[{\"OS\":\"OSX\",\"Browser\":\"IE\"}," ++
  "{\"OS\":\"RHL\",\"Browser\":\"IE\"}],\"tests\":[" ++ ",".intercalate (tests.map fun t =>
    "[" ++ ",".intercalate ((t.splitOn " ").map quote) ++ "]") ++ "]" ++ more ++ "}"
def nine : String := ",\"atLeast\":{\"factors\":[\"OS\",\"DBMS\"],\"tests\":9}"
/- As printed, the figure misses two pairs: its tests of RHL, 7 and 8, are both on Intel, and
neither has Sybase. -/
#guard why (nist nistTests) == "2 of 57 combinations of 2 levels are in no test, not shown \
  impossible and not listed: OS = RHL, CPU = AMD; OS = RHL, DBMS = Sybase"
/- One more test completes it. (Nine are not enough: XP needs one test with Firefox and three with
Internet Explorer, one for each database, and the two others three each.) -/
def nistRight : List String := nistTests ++ ["RHL Firefox IPv4 AMD Sybase"]
#guard passes (nist nistRight nine)
#guard mentions (nist nistRight (nine.replace "9}" "10}")) "only 9 different combinations"
#guard mentions (nist (nistRight.set 8 "OSX IE IPv4 AMD Sybase")) "tests[8]: it has the forbidden"
#guard passes (nist nistTests ",\"notCovered\":[{\"OS\":\"RHL\",\"CPU\":\"AMD\"},\
  {\"OS\":\"RHL\",\"DBMS\":\"Sybase\"}]")
#guard mentions (nist nistTests ",\"notCovered\":[{\"OS\":\"RHL\",\"CPU\":\"AMD\"}]") "1 of 57"
#guard mentions (nist (nistRight.set 0 "XP IE IPv4 Intel")) "expected 5 levels, got 4"
#guard mentions (nist (nistRight.set 0 "XP IE IPv5 Intel MySQL"))
  "\"IPv5\" is not a level of Protocol"
#guard mentions (nist nistRight ",\"atLeast\":{\"factors\":[\"OS\"],\"tests\":3}")
  "2 different factors"
#guard mentions (nist nistRight ",\"impossible\":[{\"combination\":{},\"because\":\"OS\"}]") "empty"
#guard mentions (nist nistRight ",\"notCovered\":[{\"RAM\":\"big\"}]") "unknown factor"
#guard mentions ((nist nistRight).replace "\"strength\":2" "\"strength\":6") "from 1 to the number"
#guard mentions ((nist nistRight).replace "\"strength\":2" "\"strength\":3")
  "of 3 levels are in no test"
#guard passes ((nist nistRight).replace "\"strength\":2" "\"strength\":1")

/-! ### The scan against a plain search -/

/-- All tests of factors with these numbers of levels. -/
def allTests : List Nat → List (List Nat)
  | [] => [[]]
  | v :: r => (List.range v).flatMap fun a => (allTests r).map (a :: ·)
/-- The sets of `t` of the factors `l`. -/
def sets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | t + 1, j :: r => (sets t r).map (j :: ·) ++ sets (t + 1) r
/-- How many combinations of `t` levels some permitted test has and no test of the plan has. -/
def plainMissing (P : Problem) : Nat :=
  let ok := ((allTests P.levels.toList).map (·.toArray)).filter (permitted P.levels P.forbidden)
  ((sets P.strength (List.range P.levels.size)).map fun S =>
    let have_ := P.tests.map (project S)
    ((distinct (ok.map (project S))).filter fun p => !have_.contains p).length).sum
/-- Some tests of 4 factors with 2, 3, 2 and 4 levels, from a simple random sequence. -/
def some4 (seed n : Nat) : List (Array Nat) :=
  ((List.range n).foldl (fun (s, l) _ =>
    let s := (s * 1103515245 + 12345) % 2147483648
    let q := s / 65536
    (s, #[q % 2, q / 2 % 3, q / 6 % 2, q / 12 % 4] :: l)) (seed, [])).2
def small (seed n t : Nat) (forbidden : List Combo := []) : Problem where
  levels := #[2, 3, 2, 4]
  tests := (some4 seed n).filter (permitted #[2, 3, 2, 4] forbidden)
  strength := t
  forbidden
  impossible := []
  notCovered := []
  atLeast := none
#guard (List.range 40).all fun s => (List.range 4).all fun t =>
  (small s (s % 30) (t + 1)).tally.missing == plainMissing (small s (s % 30) (t + 1))
#guard (small 1 200 2).tally.missing == 0 && (small 1 5 2).tally.missing > 0
/- Forbidden pairs: what the plain search calls impossible is what the scan excuses. -/
#guard (List.range 40).all fun s =>
  let P := small s (s + 10) 2 [[(0, 0), (1, 1)], [(2, 1), (3, 3)]]
  P.tally.missing == plainMissing P && P.checkRest

/- Impossible combinations: (0,0) needs (1,0) or (1,1); both exclude (2,1), the second one through
the factor 3. So (0,0) with (2,1) is impossible, in two steps. -/
def forb : List Combo := [[(0, 0), (1, 2)], [(1, 0), (2, 1)], [(1, 1), (2, 1), (3, 0)],
  [(1, 1), (3, 1)], [(1, 1), (3, 2)], [(1, 1), (3, 3)]]
def two : Problem := { small 3 300 2 forb with
  impossible := [([(1, 1), (2, 1)], 3), ([(0, 0), (2, 1)], 1)] }
#guard two.checkRest && two.tally.missing == 0 && two.tally.impossible == 7
#guard !{ two with impossible := two.impossible.reverse }.checkRest
#guard { two with impossible := two.impossible.take 1 }.tally.missing == 1
#guard { two with impossible := [], notCovered := [[(2, 1)]] }.tally.missing == 0
#guard !{ two with impossible := [([(1, 1)], 9)] }.checkRest

/- The number of combinations: 57 above; products of three of 2, 3, 2, 4. -/
#guard comboCounts 2 [3, 2, 2, 2, 3] == [1, 12, 57]
#guard comboCounts 3 [2, 3, 2, 4] == [1, 11, 44, 76]

/-! ### The theorem -/

/-- Every pair of levels of `two` is in a test or impossible. -/
example (h : two.checkRest = true) (hm : two.tally.missing = 0) :
    IsComplete two.levels two.forbidden 2 two.tests :=
  Problem.isComplete h hm rfl

end Englib.Tests.Covering
