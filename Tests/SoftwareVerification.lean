/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: software verification evidence

Trace matrices and MC/DC coverage. Checked when `Tests` is built: `#guard` fails the build if its
Boolean is `false`.
-/

open Englib

private def traceBase (links extra : String) : String :=
  "{\"kind\":\"trace-matrix\",\"levels\":[\"req\",\"test\"],\"items\":[" ++
  "{\"id\":\"R1\",\"level\":\"req\"},{\"id\":\"R2\",\"level\":\"req\"}," ++
  "{\"id\":\"T1\",\"level\":\"test\"}" ++ extra ++ "],\"links\":[" ++ links ++ "]}"

-- Every requirement has a test and every test a requirement.
#guard (match Cert.verifyTraceJson (traceBase
  "{\"from\":\"R1\",\"to\":\"T1\"},{\"from\":\"R2\",\"to\":\"T1\"}" "") with
  | .ok _ => true
  | .error _ => false)

-- R2 has no test: refused, naming it.
#guard (match Cert.verifyTraceJson (traceBase "{\"from\":\"R1\",\"to\":\"T1\"}" "") with
  | .error e => (e.splitOn "\"R2\" (req) is not traced down").length == 2
  | .ok _ => false)

-- A test no requirement asks for is refused, unless the certificate marks it derived.
#guard (match Cert.verifyTraceJson (traceBase
  "{\"from\":\"R1\",\"to\":\"T1\"},{\"from\":\"R2\",\"to\":\"T1\"}"
  ",{\"id\":\"T2\",\"level\":\"test\"}") with
  | .error e => (e.splitOn "\"T2\" (test) has no parent").length == 2
  | .ok _ => false)

private def mcdcCert (pairs : String) : String :=
  "{\"kind\":\"mcdc-coverage\",\"conditions\":[\"A\",\"B\"]," ++
  "\"decision\":{\"and\":[\"A\",\"B\"]}," ++
  "\"tests\":[{\"A\":true,\"B\":true},{\"A\":false,\"B\":true},{\"A\":true,\"B\":false}]," ++
  "\"pairs\":" ++ pairs ++ "}"

-- A and B: three tests give each condition a pair.
#guard (match Cert.verifyMcDcJson (mcdcCert "{\"A\":[0,1],\"B\":[0,2]}") with
  | .ok _ => true
  | .error _ => false)

-- Tests 1 and 2 differ in both conditions: not a pair for A.
#guard (match Cert.verifyMcDcJson (mcdcCert "{\"A\":[1,2],\"B\":[0,2]}") with
  | .error e => (e.splitOn "\"A\": tests 1 and 2 also differ in \"B\"").length == 2
  | .ok _ => false)
