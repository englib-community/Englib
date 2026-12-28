/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: The checker's report

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## The checker's report -/

/- SHA-256 of the test messages of FIPS 180-4 (the empty message, "abc", the 448-bit
message) and of 1000 letters `a`, compared with Python's `hashlib`. -/
#guard Englib.Cert.Sha256.hex "".toUTF8 =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Englib.Cert.Sha256.hex "abc".toUTF8 =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Englib.Cert.Sha256.hex
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard Englib.Cert.Sha256.hex (String.ofList (List.replicate 1000 'a')).toUTF8 =
  "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

/- Every function and type the report names exists, and each function returns the type the
report names (so the report cites the right theorems). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (kind, f, ty) in Englib.Cert.kindGuarantees do
    let some c := env.find? f.toName | throwError "{kind}: no function {f}"
    for g in ty.splitOn " ⊕ " do
      unless env.contains g.toName do throwError "{kind}: no type {g}"
      unless c.type.getUsedConstants.contains g.toName do
        throwError "{kind}: {f} does not return {g}"

/-! ## Bad news: a certificate that is right and proves that something is wrong -/

open Englib.Run Englib.Cert Englib.Cert.Driver in
#guard newsOf [("verdict", "mechanism")] == some "the structure cannot carry some load" &&
  newsOf [("verdict", "stable")] == none && newsOf [("nodes", (3 : Nat))] == none &&
  newsOf [("verdict", "npv"), ("badNews", "it loses money")] == some "it loses money"

/- A kind can say it for one case of a verdict that is good news in the others. -/
open Englib.Cert Englib.Cert.Driver in
#guard Verdict.news { name := "proved", bad := some "why" } = some "why" &&
  Verdict.news "proved" = none && (Verdict.news "ALARM").isSome

/-! ## Custom builds of the checker -/

open Englib.Cert Englib.Cert.Driver in
/-- A build with one kind, for the tests below. -/
def oneKind : List (List KindEntry) := only ["beam"] allKinds

open Englib.Cert Englib.Cert.Driver in
#guard kindNames oneKind = ["beam"]

/- The full checker has exactly the kinds of the schemas, each once. -/
open Englib.Cert Englib.Cert.Driver in
#guard (kindNames allKinds).mergeSort = knownFields.map (·.1) && (kindNames allKinds).Nodup

/- A kind left out of a custom build is told from a misspelt one, and from the build's own. -/
open Englib.Cert Englib.Cert.Driver in
#guard (notInBuild oneKind true "pump").isSome && (notInBuild oneKind true "beam").isNone &&
  (notInBuild oneKind true "baem").isNone && (notInBuild oneKind false "pump").isNone

/- The summary loses the brackets around the whole text, and keeps those that belong to it. -/
open Englib.Cert.Driver in
#guard bareText "  (3 nodes)" = "3 nodes" && bareText " (span (m) is 6)" = "span (m) is 6" &&
  bareText "  (two (or three))" = "two (or three)" &&
  bareText " (f in [2, 3) Hz; g in (3, 4])" = "f in [2, 3) Hz; g in (3, 4]" &&
  bareText ": not proved (yet)" = "not proved (yet)" && bareText " (a) and (b)" = "(a) and (b)"
