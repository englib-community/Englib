/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init.Data.ByteArray

/-!
# SHA-256 of a certificate file

The checker's report (`englib-check --report`) names the certificate it checked by the SHA-256
digest of the file's bytes, so a signed record can tie a verdict to one exact file. The
function follows FIPS 180-4 (Secure Hash Standard, NIST, August 2015, sections 4.1.2, 4.2.2,
5.1.1, 5.3.3 and 6.2); `Tests/CheckerReport.lean` compares it with the standard's test messages.

This is an identifier, not part of any proof: no theorem depends on it, and a wrong digest
could only make a report name the wrong file, never make a certificate pass.

## Tags

SHA-256, digest, report
-/

@[expose] public section

namespace Englib.Cert.Sha256

/-- The 64 round constants `K` of FIPS 180-4, section 4.2.2 (the first 32 bits of the
fractional parts of the cube roots of the first 64 primes). -/
def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value `H(0)` of FIPS 180-4, section 5.3.3 (the first 32 bits of the
fractional parts of the square roots of the first 8 primes). -/
def initialHash : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Bytes in one message block (512 bits). -/
def blockBytes : Nat := 64

/-- Bytes that hold the message length at the end of the padding (64 bits). -/
def lengthBytes : Nat := 8

/-- Rotate a 32-bit word right by `n` bits (`ROTR`, section 3.2). -/
def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message padded as in section 5.1.1: a 1 bit, zeros, then the length in bits as a
64-bit big-endian number, so that the total length is a multiple of 64 bytes. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let zeros := (blockBytes + blockBytes - (len + 1 + lengthBytes) % blockBytes) % blockBytes
  let mut out := msg.push 0x80
  for _ in [0:zeros] do
    out := out.push 0
  let bits := len * 8
  for i in [0:lengthBytes] do
    out := out.push (bits >>> (8 * (lengthBytes - 1 - i))).toUInt8
  return out

/-- The big-endian 32-bit word at byte `i` of `b`. -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 <<< 24 ||| (b.get! (i + 1)).toUInt32 <<< 16 |||
    (b.get! (i + 2)).toUInt32 <<< 8 ||| (b.get! (i + 3)).toUInt32

/-- One step of the hash computation (section 6.2.2): process the block that starts at byte
`start` of the padded message and add the result to the hash value `h`. -/
def compress (h : Array UInt32) (b : ByteArray) (start : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for t in [0:16] do
    w := w.push (word b (start + 4 * t))
  for t in [16:64] do
    let x := w[t - 15]!
    let y := w[t - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut a := h[0]!
  let mut bb := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in [0:64] do
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      roundConstants[t]! + w[t]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c))
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := bb
    bb := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + bb, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + hh]

/-- The eight 32-bit words of the SHA-256 digest of `msg`. -/
def digestWords (msg : ByteArray) : Array UInt32 := Id.run do
  let b := pad msg
  let mut h := initialHash
  for k in [0:b.size / blockBytes] do
    h := compress h b (k * blockBytes)
  return h

/-- A 32-bit word as 8 lower-case hexadecimal digits. -/
def hexWord (x : UInt32) : String :=
  String.ofList <| (List.range 8).map fun i =>
    Nat.digitChar ((x >>> (4 * (7 - i).toUInt32)) &&& 0xf).toNat

/-- The SHA-256 digest of `msg` in the usual form: 64 lower-case hexadecimal digits. -/
def hex (msg : ByteArray) : String :=
  String.join ((digestWords msg).toList.map hexWord)

end Englib.Cert.Sha256
