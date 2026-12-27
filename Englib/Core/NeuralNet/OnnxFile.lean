/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.OnnxFile.Defs
public import Englib.Core.NeuralNet.Onnx
public import Englib.Core.Float

/-!
# Reading an ONNX file

`OnnxFile.read` makes a network (`Englib.Core.NeuralNet.Onnx`) of the bytes of an ONNX file. It is a
definition, short enough to be read beside its two sources: the message types of
https://github.com/onnx/onnx/blob/main/onnx/onnx.proto, in the wire format of Protocol Buffers
(https://protobuf.dev/programming-guides/encoding/), and the operator specification,
https://onnx.ai/onnx/operators/.

**What is read.** Inference graphs of the standard domain, operator sets 7 to 28, whose operators
are functions of one tensor and constants, or the sum or difference of two tensors: `Gemm`,
`MatMul`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `Conv`, `BatchNormalization`, `MaxPool`, `AveragePool`,
`GlobalMaxPool`, `GlobalAveragePool`, `Relu`, `LeakyRelu`, `Sigmoid`, `Tanh`, `Softmax`, `Reshape`,
`Flatten`, `Squeeze`, `Unsqueeze`, `Transpose`, `Slice`, `Concat`, `Identity`, `Dropout`,
`Constant`. 
**What is refused.** Everything else, with the names of the operator and of the attribute: a field,
an operator, an attribute or a type that the reader does not know is never skipped, but for texts
that document the model and information for training. Also: data in other files, infinities and
NaNs, names given twice, tensors used before they are computed, bytes that are not a message. The
reader always ends: each step takes at least one byte.

**What is not in the file.** A first dimension without a value (the batch) is 1, unless a property
gives the shape. The network is that over the real numbers: the element type of the weights says how
they are stored, not how a runtime computes.

**Batch normalisation.** Its factor `scale / √(var + epsilon)` is no fraction in general: `invSqrt`
is within `2^(−64)` below `1 / √(var + epsilon)` (`invSqrt_close`).

## Main definitions

* `OnnxFile.read`, `OnnxFile.Net`: the reader and what it gives.
* `OnnxFile.step`: one node of the graph, operator by operator.

## Main statements

* `OnnxFile.floats_spec`: **the weights read have the exact values that their bytes encode**, by
  IEEE 754.
* `OnnxFile.leNat_eq`: the little-endian numbers.
* `OnnxFile.invSqrt_close`: the factor of a batch normalisation.

## Implementation notes

ONNX has no formal definition, so no theorem says that `read` is right. It was compared with ONNX
Runtime on thousands of random networks of these operators.

## References

* The Open Neural Network Exchange, https://onnx.ai.
* IEEE 754-2019, clause 3.4 (`Float.Binary.decode`).

## Tags

ONNX, Protocol Buffers, neural network, file format

## Summary

- Contents: a reader of ONNX files, from the bytes to a network
- Results: **the weights have the exact values of their bytes**; the factor of a batch normalisation
  is within `2^(−64)`
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace OnnxFile

open Finset

/-- **The number that some bytes encode**, the least significant first: `Σ_i byte_i 256^i`. -/
theorem leNat_eq (b : ByteArray) : ∀ (n off : ℕ),
    leNat b off n = ∑ i ∈ range n, byteAt b (off + i) * 256 ^ i
  | 0, off => by simp [leNat]
  | n + 1, off => by
    rw [leNat, leNat_eq b n (off + 1), sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, Nat.add_zero]
    rw [Nat.add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show off + 1 + i = off + (i + 1) by ring]; ring

lemma mapM_spec {α β : Type} {f : α → Option β} : ∀ (l : List α) (r : List β),
    l.mapM f = some r → r.length = l.length ∧
      ∀ j (h : j < l.length) (h' : j < r.length), f l[j] = some r[j]
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, s, hs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_spec l s hs
    refine ⟨by simp [h1], fun j hj hj' => ?_⟩
    rcases j with _ | j
    · simpa using hq
    · simpa using h2 j (by simpa using hj) (by simpa using hj')

/-- `partsValue` gives the value of `Float.Binary.decode`. -/
lemma decode_eq (B : Float.Binary) (bits : ℕ) :
    (B.decodeParts bits).map partsValue = B.decode bits := by
  unfold Float.Binary.decode
  congr 1
  funext ⟨neg, n, q⟩
  cases q with
  | ofNat k => cases neg <;> simp [partsValue, Float.pow2]
  | negSucc k => cases neg <;> simp [partsValue, Float.pow2, Rat.mkRat_eq_div, div_eq_mul_inv]

/-- **The weights read have the exact values that their bytes encode**: entry `k` is the value, in
the binary interchange format `B` (`Float.Binary.decode`, IEEE 754-2019, clause 3.4), of the `w`
bytes from `lo + k w` on, the least significant first. -/
theorem floats_spec {B : Float.Binary} {b : ByteArray} {lo w n : ℕ} {v : Array ℚ}
    (h : floats B b lo w n = some v) :
    v.size = n ∧ ∀ k < n, B.decode (leNat b (lo + k * w) w) = some (at0 v k) := by
  have h' : (Array.range n).toList.mapM (fun k => B.decode (leNat b (lo + k * w) w)) =
      some v.toList := by
    rw [← Array.toList_mapM]
    unfold floats at h
    simp only [decode_eq] at h
    rw [h]; rfl
  obtain ⟨h1, h2⟩ := mapM_spec _ _ h'
  simp only [Array.length_toList, Array.size_range] at h1
  refine ⟨h1, fun k hk => ?_⟩
  have := h2 k (by simpa using hk) (by simpa [h1] using hk)
  have hv : at0 v k = v[k]'(by omega) := by rw [at0_eq, dite_eq_left_of_eq_true]; simp [h1, hk]
  rw [hv]
  simpa using this

/-- **The factor of a batch normalisation**: `invSqrt d` is at most `1 / √d`, and less than
`2^(−64)` below it. -/
theorem invSqrt_close {d : ℚ} (hd : 0 < d) :
    ((invSqrt d : ℚ) : ℝ) ≤ 1 / √(d : ℝ) ∧
      1 / √(d : ℝ) < (invSqrt d : ℚ) + 1 / 2 ^ sqrtBits := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd'
  set q : ℚ := 2 ^ (2 * sqrtBits) / d with hq
  have hq0 : 0 < q := by positivity
  set N : ℕ := q.floor.toNat with hN
  have hfl : (N : ℤ) = ⌊q⌋ := by
    have h0 : 0 ≤ q.floor := Int.floor_nonneg.2 hq0.le
    exact Int.toNat_of_nonneg h0
  have h1 : (N : ℚ) ≤ q := by
    have := Int.floor_le q
    rw [← hfl] at this; exact_mod_cast this
  have h2 : q < (N : ℚ) + 1 := by
    have := Int.lt_floor_add_one q
    rw [← hfl] at this; exact_mod_cast this
  have e : ((q : ℚ) : ℝ) = (2 ^ sqrtBits * (1 / √(d : ℝ))) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hd'.le, hq]
    push_cast; ring
  have hp : (0 : ℝ) < 2 ^ sqrtBits := by positivity
  have hr : 0 ≤ 2 ^ sqrtBits * (1 / √(d : ℝ)) := by positivity
  have hval : ((invSqrt d : ℚ) : ℝ) = (Nat.sqrt N : ℝ) / 2 ^ sqrtBits := by
    simp only [invSqrt, ← hq, ← hN]; push_cast; rfl
  have g1 : (Nat.sqrt N : ℝ) ≤ 2 ^ sqrtBits * (1 / √(d : ℝ)) := by
    refine abs_le_of_sq_le_sq' ?_ hr |>.2
    rw [← e]
    have : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
    have h3 : ((Nat.sqrt N : ℕ) : ℚ) ^ 2 ≤ q := le_trans (by exact_mod_cast this) h1
    exact_mod_cast h3
  have g2 : 2 ^ sqrtBits * (1 / √(d : ℝ)) < (Nat.sqrt N : ℝ) + 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← e]
    have : N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have h3 : q < ((Nat.sqrt N : ℕ) + 1 : ℚ) ^ 2 := lt_of_lt_of_le h2 (by exact_mod_cast this)
    exact_mod_cast h3
  rw [hval]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hp]; linarith
  · rw [← add_div, lt_div_iff₀ hp]; linarith

end OnnxFile

end NeuralNet

end Englib
