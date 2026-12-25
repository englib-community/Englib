/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Quantized.Defs
public import Englib.Core.NeuralNet.FloatGap.Defs

/-!
# The gap between a quantised network and its reference network: definitions

The definitions of `Englib.Core.NeuralNet.QuantGap` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (qabs upQ)

/-- A bound on the error of a rounding to an integer: `|R s − s| ≤ R.err` for every `s`
(`QRound.toInt_err`): `1/2` for the roundings to nearest, `1` for the directed ones (down, up,
toward zero, whose error is below `1`). -/
def QRound.err : QRound → Rat
  | .tiesToEven | .tiesUp | .tiesAway => 1 / 2
  | .floor | .ceil | .towardZero => 1

/-- The quantisation of the input: each rational input `v` becomes the integer
`clamp(lo, hi, z + R(v / s))`, with `s > 0` the scale, `z` the zero point and `[lo, hi]` the
range of the input type. -/
structure QInput where
  /-- The scale of the input (greater than 0). -/
  s : Rat
  /-- The zero point of the input. -/
  z : Rat
  /-- The least quantised input. -/
  lo : Rat
  /-- The greatest quantised input. -/
  hi : Rat
  deriving Repr, Inhabited

/-- The input quantised with the rounding `R`: `clamp(lo, hi, z + R(v / s))` componentwise. -/
def quantIn (R : QRound) (I : QInput) (x : List Rat) : List Rat :=
  x.map fun v => clamp I.lo I.hi (I.z + (R.toInt (v / I.s) : Rat))

/-- Integers dequantised with the scale `s` and zero point `z`: `s (q − z)` componentwise. -/
def deq (s z : Rat) (q : List Rat) : List Rat := q.map fun v => s * (v - z)

/-- How far `w` lies outside `[lo, hi]`, at most, for `w` in `[wl, wu]`: the saturation of a
clamp. -/
def satOut (lo hi wl wu : Rat) : Rat := max 0 (max (lo - wl) (wu - hi))

/-- The gaps of the quantised input: `|s (q − z) − v| ≤ s (R.err + saturation)` for every `v`
in `[l, u]`, the saturation in steps of the scale. -/
def inGap (R : QRound) (I : QInput) (l u : List Rat) : List Rat :=
  List.zipWith (fun a b => upQ (I.s * (R.err + satOut I.lo I.hi (I.z + a / I.s)
    (I.z + b / I.s)))) l u

/-- A layer of the quantised network with its reference: the quantised layer `Q` (integers, as
in `quantized-net-bounds`), the scale `sy` of its output (its dequantised output is
`sy (q − Q.zy)`) and the reference layer `ref` (rational weights). -/
structure QGLayer where
  /-- The quantised layer. -/
  Q : QLayer
  /-- The scale of its output (greater than 0). -/
  sy : Rat
  /-- The reference layer. -/
  ref : Layer
  deriving Repr, Inhabited

/-- The weights of a quantised row, dequantised: `sy m w_j / sx`. With them the dequantised
accumulator `sy m (b + Σ_j w_j (q_j − zx))` is `sy m b + Σ_j (sy m w_j / sx) · sx (q_j − zx)`. -/
def deqW (sx sy m : Rat) (w : List Rat) : List Rat := w.map fun v => sy * m * v / sx

/-- A bound on `|sy m (bq + Σ wq_j (q_j − zx)) − (wr · x + br)|`, the distance between the
requantised value of a row (before rounding, in the units of the reference) and the reference
pre-activation, when `x` lies in `[l, u]` and the dequantised input is within `e` of it: the
error of the dequantised weights and bias, over the box (exact), plus `Σ |ŵ_j| e_j`, the error
carried in from the inputs. -/
def preGap (sx sy m : Rat) (wq : List Rat) (bq : Rat) (wr : List Rat) (br : Rat)
    (l u e : List Rat) : Rat :=
  let wh := deqW sx sy m wq
  let c := sy * m * bq - br
  let d := subL wh wr
  max (qabs (c + dotLo d l u)) (qabs (c + dotHi d l u)) + absDot wh e

/-- The gap of a row of the last layer (no ReLU in the reference): `sy` times the rounding
error, plus the gap before rounding, plus `sy` times the saturation of the clamp over the range
of the reference value (in steps of `sy`), rounded up. -/
def lastRowGap (R : QRound) (sx : Rat) (G : QGLayer) (wq : List Rat) (bq m : Rat)
    (wr : List Rat) (br : Rat) (l u e : List Rat) : Rat :=
  let zl := dotLo wr l u + br
  let zh := dotHi wr l u + br
  upQ (G.sy * R.err + preGap sx G.sy m wq bq wr br l u e +
    G.sy * satOut G.Q.lo G.Q.hi (G.Q.zy + zl / G.sy) (G.Q.zy + zh / G.sy))

/-- The gap of a row of a hidden layer (ReLU in the reference, a clamp at the zero point in the
quantised network): the gap `g` before ReLU, in steps of `sy`, with the saturation at the top of
the clamp, then `min g (max 0 (h + g))` for a reference value at most `h` (ReLU removes the gap
of a row that stays below `0`), times `sy`, rounded up. -/
def hidRowGap (R : QRound) (sx : Rat) (G : QGLayer) (wq : List Rat) (bq m : Rat)
    (wr : List Rat) (br : Rat) (l u e : List Rat) : Rat :=
  let zh := dotHi wr l u + br
  let g := R.err + preGap sx G.sy m wq bq wr br l u e / G.sy +
    max 0 (G.Q.zy + zh / G.sy - G.Q.hi)
  upQ (G.sy * min g (max 0 (zh / G.sy + g)))

/-- The gaps of the rows, `f` applied to each row of the quantised layer (`wq`, `bq`, `m`) with
the matching row of the reference (`wr`, `br`). -/
def rowsGap (f : List Rat → Rat → Rat → List Rat → Rat → Rat) :
    List (List Rat) → List Rat → List Rat → List (List Rat) → List Rat → List Rat
  | wq :: WQ, bq :: BQ, m :: M, wr :: WR, br :: BR => f wq bq m wr br :: rowsGap f WQ BQ M WR BR
  | _, _, _, _, _ => []

/-- The rows match: as many weights, biases and multipliers in the quantised layer as rows and
biases in the reference, and each quantised row as long as its reference row. -/
def rowsMatch : List (List Rat) → List Rat → List Rat → List (List Rat) → List Rat → Bool
  | [], [], [], [], [] => true
  | wq :: WQ, _ :: BQ, _ :: M, wr :: WR, _ :: BR =>
    wq.length == wr.length && rowsMatch WQ BQ M WR BR
  | _, _, _, _, _ => false

/-- The conditions of a layer, given the scale `sx` and zero point `zp` of its input: both
scales greater than 0, its input zero point `zp`, the rows matching, the clamp ordered, and in a
hidden layer the clamp starting at the zero point of the output (a fused ReLU). -/
def qgLayerOk (sx zp : Rat) (G : QGLayer) (last : Bool) : Bool :=
  decide (0 < sx) && decide (0 < G.sy) && G.Q.zx == zp &&
    rowsMatch G.Q.W G.Q.b G.Q.m G.ref.W G.ref.b && decide (G.Q.lo ≤ G.Q.hi) &&
    (last || G.Q.lo == G.Q.zy)

/-- Propagation through the two networks together, from the box `[l, u]` of the reference
values and the gaps `e` of the dequantised values, which have scale `sx` and zero point `zp`:
whether every layer met its conditions, and the gaps of the outputs. -/
def qgGaps (R : QRound) : List QGLayer → Rat → Rat → List Rat → List Rat → List Rat →
    Bool × List Rat
  | [], _, _, _, _, e => (true, e)
  | [G], sx, zp, l, u, e =>
    (qgLayerOk sx zp G true, rowsGap (fun wq bq m wr br => lastRowGap R sx G wq bq m wr br l u e)
      G.Q.W G.Q.b G.Q.m G.ref.W G.ref.b)
  | G :: Gs, sx, zp, l, u, e =>
    let r := qgGaps R Gs G.sy G.Q.zy (relu (affLo G.ref l u)) (relu (affHi G.ref l u))
      (rowsGap (fun wq bq m wr br => hidRowGap R sx G wq bq m wr br l u e)
        G.Q.W G.Q.b G.Q.m G.ref.W G.ref.b)
    (qgLayerOk sx zp G false && r.1, r.2)

/-- The scale and zero point of the output of the network: those of its last layer (`s`, `z`
if it has none). -/
def qgOut : List QGLayer → Rat → Rat → Rat × Rat
  | [], s, z => (s, z)
  | G :: Gs, _, _ => qgOut Gs G.sy G.Q.zy

/-- The input quantisation is well formed: its scale greater than 0, its range ordered. -/
def qInputOk (I : QInput) : Bool := decide (0 < I.s) && decide (I.lo ≤ I.hi)

/-- The whole check on one cell `[l, u]`: the input quantisation well formed, every layer met
its conditions, and the gaps of the outputs at most `G`. -/
def qgCellOk (R : QRound) (I : QInput) (net : List QGLayer) (l u G : List Rat) : Bool :=
  let r := qgGaps R net I.s I.z l u (inGap R I l u)
  qInputOk I && r.1 && leAll r.2 G

/-- A bound on `|b| + Σ |w_j (x_j − zx)|` for every input with entries in `[lo, hi]`. -/
def rangeAcc (zx lo hi : Rat) (w : List Rat) (b : Rat) : Rat :=
  qabs b + (w.map fun v => max (qabs (v * (lo - zx))) (qabs (v * (hi - zx)))).sum

/-- No accumulator can leave `[−acc, acc]`: the rows of each layer, for every input with
entries in the range `[lo, hi]` of the previous layer's output (of the quantised input for the
first layer); and each clamp is ordered, so that the outputs of a layer lie in its range. -/
def accOk (acc : Rat) : Rat → Rat → List QLayer → Bool
  | _, _, [] => true
  | lo, hi, L :: Ls =>
    (L.W.zip L.b).all (fun r => decide (rangeAcc L.zx lo hi r.1 r.2 ≤ acc)) &&
      decide (L.lo ≤ L.hi) && accOk acc L.lo L.hi Ls

end NeuralNet

end Englib
