/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Defs
public import Englib.Core.Float.Defs

/-!
# Quantised networks in integer arithmetic: definitions

The definitions of `Englib.Core.NeuralNet.Quantized` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- How a requantised value is rounded to an integer: to nearest with ties to even, up
(`⌊s + 1/2⌋`) or away from zero; or down (`⌊s⌋`, an arithmetic shift right), up (`⌈s⌉`) or
toward zero. A runtime states its own; the certificate names it. -/
inductive QRound where
  /-- To nearest, ties to even. -/
  | tiesToEven
  /-- To nearest, ties up: `⌊s + 1/2⌋`. -/
  | tiesUp
  /-- To nearest, ties away from zero. -/
  | tiesAway
  /-- Down: `⌊s⌋`. -/
  | floor
  /-- Up: `⌈s⌉`. -/
  | ceil
  /-- Toward zero. -/
  | towardZero
  deriving Repr, Inhabited, DecidableEq

/-- The rounding of a name: `"tiesToEven"`, `"tiesUp"`, `"tiesAway"`, `"floor"`, `"ceil"` or
`"towardZero"`. -/
def QRound.ofName : String → Option QRound
  | "tiesToEven" => some .tiesToEven
  | "tiesUp" => some .tiesUp
  | "tiesAway" => some .tiesAway
  | "floor" => some .floor
  | "ceil" => some .ceil
  | "towardZero" => some .towardZero
  | _ => none

/-- `s` rounded to an integer. -/
def QRound.toInt : QRound → Rat → Int
  | .tiesToEven, s => Float.rne s
  | .tiesUp, s => (s + 1 / 2).floor
  | .tiesAway, s => if s < 0 then -(-s + 1 / 2).floor else (s + 1 / 2).floor
  | .floor, s => s.floor
  | .ceil, s => -(-s).floor
  | .towardZero, s => if s < 0 then -(-s).floor else s.floor

/-- A quantised layer, in integer arithmetic: output `i` is
`clamp(lo, hi, zy + R(m_i · (b_i + Σ_j W_ij (x_j − zx))))`. `W` and `b` are the integers the
network stores; `zx` and `zy` the zero points of the input and of the output; `m_i > 0` the
multiplier of row `i` (exact: a runtime's fixed-point multiplier `M₀ / 2^shift`), `R` its
rounding; `lo`, `hi` the range of the output type (`zy` as `lo` fuses a ReLU). The products and
sums are exact as long as the accumulator does not overflow. -/
structure QLayer where
  /-- The weights, one row per output (integers in a deployed network). -/
  W : List (List Rat)
  /-- The biases, in the accumulator's scale. -/
  b : List Rat
  /-- The zero point of the input. -/
  zx : Rat
  /-- The multiplier of each row (requantisation scale). -/
  m : List Rat
  /-- The zero point of the output. -/
  zy : Rat
  /-- The least output (the clamp). -/
  lo : Rat
  /-- The greatest output (the clamp). -/
  hi : Rat
  deriving Repr, Inhabited

/-- `x` clamped to `[lo, hi]` (`lo ≤ hi`). -/
def clamp (lo hi x : Rat) : Rat := max lo (min hi x)

/-- The input shifted by its zero point: `x_j − zx`. -/
def shift (z : Rat) (x : List Rat) : List Rat := x.map (· - z)

/-- One output of a quantised layer: the row `w`, bias `b`, multiplier `m`. -/
def qOut (R : QRound) (L : QLayer) (w : List Rat) (b m : Rat) (x : List Rat) : Rat :=
  clamp L.lo L.hi (L.zy + (R.toInt (m * (b + dot w (shift L.zx x))) : Rat))

/-- The outputs of a quantised layer. -/
def qLayer (R : QRound) (L : QLayer) (x : List Rat) : List Rat :=
  List.zipWith (fun (r : List Rat × Rat) m => qOut R L r.1 r.2 m x) (L.W.zip L.b) L.m

/-- The output of a quantised network: its layers in turn (no activation between them but the
clamps). -/
def qEval (R : QRound) : List QLayer → List Rat → List Rat
  | [], x => x
  | L :: Ls, x => qEval R Ls (qLayer R L x)

/-- A bound on `|b| + Σ |w_j (x_j − zx)|` over the box: every partial sum of the accumulator, in
any order, is at most this in magnitude. -/
def accAbs (z : Rat) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  Float.qabs b + ((w.zip (l.zip u)).map fun p =>
    max (Float.qabs (p.1 * (p.2.1 - z))) (Float.qabs (p.1 * (p.2.2 - z)))).sum

/-- The conditions of a row: its multiplier at least 0, the clamp ordered, and the accumulator
within `acc` in magnitude. -/
def qRowOk (acc : Rat) (L : QLayer) (w : List Rat) (b m : Rat) (l u : List Rat) : Bool :=
  decide (0 ≤ m) && decide (L.lo ≤ L.hi) && decide (accAbs L.zx w b l u ≤ acc)

/-- The least output of a row over the box. -/
def qLo (R : QRound) (L : QLayer) (w : List Rat) (b m : Rat) (l u : List Rat) : Rat :=
  clamp L.lo L.hi (L.zy + (R.toInt (m * (b + dotLo w (shift L.zx l) (shift L.zx u))) : Rat))

/-- The greatest output of a row over the box. -/
def qHi (R : QRound) (L : QLayer) (w : List Rat) (b m : Rat) (l u : List Rat) : Rat :=
  clamp L.lo L.hi (L.zy + (R.toInt (m * (b + dotHi w (shift L.zx l) (shift L.zx u))) : Rat))

/-- Every row of a layer meets `qRowOk`, and the layer has one multiplier per row. -/
def qLayerOk (acc : Rat) (L : QLayer) (l u : List Rat) : Bool :=
  L.m.length == L.W.length && L.b.length == L.W.length &&
    ((L.W.zip L.b).zip L.m).all fun r => qRowOk acc L r.1.1 r.1.2 r.2 l u

/-- Least outputs of a layer over the box. -/
def qLayerLo (R : QRound) (L : QLayer) (l u : List Rat) : List Rat :=
  List.zipWith (fun (r : List Rat × Rat) m => qLo R L r.1 r.2 m l u) (L.W.zip L.b) L.m

/-- Greatest outputs of a layer over the box. -/
def qLayerHi (R : QRound) (L : QLayer) (l u : List Rat) : List Rat :=
  List.zipWith (fun (r : List Rat × Rat) m => qHi R L r.1 r.2 m l u) (L.W.zip L.b) L.m

/-- Interval propagation through the quantised network: whether every layer met its
conditions, and least and greatest outputs. -/
def qBounds (R : QRound) (acc : Rat) : List QLayer → List Rat → List Rat →
    Bool × List Rat × List Rat
  | [], l, u => (true, l, u)
  | L :: Ls, l, u =>
    let r := qBounds R acc Ls (qLayerLo R L l u) (qLayerHi R L l u)
    (qLayerOk acc L l u && r.1, r.2)

end NeuralNet

end Englib
