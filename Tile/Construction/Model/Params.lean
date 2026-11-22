/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.Scale
public import Tile.Construction.Probe.RowFrame

@[expose] public section


/-!
# R5 design parameters and the probe-chain width coupling

Only the target size and the two fixed-point widths are stored. Length,
radius, pitch, height and stage indices are definitions, so a caller cannot
choose a second inconsistent value for one of these quantities.

The Python `chain_plan(n,m)` uses `n+1` stations and `m` seal periods;
the Lean `Tile.Construction.Chain.Chain.full n m` uses `n+2` stations and `m+1` periods.
Thus the Lean index is `L-2`, while the Python index is `L-1`. This is also
confirmed by R5 §6.7: the insertion station is `L-probeCols`, equal to
`chainN-M`. See `gen_round5_q6ser_lean.py`'s `CHAIN_INST` and `chain_plan`.

The digit order is that of `Tile.Construction.Probe.Word.val` and `probe6_runtime.q6`, called by
`design-round5/probe_endpoint.py`: least significant first, padded to `wh`.
The concrete instance below is the formal R5 design at target size one,
not the 565-bit local fixture. These are pure parameter and word identities;
no seed, entry cut, production history or spatial join is asserted here.
-/

set_option autoImplicit false

namespace Tile.Construction.Model

/-- A target size and self-consistent stored-counter/radius-counter widths.
All geometric quantities are derived from the checked `Tile.Construction.Model.Scale`
definitions. -/
structure _root_.Tile.Construction.Model.Params where
  targetN : ℕ
  w : ℕ
  wh : ℕ
  widths_ok : Tile.Construction.Model.Scale.widthStep targetN (w, wh) = (w, wh)

end Tile.Construction.Model
namespace Tile.Construction.Model.Params

open Tile.Construction.Probe.Word

/-- Select the least fixed widths already constructed by `Tile.Construction.Model.Scale`. -/
def ofTargetSize (n : ℕ) : Tile.Construction.Model.Params where
  targetN := n
  w := (Tile.Construction.Model.Scale.widths n).1
  wh := (Tile.Construction.Model.Scale.widths n).2
  widths_ok := by simpa using Tile.Construction.Model.Scale.widths_fixed n

/-- The full working word's station count. -/
def L (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.wordLength P.targetN
    P.w P.wh

/-- The number of working rows before the lift. -/
def R (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.passRows P.targetN

/-- The rounded radius of the R5 block. -/
def a (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.radius P.targetN P.w
    P.wh

/-- The rounded pitch between adjacent R5 blocks. -/
def c (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.pitch P.targetN P.w
    P.wh

/-- The value decremented by the probe rows. -/
def h (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.height P.targetN P.w
    P.wh

/-- The Lean chain index: `full chainN M` has `chainN+2` working stations.
The generator's Python index is one larger than this Lean index. -/
def chainN (P : Tile.Construction.Model.Params) : ℕ := P.L - 2

/-- Exactly `width` low bits, in increasing significance, with zero padding.
Each recursion removes the bit just emitted by integer division by two. -/
def paddedBitsLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | width + 1, value => (value % 2 == 1) :: paddedBitsLE width (value / 2)

/-- Padding fixes the digit count independently of the represented value. -/
@[simp] theorem paddedBitsLE_length (width value : ℕ) :
    (paddedBitsLE width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [paddedBitsLE, List.length_cons, ih]

/-- The radius counter encoded in the probe's value field. -/
def probeDs (P : Tile.Construction.Model.Params) : List Bool := paddedBitsLE P.wh P.h

/-- The number of stations in the encoded probe word, including framing. -/
def probeCols (P : Tile.Construction.Model.Params) : ℕ := (probeWord P.probeDs).length

/-- The ledger's chain/seal parameter, derived from the probe width. -/
def M (P : Tile.Construction.Model.Params) : ℕ := P.probeCols - 2

/-- The value field has the chosen fixed-point radius width. -/
@[simp] theorem probeDs_length (P : Tile.Construction.Model.Params) : P.probeDs.length = P.wh :=
  paddedBitsLE_length P.wh P.h

end Tile.Construction.Model.Params
