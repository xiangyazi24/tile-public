/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.Round3.ProbeRowFrame

@[expose] public section


/-!
# R5 design parameters and the probe-chain width coupling

Only the target size and the two fixed-point widths are stored. Length,
radius, pitch, height and stage indices are definitions, so a caller cannot
choose a second inconsistent value for one of these quantities.

The Python `chain_plan(n,m)` uses `n+1` stations and `m` seal periods;
the Lean `PassDriverChain.full n m` uses `n+2` stations and `m+1` periods.
Thus the Lean index is `L-2`, while the Python index is `L-1`. This is also
confirmed by R5 §6.7: the insertion station is `L-probeCols`, equal to
`chainN-M`. See `gen_round5_q6ser_lean.py`'s `CHAIN_INST` and `chain_plan`.

The digit order is that of `ProbeWord.val` and `probe6_runtime.q6`, called by
`design-round5/probe_endpoint.py`: least significant first, padded to `wh`.
The concrete instance below is the formal R5 design at target size one,
not the 565-bit local fixture. These are pure parameter and word identities;
no seed, entry cut, production history or spatial join is asserted here.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3

/-- A target size and self-consistent stored-counter/radius-counter widths.
All geometric quantities are derived from the checked `ScaleR5` definitions. -/
structure R5Params where
  targetN : ℕ
  w : ℕ
  wh : ℕ
  widths_ok : ScaleR5.widthStep targetN (w, wh) = (w, wh)

namespace R5Params

open ProbeWord

/-- Select the least fixed widths already constructed by `ScaleR5`. -/
def ofTargetSize (n : ℕ) : R5Params where
  targetN := n
  w := (ScaleR5.widths n).1
  wh := (ScaleR5.widths n).2
  widths_ok := by simpa using ScaleR5.widths_fixed n

/-- The full working word's station count. -/
def L (P : R5Params) : ℕ := ScaleR5.wordLength P.targetN P.w P.wh

/-- The number of working rows before the lift. -/
def R (P : R5Params) : ℕ := ScaleR5.passRows P.targetN

/-- The rounded radius of the R5 block. -/
def a (P : R5Params) : ℕ := ScaleR5.radius P.targetN P.w P.wh

/-- The rounded pitch between adjacent R5 blocks. -/
def c (P : R5Params) : ℕ := ScaleR5.pitch P.targetN P.w P.wh

/-- The value decremented by the probe rows. -/
def h (P : R5Params) : ℕ := ScaleR5.height P.targetN P.w P.wh

/-- The Lean chain index: `full chainN M` has `chainN+2` working stations.
The generator's Python index is one larger than this Lean index. -/
def chainN (P : R5Params) : ℕ := P.L - 2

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
def probeDs (P : R5Params) : List Bool := paddedBitsLE P.wh P.h

/-- The number of stations in the encoded probe word, including framing. -/
def probeCols (P : R5Params) : ℕ := (probeWord P.probeDs).length

/-- The ledger's chain/seal parameter, derived from the probe width. -/
def M (P : R5Params) : ℕ := P.probeCols - 2

/-- The value field has the chosen fixed-point radius width. -/
@[simp] theorem probeDs_length (P : R5Params) : P.probeDs.length = P.wh :=
  paddedBitsLE_length P.wh P.h

/-- One launch bit and three framing symbols accompany the encoded digits. -/
theorem probeCols_eq (P : R5Params) : P.probeCols = 19 + 6 * P.wh := by
  simp only [probeCols, probeWord_length, probeDs_length]

/-- The ledger parameter is not an independent choice of width. -/
theorem M_eq (P : R5Params) : P.M = 17 + 6 * P.wh := by
  rw [M, probeCols_eq]
  omega

/-- The R5 word is long enough to undo the chain index subtraction. -/
theorem chainN_add_two (P : R5Params) : P.chainN + 2 = P.L := by
  unfold chainN L ScaleR5.wordLength
  omega

/-- The chain's exit column is the width-dependent insertion station of R5 §6.7. -/
theorem insertion_column (P : R5Params) : P.chainN - P.M = P.L - P.probeCols := by
  have hL := chainN_add_two P
  have hcols := probeCols_eq P
  have hM := M_eq P
  omega

/-- The derived parameter supplies the existing row-zero coupling premise. -/
theorem coupling (P : R5Params) :
    (probeWord (rowWord P.probeDs 0)).length = P.M + 2 := by
  apply (ProbeRowFrame.coupling_iff P.M P.probeDs).2
  rw [probeDs_length, M_eq]
  omega

/-- The same coupling holds at every generation because decrement preserves width. -/
theorem row_coupling (P : R5Params) (k : ℕ) :
    (probeWord (rowWord P.probeDs k)).length = P.M + 2 :=
  ProbeRowFrame.row_length_of_coupling P.M P.probeDs (coupling P) k

/-- Formal R5 target size one, with the source-checked fixed widths `(14,13)`.
The fixed-point proof is checked by kernel reduction, without a seed fixture. -/
def n1 : R5Params where
  targetN := 1
  w := 14
  wh := 13
  widths_ok := by decide +kernel

/-- The canonical instance has the source's target size and width pair. -/
theorem n1_widths : n1.targetN = 1 ∧ n1.w = 14 ∧ n1.wh = 13 := by
  decide +kernel

/-- The explicit widths are the canonical least fixed widths of `ScaleR5`. -/
theorem n1_widths_canonical : (n1.w, n1.wh) = ScaleR5.widths n1.targetN := by
  change (14, 13) = ScaleR5.widths 1
  exact ScaleR5.check_n1.1.symm

/-- The formal design word has 2785 working stations. -/
theorem n1_L : n1.L = 2785 := by decide +kernel

/-- The probe starts with radius-counter value 5273. -/
theorem n1_h : n1.h = 5273 := by decide +kernel

/-- The remaining geometric projections agree with `ScaleR5.check_n1`. -/
theorem n1_geometry : n1.R = 15 ∧ n1.a = 89698 ∧ n1.c = 179622 := by
  decide +kernel

/-- The padded little-endian list denotes the full radius-counter value. -/
theorem n1_probeDs_val : val n1.probeDs = 5273 := by decide +kernel

/-- The formal design uses thirteen value digits, not the local fixture's width. -/
theorem n1_probeDs_length : n1.probeDs.length = 13 := probeDs_length n1

/-- This concrete value field meets the nonempty-word premise of the probe API. -/
theorem n1_probeDs_ne_nil : n1.probeDs ≠ [] := by decide +kernel

/-- The thirteen-digit probe word occupies 97 stations. -/
theorem n1_probeCols : n1.probeCols = 97 := by
  rw [probeCols_eq]
  decide +kernel

/-- The corresponding ledger/chain parameter is 95. -/
theorem n1_M : n1.M = 95 := by
  rw [M_eq]
  decide +kernel

/-- Lean's two-station offset makes the chain index 2783. -/
theorem n1_chainN : n1.chainN = 2783 := by
  rw [chainN, n1_L]

/-- The source's insertion station is column 2688. -/
theorem n1_insertion_column : n1.chainN - n1.M = 2688 := by
  rw [n1_chainN, n1_M]

/-- The existing coupling equivalence instantiated at the formal design tuple. -/
theorem n1_coupling_iff :
    (probeWord (rowWord n1.probeDs 0)).length = 95 + 2 ↔
      95 = 6 * n1.probeDs.length + 17 :=
  ProbeRowFrame.coupling_iff 95 n1.probeDs

/-- The formal design supplies the row-zero length premise with `M=95`. -/
theorem n1_coupling : (probeWord (rowWord n1.probeDs 0)).length = 95 + 2 := by
  simpa only [n1_M] using coupling n1

/-- Every subsequent design row has the same width coupling. -/
theorem n1_row_coupling (k : ℕ) :
    (probeWord (rowWord n1.probeDs k)).length = 95 + 2 := by
  simpa only [n1_M] using row_coupling n1 k

end R5Params
end Tile.Section4.Round3

#print axioms Tile.Section4.Round3.R5Params.n1
#print axioms Tile.Section4.Round3.R5Params.n1_widths_canonical
#print axioms Tile.Section4.Round3.R5Params.n1_L
#print axioms Tile.Section4.Round3.R5Params.n1_h
#print axioms Tile.Section4.Round3.R5Params.n1_probeDs_val
#print axioms Tile.Section4.Round3.R5Params.n1_probeDs_length
#print axioms Tile.Section4.Round3.R5Params.n1_M
#print axioms Tile.Section4.Round3.R5Params.n1_chainN
#print axioms Tile.Section4.Round3.R5Params.insertion_column
#print axioms Tile.Section4.Round3.R5Params.n1_coupling
#print axioms Tile.Section4.Round3.R5Params.n1_row_coupling
