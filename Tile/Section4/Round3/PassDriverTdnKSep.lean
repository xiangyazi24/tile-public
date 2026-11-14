/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTdnKTables
public import Mathlib.Tactic.Linarith
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated

@[expose] public section


/-!
# Consecutive TDN passes are disjoint (Gate 5, the TDN chain)

A TDN pass `TDN.(j+2)` sits at the frame of `TDN.(j+1)` shifted by
`(0, 17, -7)`, at the other parity.  Every cell a pass places is a cell of a
parity template (`PassDriverTdnKTables`: the same cells for every pass) at a
slot `k` (`x - 32 k`): the stations at slots `0..n`, the prefix and the east
segment at slot `0`, the west segments at slots `1..n`, the head at slot `n`.
The cells a later pass needs vacant (`vCells`) are the same templates with the
prefix exit `(31,8,4)` and the next-LU cell `(-1,18,-6)` added.

`sep_cells` proves that no placed cell of a pass equals a needed-vacant cell
of any later pass (`d ≥ 1` passes later), affinely:

* `d ≥ 2`: every template cell has `-1 ≤ y ≤ 25`, and the shift is `17 d ≥ 34`;
* `d = 1`: every template cell has `-3 ≤ x ≤ 32`, so the slot difference
  `Δ = k - k'` is `-1`, `0` or `1`; the slot ranges of the two pieces (and,
  for two stations at the same slot, their equal bit) leave the combinations
  `canDiff`, and for each of them the templates share no cell at
  `x`-offset `32 Δ` (`sepAll`, one kernel check over both parities).

This replaces the Python-only disjointness check of the TDN passes.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTdnKSep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables

/-- The pieces of a pass. -/
inductive Kind
  | st (b : Bool)
  | pre
  | segE
  | segW
  | head
  deriving DecidableEq

def kinds : List Kind := [.st false, .st true, .pre, .segE, .segW, .head]

theorem mem_kinds (κ : Kind) : κ ∈ kinds := by
  cases κ with
  | st b => cases b <;> simp [kinds]
  | _ => simp [kinds]

/-- The cells a pass places, per piece. -/
def kCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p

/-- The cells a pass needs vacant at its entry, per piece. -/
def vCells (p : Bool) : Kind → List Cell
  | .st b => stationCells p b
  | .pre => prefixCells p ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]
  | .segE => segCells p true
  | .segW => segCells p false
  | .head => headCells p ++ [((-1 : ℤ), (18 : ℤ), (-6 : ℤ))]

/-- The slots of a piece, row length `n`. -/
def slotOK (n k : ℕ) : Kind → Prop
  | .st _ => k ≤ n
  | .pre => k = 0
  | .segE => k = 0
  | .segW => 1 ≤ k ∧ k ≤ n
  | .head => k = n

/-- The slot class: `0` at slot `0`, `1` on `0..n`, `2` on `1..n`, `3` at slot `n`. -/
def cls : Kind → ℕ
  | .st _ => 1
  | .pre => 0
  | .segE => 0
  | .segW => 2
  | .head => 3

/-- The slot differences `Δ = k - k'` two pieces can have. -/
def canDiff (κ κ' : Kind) (Δ : ℤ) : Bool :=
  (match cls κ, cls κ' with
    | 0, 0 => Δ == 0
    | 0, 2 => decide (Δ ≤ -1)
    | 0, _ => decide (Δ ≤ 0)
    | 2, 0 => decide (1 ≤ Δ)
    | _, 0 => decide (0 ≤ Δ)
    | 3, 3 => Δ == 0
    | 3, _ => decide (0 ≤ Δ)
    | _, 3 => decide (Δ ≤ 0)
    | _, _ => true) &&
  (match κ, κ' with
    | .st b, .st b' => b == b' || Δ != 0
    | _, _ => true)

theorem canDiff_sound (n k k' : ℕ) (κ κ' : Kind) (hk : slotOK n k κ) (hk' : slotOK n k' κ')
    (hbit : ∀ b b', κ = .st b → κ' = .st b' → k = k' → b = b') :
    canDiff κ κ' ((k : ℤ) - k') = true := by
  cases κ <;> cases κ' <;> simp only [slotOK] at hk hk' <;>
    simp only [canDiff, cls, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] <;> (try omega)
  all_goals
    rename_i b b'
    refine ⟨trivial, ?_⟩
    by_cases h : k = k'
    · left; exact hbit b b' rfl rfl h
    · right; omega

/-- No cell of `A` equals a cell of `B` shifted by `(dx, 17, -7)`.  Only cells
with `y ≥ 16` in `A` and `y ≤ 8` in `B` can meet (both have `-1 ≤ y ≤ 25`). -/
def noHit (A B : List Cell) (dx : ℤ) : Bool :=
  (A.filter fun c => decide (16 ≤ c.2.1)).all fun c =>
    (B.filter fun c' => decide (c'.2.1 ≤ 8)).all fun c' =>
      !(decide (c.1 - c'.1 = dx ∧ c.2.1 = c'.2.1 + 17 ∧ c.2.2 = c'.2.2 - 7))

theorem noHit_sound {A B : List Cell} {dx : ℤ} (h : noHit A B dx = true) {c c' : Cell}
    (hc : c ∈ A) (hc' : c' ∈ B) (hx : c.1 - c'.1 = dx) (hy : c.2.1 = c'.2.1 + 17)
    (hz : c.2.2 = c'.2.2 - 7) (hyb : -1 ≤ c'.2.1) (hyb' : c.2.1 ≤ 25) : False := by
  simp only [noHit, List.all_eq_true, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact h c ⟨hc, by omega⟩ c' ⟨hc', by omega⟩ ⟨hx, hy, hz⟩

/-- **The finite check**: for both parities, every pair of pieces and every
possible slot difference, the templates of consecutive passes do not meet. -/
def sepAll : Bool :=
  [false, true].all fun p => kinds.all fun κ => kinds.all fun κ' =>
    ([-1, 0, 1] : List ℤ).all fun Δ =>
      !canDiff κ κ' Δ || noHit (kCells p κ) (vCells (!p) κ') (32 * Δ)

theorem sepAll_true : sepAll = true := by
  decide +kernel

/-- Template extents. -/
def boundsOK (l : List Cell) : Bool :=
  l.all fun c => decide (-3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25)

theorem bounds_true : ([false, true].all fun p => kinds.all fun κ =>
    boundsOK (kCells p κ) && boundsOK (vCells p κ)) = true := by
  decide +kernel

theorem kCells_bounds (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ kCells p κ) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := bounds_true
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq] at h
  exact (h p (by cases p <;> simp) κ (mem_kinds κ)).1 c hc

theorem vCells_bounds (p : Bool) (κ : Kind) {c : Cell} (hc : c ∈ vCells p κ) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := bounds_true
  simp only [List.all_eq_true, Bool.and_eq_true, boundsOK, decide_eq_true_eq] at h
  exact (h p (by cases p <;> simp) κ (mem_kinds κ)).2 c hc

/-- **Separation of TDN passes.**  A cell placed by a pass (piece `κ`, slot
`k`) never equals a cell needed vacant by a pass `d ≥ 1` passes later (piece
`κ'`, slot `k'`, frame shifted by `d (0,17,-7)`), the later pass being at the
other parity when `d = 1`, both passes over rows of the same length `n` and,
for two stations at the same slot, the same bit. -/
theorem sep_cells (p p' : Bool) (κ κ' : Kind) (c c' : Cell) (n k k' d : ℕ)
    (hc : c ∈ kCells p κ) (hc' : c' ∈ vCells p' κ') (hk : slotOK n k κ) (hk' : slotOK n k' κ')
    (hbit : ∀ b b', κ = .st b → κ' = .st b' → k = k' → b = b')
    (hd : 1 ≤ d) (hpar : d = 1 → p' = !p)
    (hx : c.1 - 32 * (k : ℤ) = c'.1 - 32 * (k' : ℤ)) (hy : c.2.1 = c'.2.1 + 17 * (d : ℤ))
    (hz : c.2.2 = c'.2.2 - 7 * (d : ℤ)) : False := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := kCells_bounds p κ hc
  obtain ⟨hx1', hx2', hy1', hy2'⟩ := vCells_bounds p' κ' hc'
  have hd1 : d = 1 := by
    by_contra hne
    have : (2 : ℤ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    nlinarith
  subst hd1
  have hp' := hpar rfl
  subst hp'
  have hcan := canDiff_sound n k k' κ κ' hk hk' hbit
  have hΔ : (k : ℤ) - k' = -1 ∨ (k : ℤ) - k' = 0 ∨ (k : ℤ) - k' = 1 := by omega
  have h := sepAll_true
  simp only [sepAll, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hΔmem : ((k : ℤ) - k') ∈ ([-1, 0, 1] : List ℤ) := by
    rcases hΔ with h1 | h1 | h1 <;> rw [h1] <;> simp
  rcases h p (by cases p <;> simp) κ (mem_kinds κ) κ' (mem_kinds κ') _ hΔmem with h1 | h1
  · rw [hcan] at h1; exact absurd h1 (by decide)
  · exact noHit_sound h1 hc hc' (by omega) (by omega) (by omega) hy1' hy2

#print axioms sepAll_true
#print axioms sep_cells

end Tile.Section4.Round3.PassDriverTdnKSep
