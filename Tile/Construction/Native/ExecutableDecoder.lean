/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Platform.Construction
import Tile.Construction.Tower.History
import Tile.Construction.Platform.ExecutableScale
import Tile.Simulation.PlatformSymbolTable
import Tile.Simulation.BoundedLengthSearch

/-!
# The executable R5Star block decoder

The installed decoder `Tile.Construction.Tower.History.representation code hcode hseed` is the
positional prime layout (`Tile.Construction.Platform.Construction.layout_eq_positional`): read the
centre cell; a seed centre names the target seed tile; otherwise the centre's
side gate `d` selects strip `d`, and the first station `k < 4n²` holding a
TAKE tile with every earlier station holding a PASS tile commits to target
tile `k % n` (`Tile.Construction.Select.Sites.cand`).  Paper: T1IU.txt:1353-1357 (centre
competition), 1541-1544 (empty space before selection); ERRATA PG2/PG7.

This module gives the same reader on runtime symbols:

* per-tile data of the fixed platform (seed centre, side gate, TAKE and PASS
  per side) read through `PlatformTileIndex.readSymbol`;
* the centre and station cell indices in the mixed-radix cell order, with
  closed natural-number formulas;
* `decodeRank n seedId rank`, the decoder on a table rank, and `row code`;
* `decodeRank_native`: for every block content using only the platform,
  `decodeOutput code (row code (blockRank B))` is the installed decode of `B`;
* `row_primrec`: the row generator is primitive recursive in `(code, rank)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommitDecoder
open Tile.Simulation.BoundedLengthSearch (firstBelow firstBelow_spec firstBelow_primrec)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The fixed platform numbering. -/
abbrev index : PlatformTileIndex Tile.Construction.Platform.Platform.platform :=
    Tile.Construction.Platform.Platform.tileIndex

/-! ## 1. Per-tile data and their runtime readers -/

open Classical in
/-- The seed-centre test of one tile. -/
def centreBit (τ : TileType 3 (GluePort String)) : Bool :=
  decide (τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre)

/-- The side gate of one tile, as a number. -/
def sideCode (τ : TileType 3 (GluePort String)) : Option ℕ :=
  (Tile.Construction.Native.CommonDecoder.sideOf τ).map Fin.val

open Classical in
/-- The TAKE test of one tile on each of the four decoder sides. -/
def takeVec (τ : TileType 3 (GluePort String)) : List Bool :=
  List.ofFn fun d : Fin 4 =>
    decide (Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d)
        0 τ)

open Classical in
/-- The PASS test of one tile on each of the four decoder sides. -/
def passVec (τ : TileType 3 (GluePort String)) : List Bool :=
  List.ofFn fun d : Fin 4 =>
    decide (Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d) 0 τ)

def centreAt (symbol : ℕ) : Bool := index.readSymbol false centreBit symbol

def sideAt (symbol : ℕ) : Option ℕ := index.readSymbol none sideCode symbol

def takeAt (d symbol : ℕ) : Bool := (index.readSymbol [] takeVec symbol).getD d false

def passAt (d symbol : ℕ) : Bool := (index.readSymbol [] passVec symbol).getD d false

theorem centreBit_iff (τ : TileType 3 (GluePort String)) :
    centreBit τ = true ↔ τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  unfold centreBit
  exact decide_eq_true_iff

theorem takeVec_getD (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    (takeVec τ).getD d.val false = true ↔
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
          τ := by
  classical
  have h : (takeVec τ).getD d.val false =
      decide (Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) 0 τ) := by
    fin_cases d <;> rfl
  rw [h, decide_eq_true_iff]
  exact Iff.rfl

theorem passVec_getD (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : ℕ) :
    (passVec τ).getD d.val false = true ↔
      Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ := by
  classical
  have h : (passVec τ).getD d.val false =
      decide (Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) 0 τ) := by
    fin_cases d <;> rfl
  rw [h, decide_eq_true_iff]
  exact Iff.rfl

theorem centreAt_primrec : Primrec centreAt := index.readSymbol_primrec _ _

theorem sideAt_primrec : Primrec sideAt := index.readSymbol_primrec _ _

theorem takeAt_primrec : Primrec₂ takeAt :=
  ((Primrec.list_getD false).comp
    ((index.readSymbol_primrec [] takeVec).comp Primrec.snd) Primrec.fst).to₂

theorem passAt_primrec : Primrec₂ passAt :=
  ((Primrec.list_getD false).comp
    ((index.readSymbol_primrec [] passVec).comp Primrec.snd) Primrec.fst).to₂

/-! ## 2. Cell indices -/

/-- The mixed-radix index of a block offset (the cell order of `blockRank`). -/
def cellIndex {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) : ℕ :=
  (finFunctionFinEquiv o : ℕ)

def centreIdx (n : ℕ) : ℕ := cellIndex (Tile.Construction.Model.Repr.centerOff n)

/-- The SELECT station of side `d`, site `k`; `0` outside the decoder's range
(never read there). -/
def stationIdx (n d k : ℕ) : ℕ :=
  if h : d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n then
    cellIndex (Tile.Construction.Select.Sites.station n ⟨d, h.1⟩ k)
  else 0

/-- Integer form of a cell index. -/
theorem cellIndex_coe {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n)) :
    ((cellIndex o : ℕ) : ℤ) =
      ((o 0 : ℕ) : ℤ) + ((o 1 : ℕ) : ℤ) * (Tile.Construction.Model.Scale.scaleR5 n : ℤ) +
        ((o 2 : ℕ) : ℤ) * (Tile.Construction.Model.Scale.scaleR5 n : ℤ) ^ 2 := by
  unfold cellIndex
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  have hs : ((Tile.Construction.Model.Repr.blockScale n : ℕ)) =
      Tile.Construction.Model.Scale.scaleR5 n := rfl
  push_cast [hs]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  try ring

/-- A cell index from its three natural coordinates. -/
theorem cellIndex_eq {n : ℕ} (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n))
    {c0 c1 c2 : ℕ} (h0 : ((o 0 : ℕ) : ℤ) = c0) (h1 : ((o 1 : ℕ) : ℤ) = c1)
    (h2 : ((o 2 : ℕ) : ℤ) = c2) :
    cellIndex o = c0 + c1 * Tile.Construction.Model.Scale.scaleR5 n + c2 *
        Tile.Construction.Model.Scale.scaleR5 n ^ 2 := by
  have h := cellIndex_coe o
  rw [h0, h1, h2] at h
  exact_mod_cast h

/-- Half the block side as a natural number. -/
def half (n : ℕ) : ℕ := Tile.Construction.Model.Scale.scaleR5 n / 2

theorem halfScale_eq (n : ℕ) : Tile.Construction.Model.Repr.halfScale n = (half n : ℤ) := rfl

theorem half_ge (n : ℕ) : 170 ≤ half n := by
  have h := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold half
  omega

/-- Closed formula of the centre index: the centre cell is `(0, 0, -14)`. -/
def centreFormula (n : ℕ) : ℕ :=
  half n + half n * Tile.Construction.Model.Scale.scaleR5 n + (half n - 14) *
      Tile.Construction.Model.Scale.scaleR5 n ^ 2

theorem centreIdx_eq (n : ℕ) : centreIdx n = centreFormula n := by
  unfold centreIdx centreFormula Tile.Construction.Model.Repr.centerOff
  have hh := half_ge n
  have hs : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 * (half n : ℤ) := by
    have := Tile.Construction.Select.Sites.scale_eq_two_half n
    rw [halfScale_eq] at this
    exact this
  have hcoord : ∀ i : Fin 3,
      (((Tile.Construction.Model.Repr.blockOff n (Tile.Construction.Race.Generated.cellPos
          Tile.Construction.Race.Race.centreCell)
        i : Fin _) : ℕ) : ℤ) =
        (half n : ℤ) + (Tile.Construction.Race.Generated.cellPos
            Tile.Construction.Race.Race.centreCell) i := by
    intro i
    rw [Tile.Construction.Select.Sites.blockOff_coe, halfScale_eq]
    have hsc : Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
    rw [hsc]
    have hz : (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) i =
        0 ∨
        (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) i =
            -14 := by
      fin_cases i
      · left; rfl
      · left; rfl
      · right; rfl
    rcases hz with hz | hz <;> rw [hz] <;> apply Int.emod_eq_of_lt <;> omega
  apply cellIndex_eq
  · rw [hcoord 0]; change (half n : ℤ) + 0 = _; simp
  · rw [hcoord 1]; change (half n : ℤ) + 0 = _; simp
  · rw [hcoord 2]; change (half n : ℤ) + (-14) = _; omega

/-! ### Station formulas -/

/-- The bit station of site `k`. -/
def bitOf (n k : ℕ) : ℕ := Tile.Construction.Select.Sites.siteBit n
    (Tile.Construction.Model.Scale.widths n).1 k

/-- The two in-plane coordinates of station `k` on side `d`, shifted by the
half block side: `x = 32·bit − (32L + 17)`, `y = 17 − a`, rotated `d`
quarter turns. -/
def stationX (n d k : ℕ) : ℕ :=
  let h := half n
  let X := 32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17
  let B := 32 * bitOf n k
  let a := Tile.Construction.Model.Scale.radiusR5 n
  bif decide (d = 0) then h + B - X else
  bif decide (d = 1) then h + 17 - a else
  bif decide (d = 2) then h + X - B else h + a - 17

def stationY (n d k : ℕ) : ℕ :=
  let h := half n
  let X := 32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17
  let B := 32 * bitOf n k
  let a := Tile.Construction.Model.Scale.radiusR5 n
  bif decide (d = 0) then h + 17 - a else
  bif decide (d = 1) then h + X - B else
  bif decide (d = 2) then h + a - 17 else h + B - X

def stationFormula (n d k : ℕ) : ℕ :=
  bif decide (d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n) then
    stationX n d k + stationY n d k * Tile.Construction.Model.Scale.scaleR5 n +
      half n * Tile.Construction.Model.Scale.scaleR5 n ^ 2
  else 0

theorem commitNative_coords (n k : ℕ) :
    Tile.Construction.Select.Sites.commitNative n k 0 =
        -(32 * (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) + 17) + 32 * (bitOf n k : ℤ) ∧
      Tile.Construction.Select.Sites.commitNative n k 1 =
          -(Tile.Construction.Model.Scale.radiusR5 n : ℤ) + 1 + 16 ∧
      Tile.Construction.Select.Sites.commitNative n k 2 = 0 := by
  refine ⟨rfl, rfl, rfl⟩

theorem stationIdx_eq (n d k : ℕ) : stationIdx n d k = stationFormula n d k := by
  unfold stationIdx stationFormula
  by_cases hdk : d < 4 ∧ k < Tile.Construction.Select.Sites.siteCount n
  · rw [dif_pos hdk, decide_eq_true hdk, cond_true]
    have hd4 : d < 4 := hdk.1
    have hb := Tile.Construction.Select.Sites.station_bounded n ⟨d, hdk.1⟩ k hdk.2
    have hcoord : ∀ i : Fin 3,
        (((Tile.Construction.Select.Sites.station n ⟨d, hdk.1⟩ k i : Fin _) : ℕ) : ℤ) =
          (half n : ℤ) + Tile.Construction.Select.Sites.rotQn d
              (Tile.Construction.Select.Sites.commitNative n k) i := by
      intro i
      unfold Tile.Construction.Select.Sites.station
      rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb, halfScale_eq]
    obtain ⟨hx, hy, hz⟩ := commitNative_coords n k
    have hbn := Tile.Construction.Select.Sites.commitNative_bounded n k hdk.2
    have hbx := hbn 0
    have hby := hbn 1
    rw [hx, halfScale_eq] at hbx
    rw [hy, halfScale_eq] at hby
    have hrz : Tile.Construction.Select.Sites.rotQn d (Tile.Construction.Select.Sites.commitNative n
        k) 2 = 0 := by
      rw [Tile.Construction.Select.Sites.rotQn_z]; exact hz
    apply cellIndex_eq
    · rw [hcoord 0]
      interval_cases d
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationX n 0 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + 32 * bitOf n k - (32 *
            Tile.Construction.Model.Scale.wordLengthR5 n + 17) : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationX n 1 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + 17 - Tile.Construction.Model.Scale.radiusR5 n : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationX n 2 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + (32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17) -
            32 * bitOf n k : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationX n 3 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + Tile.Construction.Model.Scale.radiusR5 n - 17 : ℕ) : ℤ)
        omega
    · rw [hcoord 1]
      interval_cases d
      · change (half n : ℤ) + Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationY n 0 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + 17 - Tile.Construction.Model.Scale.radiusR5 n : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationY n 1 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + (32 * Tile.Construction.Model.Scale.wordLengthR5 n + 17) -
            32 * bitOf n k : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + -Tile.Construction.Select.Sites.commitNative n k 1 =
          ((stationY n 2 k : ℕ) : ℤ)
        rw [hy]; change _ = ((half n + Tile.Construction.Model.Scale.radiusR5 n - 17 : ℕ) : ℤ)
        omega
      · change (half n : ℤ) + - -Tile.Construction.Select.Sites.commitNative n k 0 =
          ((stationY n 3 k : ℕ) : ℤ)
        rw [hx]; change _ = ((half n + 32 * bitOf n k - (32 *
            Tile.Construction.Model.Scale.wordLengthR5 n + 17) : ℕ) : ℤ)
        omega
    · rw [hcoord 2, hrz]; simp
  · rw [dif_neg hdk, decide_eq_false hdk]
    rfl

/-! ## 3. Bounded search -/

/-- `(List.range k).all` as a primitive recursive fold. -/
def allBelow (P : ℕ → Bool) (k : ℕ) : Bool :=
  (List.range k).foldr (fun j acc => P j && acc) true

theorem allBelow_iff (P : ℕ → Bool) (k : ℕ) :
    allBelow P k = true ↔ ∀ j < k, P j = true := by
  unfold allBelow
  have : ∀ l : List ℕ, l.foldr (fun j acc => P j && acc) true = true ↔
      ∀ j ∈ l, P j = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [this]
  simp

/-! ## 4. The decoder on table ranks -/

/-- Commitment of site `k` on side `d` at table rank `rank`. -/
def commitB (n d rank k : ℕ) : Bool :=
  takeAt d (index.symbolAt rank (stationIdx n d k)) &&
    allBelow (fun j => passAt d (index.symbolAt rank (stationIdx n d j))) k

/-- The executable block decoder at one table rank. -/
def decodeRank (n seedId rank : ℕ) : Option ℕ :=
  bif centreAt (index.symbolAt rank (centreIdx n)) then some seedId else
    Option.casesOn (motive := fun _ => Option ℕ)
      (sideAt (index.symbolAt rank (centreIdx n))) none
      fun d => (firstBelow (commitB n d rank) (Tile.Construction.Select.Sites.siteCount n)).map
        (· % n)

/-- The target id named by the seed centre: the first seed entry's id. -/
def seedId (code : CanonicalTargetCode 2) : ℕ :=
  (code.seed.head?.getD (⟨[]⟩, 0)).2

/-- The row generator of the decoder table of one target code. -/
def row (code : CanonicalTargetCode 2) (rank : ℕ) : Option ℕ :=
  decodeRank code.tiles.length (seedId code) rank

/-! ## 5. Agreement with the installed decoder -/

private theorem option_eq_of_some_iff {α : Type*} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some b => exact absurd ((h b).2 rfl) (by simp)
  | some a => exact ((h a).1 rfl).symm

theorem decodeOutput_some_of_lt (code : CanonicalTargetCode 2) {i : ℕ}
    (hi : i < code.tiles.length) :
    ProgramData.decodeOutput code (some i) = some (code.tileOfId i) := by
  simp [ProgramData.decodeOutput, hi, CanonicalTargetCode.tileOfId,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem cand_eq (code : CanonicalTargetCode 2) (d : Fin 4) {k : ℕ}
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length) :
    Tile.Construction.Select.Sites.cand code code.tiles.length d k =
      ProgramData.decodeOutput code (some (k % code.tiles.length)) := by
  have hpos : 0 < code.tiles.length := by
    unfold Tile.Construction.Select.Sites.siteCount at hk
    rcases Nat.eq_zero_or_pos code.tiles.length with h | h
    · rw [h] at hk; simp at hk
    · exact h
  have hlt : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hpos
  rw [decodeOutput_some_of_lt code hlt]
  simp [Tile.Construction.Select.Sites.cand, hk, CanonicalTargetCode.tileOfId,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem seedId_eq (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    seedId code = (code.seed[0]'(by omega)).2 := by
  unfold seedId
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < code.seed.length)]
  rfl

section Agreement

variable (code : CanonicalTargetCode 2)
  (B : Blocks.Content 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (TileType 3 (GluePort String)))
  (hB : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet B)

include hB in
/-- A runtime reader at a cell of the block's rank reads the cell's tile. -/
theorem read_cell {β : Type*} (default : β) (f : TileType 3 (GluePort String) → β)
    (o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)) :
    index.readSymbol default f
        (index.symbolAt (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            B)
          (cellIndex o)) =
      Option.casesOn (motive := fun _ => β) (B o) default f := by
  unfold cellIndex
  rw [PlatformTileIndex.symbolAt_blockRank]
  cases hcell : B o with
  | none => exact index.readSymbol_symbolOf_none default f
  | some τ => exact index.readSymbol_symbolOf_of_mem default f (hB o τ hcell)

include hB in
/-- Commitment of a site on the runtime side equals the layout's commit
predicate. -/
theorem commitB_iff (d : Fin 4) (k : ℕ)
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length) :
    commitB code.tiles.length d
        (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B) k = true ↔
      (∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d k) = some τ ∧
          Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
              τ) ∧
        ∀ j < k, ∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d j) = some τ ∧
          Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
              (Tile.Construction.Seed.MacroSeedLane.sideIdx d) j τ := by
  have hst : ∀ j, j < Tile.Construction.Select.Sites.siteCount code.tiles.length →
      stationIdx code.tiles.length d j =
        cellIndex (Tile.Construction.Select.Sites.station code.tiles.length d j) := by
    intro j hj
    unfold stationIdx
    rw [dif_pos ⟨d.isLt, hj⟩]
  unfold commitB takeAt passAt
  simp only [Bool.and_eq_true, allBelow_iff]
  rw [hst k hk, read_cell code B hB]
  apply and_congr
  · cases hcell : B (Tile.Construction.Select.Sites.station code.tiles.length d k) with
    | none => simp
    | some τ =>
        change (takeVec τ).getD d.val false = true ↔ _
        rw [takeVec_getD τ d k]
        simp
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [hst j (by omega), read_cell code B hB]
    cases hcell : B (Tile.Construction.Select.Sites.station code.tiles.length d j) with
    | none => simp
    | some τ =>
        change (passVec τ).getD d.val false = true ↔ _
        rw [passVec_getD τ d j]
        simp

include hB in
/-- **Agreement.**  On every block content that uses only the platform, the
executable rank decoder followed by the program's output reading is the
installed R5Star decode. -/
theorem decodeRank_native (hcode : code.Valid) (hseed : code.seed.length = 1) :
    ProgramData.decodeOutput code
        (row code (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B)) =
      (Tile.Construction.Tower.History.representation code hcode hseed).decode B := by
  have hrep : (Tile.Construction.Tower.History.representation code hcode hseed).decode B =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode B := by
    simp only [Tile.Construction.Tower.History.representation,
        Tile.Construction.Platform.Construction.representation_eq,
      Tile.Construction.Native.CommitDecoder.CommitLayout.toRepresentation]
  have hLc : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
      Tile.Construction.Model.Repr.centerOff code.tiles.length := by
    rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLseed : ∀ τ, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
      τ =
      Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ := by
    intro τ; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLside : ∀ τ, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).sideOf
      τ =
      Tile.Construction.Native.CommonDecoder.sideOf τ := by
    intro τ; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hLcommit : ∀ d k, (Tile.Construction.Platform.Construction.layout code hcode hseed 0
      []).Commit d k B ↔
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
        ((∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d k) = some τ ∧
            Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d)
                k τ) ∧
          ∀ j < k, ∃ τ, B (Tile.Construction.Select.Sites.station code.tiles.length d j) = some τ ∧
            Tile.Construction.Native.CommonSelectSourceDecoder.IsPass
                (Tile.Construction.Seed.MacroSeedLane.sideIdx d) j τ) := by
    intro d k; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; exact Iff.rfl
  have hLentry : ∀ d k, (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry
      d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
    intro d k; rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hseedlt : (code.seed[0]'(by omega)).2 < code.tiles.length :=
    hcode.tileId_lt _ (List.mem_iff_getElem.mpr ⟨0, by omega, rfl⟩)
  have hc := read_cell code B hB false centreBit (Tile.Construction.Model.Repr.centerOff
      code.tiles.length)
  have hs := read_cell code B hB none sideCode (Tile.Construction.Model.Repr.centerOff
      code.tiles.length)
  have hrow : row code (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      B) =
      bif Option.casesOn (motive := fun _ => Bool) (B (Tile.Construction.Model.Repr.centerOff
          code.tiles.length))
          false centreBit then some (seedId code) else
        Option.casesOn (motive := fun _ => Option ℕ)
          (Option.casesOn (motive := fun _ => Option ℕ)
            (B (Tile.Construction.Model.Repr.centerOff code.tiles.length)) none sideCode) none
          fun d => (firstBelow (commitB code.tiles.length d
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
            (Tile.Construction.Select.Sites.siteCount code.tiles.length)).map
                (· % code.tiles.length) := by
    unfold row decodeRank centreAt sideAt centreIdx
    rw [hc, hs]
  rw [hrep, hrow]
  generalize Tile.Construction.Platform.Construction.layout code hcode hseed 0 [] =
      L at hLc hLseed hLside hLcommit hLentry ⊢
  apply option_eq_of_some_iff
  intro t
  rw [CommitLayout.decode_eq_some_iff, hLc]
  cases hcentre : B (Tile.Construction.Model.Repr.centerOff code.tiles.length) with
  | none => simp [ProgramData.decodeOutput]
  | some τ =>
    simp only [Option.some.injEq, exists_eq_left', hLseed, hLside]
    by_cases hcen : τ = Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
    · have hbit : centreBit τ = true := (centreBit_iff τ).2 hcen
      have hsrc : Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ =
          some (code.tileOfId (code.seed[0]'(by omega)).2) := by
        unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
        rw [if_pos hcen]
      simp only [hbit, cond_true]
      rw [seedId_eq code hseed, decodeOutput_some_of_lt code hseedlt, hsrc]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h (by simp)
    · have hbit : centreBit τ = false := by
        cases h : centreBit τ
        · rfl
        · exact absurd ((centreBit_iff τ).1 h) hcen
      have hnone : Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed τ =
          none := by
        unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
        rw [if_neg hcen]
      simp only [hbit, cond_false]
      rw [hnone]
      simp only [reduceCtorEq, false_or]
      simp only [true_and]
      unfold sideCode
      cases hside : Tile.Construction.Native.CommonDecoder.sideOf τ with
      | none => simp [ProgramData.decodeOutput]
      | some d =>
        simp only [Option.map_some, Option.some.injEq, exists_eq_left', hLcommit, hLentry]
        have hspec := firstBelow_spec
          (commitB code.tiles.length d.val
            (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
          (Tile.Construction.Select.Sites.siteCount code.tiles.length)
        constructor
        · intro hout
          cases hfirst : firstBelow (commitB code.tiles.length d.val
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
              (Tile.Construction.Select.Sites.siteCount code.tiles.length) with
          | none =>
              rw [hfirst] at hout
              exact absurd hout (by simp [ProgramData.decodeOutput])
          | some k =>
              obtain ⟨hk, hb, _⟩ := (hspec.2 k).1 hfirst
              rw [hfirst] at hout
              change ProgramData.decodeOutput code (some (k % code.tiles.length)) = some t
                at hout
              refine ⟨d, k, rfl, ⟨hk, (commitB_iff code B hB d k hk).1 hb⟩, ?_⟩
              rw [cand_eq code d hk]
              exact hout
        · rintro ⟨d', k, hdd, ⟨hk, htake, hpass⟩, hcand⟩
          rw [← hdd] at htake hpass hcand
          have hkb := (commitB_iff code B hB d k hk).2 ⟨htake, hpass⟩
          have hkL : L.Commit d k B := (hLcommit d k).2 ⟨hk, htake, hpass⟩
          have hfirst : firstBelow (commitB code.tiles.length d.val
              (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B))
              (Tile.Construction.Select.Sites.siteCount code.tiles.length) = some k := by
            refine (hspec.2 k).2 ⟨hk, hkb, fun j hj => ?_⟩
            cases hjb : commitB code.tiles.length d.val
                (index.blockRank (Tile.Construction.Model.Repr.blockScale code.tiles.length) B) j
                    with
            | false => rfl
            | true =>
                have hjL : L.Commit d j B := (hLcommit d j).2
                  ⟨by omega, (commitB_iff code B hB d j (by omega)).1 hjb⟩
                have := CommitLayout.commit_exclusive L hjL hkL
                omega
          rw [hfirst]
          change ProgramData.decodeOutput code (some (k % code.tiles.length)) = some t
          rw [← cand_eq code d hk]
          exact hcand

end Agreement

/-! ## 6. Computability of the row generator -/

theorem bitOf_primrec : Primrec₂ bitOf := by
  have hw : Primrec (fun n : ℕ => (Tile.Construction.Model.Scale.widths n).1) :=
    Primrec.fst.comp Tile.Construction.Platform.ExecutableScale.widths_primrec
  change Primrec (fun p : ℕ × ℕ => bitOf p.1 p.2)
  unfold bitOf Tile.Construction.Select.Sites.siteBit
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 131)
          (Primrec.nat_mul.comp (Primrec.const 180) (hw.comp Primrec.fst)))
        (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 6)
        (Primrec.nat_div.comp Primrec.snd Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.nat_div.comp Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst))))

theorem wordLengthR5_primrec : Primrec Tile.Construction.Model.Scale.wordLengthR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.wordLength n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.wordLengthR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.wordLength_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem radiusR5_primrec : Primrec Tile.Construction.Model.Scale.radiusR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.radius n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.radiusR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.radius_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem heightR5_primrec : Primrec Tile.Construction.Model.Scale.heightR5 := by
  refine Primrec.of_eq (f := fun n => Tile.Construction.Model.Scale.height n
      (Tile.Construction.Model.Scale.widths n).1
    (Tile.Construction.Model.Scale.widths n).2) ?_ (fun n => by
        unfold Tile.Construction.Model.Scale.heightR5; rfl)
  have hcomp := Tile.Construction.Platform.ExecutableScale.height_primrec.comp
    (Primrec.pair Primrec.id Tile.Construction.Platform.ExecutableScale.widths_primrec)
  exact hcomp

theorem half_primrec : Primrec half :=
  Primrec.nat_div.comp Tile.Construction.Platform.ExecutableScale.scaleR5_primrec (Primrec.const 2)

theorem centreIdx_primrec : Primrec centreIdx := by
  have hs := Tile.Construction.Platform.ExecutableScale.scaleR5_primrec
  have hpow := PlatformTileIndex.nat_pow_primrec
  refine Primrec.of_eq ?_ fun n => (centreIdx_eq n).symm
  unfold centreFormula
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp half_primrec (Primrec.nat_mul.comp half_primrec hs))
    (Primrec.nat_mul.comp (Primrec.nat_sub.comp half_primrec (Primrec.const 14))
      (hpow.comp hs (Primrec.const 2)))

/-- The station index as a function of `(n, d, k)`. -/
theorem stationIdx_primrec :
    Primrec (fun q : ℕ × ℕ × ℕ => stationIdx q.1 q.2.1 q.2.2) := by
  refine Primrec.of_eq ?_ fun q => (stationIdx_eq q.1 q.2.1 q.2.2).symm
  have hn : Primrec (fun q : ℕ × ℕ × ℕ => q.1) := Primrec.fst
  have hd : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hh : Primrec (fun q : ℕ × ℕ × ℕ => half q.1) := half_primrec.comp hn
  have hs : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Model.Scale.scaleR5 q.1) :=
    Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp hn
  have hX : Primrec (fun q : ℕ × ℕ × ℕ => 32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 +
      17) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 32)
      (wordLengthR5_primrec.comp hn)) (Primrec.const 17)
  have hB : Primrec (fun q : ℕ × ℕ × ℕ => 32 * bitOf q.1 q.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 32) (bitOf_primrec.comp hn hk)
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Model.Scale.radiusR5 q.1) :=
    radiusR5_primrec.comp hn
  have hd0 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 0)) :=
    Primrec.eq.decide.comp hd (Primrec.const 0)
  have hd1 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 1)) :=
    Primrec.eq.decide.comp hd (Primrec.const 1)
  have hd2 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 = 2)) :=
    Primrec.eq.decide.comp hd (Primrec.const 2)
  have hBX : Primrec (fun q : ℕ × ℕ × ℕ =>
      half q.1 + 32 * bitOf q.1 q.2.2 - (32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 +
          17)) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh hB) hX
  have hXB : Primrec (fun q : ℕ × ℕ × ℕ =>
      half q.1 + (32 * Tile.Construction.Model.Scale.wordLengthR5 q.1 + 17) - 32 *
          bitOf q.1 q.2.2) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh hX) hB
  have h17a : Primrec (fun q : ℕ × ℕ × ℕ => half q.1 + 17 -
      Tile.Construction.Model.Scale.radiusR5 q.1) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh (Primrec.const 17)) ha
  have ha17 : Primrec (fun q : ℕ × ℕ × ℕ => half q.1 + Tile.Construction.Model.Scale.radiusR5 q.1 -
      17) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hh ha) (Primrec.const 17)
  have hSX : Primrec (fun q : ℕ × ℕ × ℕ => stationX q.1 q.2.1 q.2.2) := by
    unfold stationX
    exact Primrec.cond hd0 hBX (Primrec.cond hd1 h17a (Primrec.cond hd2 hXB ha17))
  have hSY : Primrec (fun q : ℕ × ℕ × ℕ => stationY q.1 q.2.1 q.2.2) := by
    unfold stationY
    exact Primrec.cond hd0 h17a (Primrec.cond hd1 hXB (Primrec.cond hd2 ha17 hBX))
  have hcount : Primrec (fun q : ℕ × ℕ × ℕ => Tile.Construction.Select.Sites.siteCount q.1) := by
    unfold Tile.Construction.Select.Sites.siteCount
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hn) hn
  have hguard : Primrec (fun q : ℕ × ℕ × ℕ =>
      decide (q.2.1 < 4 ∧ q.2.2 < Tile.Construction.Select.Sites.siteCount q.1)) := by
    have h1 : Primrec (fun q : ℕ × ℕ × ℕ => decide (q.2.1 < 4)) :=
      Primrec.nat_lt.decide.comp hd (Primrec.const 4)
    have h2 : Primrec (fun q : ℕ × ℕ × ℕ =>
        decide (q.2.2 < Tile.Construction.Select.Sites.siteCount q.1)) :=
      Primrec.nat_lt.decide.comp hk hcount
    refine (Primrec.and.comp h1 h2).of_eq ?_
    intro q
    simp [Bool.decide_and]
  unfold stationFormula
  exact Primrec.cond hguard
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hSX (Primrec.nat_mul.comp hSY hs))
      (Primrec.nat_mul.comp hh
        (PlatformTileIndex.nat_pow_primrec.comp hs (Primrec.const 2))))
    (Primrec.const 0)

theorem allBelow_primrec {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    {k : α → ℕ} (hP : Primrec₂ P) (hk : Primrec k) :
    Primrec (fun a => allBelow (P a) (k a)) := by
  unfold allBelow
  exact Primrec.list_foldr (Primrec.list_range.comp hk) (Primrec.const true)
    (Primrec.and.comp (hP.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Commitment as a function of `((n, d, rank), k)`. -/
theorem commitB_primrec :
    Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => commitB p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hsymAt : ∀ {β : Type} [Primcodable β] {n d r k : β → ℕ},
      Primrec n → Primrec d → Primrec r → Primrec k →
        Primrec (fun b => index.symbolAt (r b) (stationIdx (n b) (d b) (k b))) := by
    intro β _ n d r k hn hd hr hk
    exact index.symbolAt_primrec.comp hr
      (stationIdx_primrec.comp (Primrec.pair hn (Primrec.pair hd hk)))
  have htake : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      takeAt p.1.2.1 (index.symbolAt p.1.2.2 (stationIdx p.1.1 p.1.2.1 p.2))) :=
    takeAt_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (hsymAt (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hpass : Primrec₂ (fun (p : (ℕ × ℕ × ℕ) × ℕ) (j : ℕ) =>
      passAt p.1.2.1 (index.symbolAt p.1.2.2 (stationIdx p.1.1 p.1.2.1 j))) :=
    (passAt_primrec.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (hsymAt (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)).to₂
  have hall : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      allBelow (fun j => passAt p.1.2.1 (index.symbolAt p.1.2.2
        (stationIdx p.1.1 p.1.2.1 j))) p.2) :=
    allBelow_primrec hpass Primrec.snd
  exact Primrec.and.comp htake hall

/-- The decoder on table ranks as a function of `((n, seedId), rank)`. -/
theorem decodeRank_primrec :
    Primrec (fun x : (ℕ × ℕ) × ℕ => decodeRank x.1.1 x.1.2 x.2) := by
  have hn : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hseed : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2) := Primrec.snd
  have hc : Primrec (fun x : (ℕ × ℕ) × ℕ => index.symbolAt x.2 (centreIdx x.1.1)) :=
    index.symbolAt_primrec.comp hr (centreIdx_primrec.comp hn)
  have hfirst : Primrec₂ (fun (x : (ℕ × ℕ) × ℕ) (d : ℕ) =>
      (firstBelow (commitB x.1.1 d x.2) (Tile.Construction.Select.Sites.siteCount x.1.1)).map
        (· % x.1.1)) := by
    have hq : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ => (y.1.1.1, y.2, y.1.2)) :=
      Primrec.pair (hn.comp Primrec.fst)
        (Primrec.pair Primrec.snd (hr.comp Primrec.fst))
    have hcount : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        Tile.Construction.Select.Sites.siteCount y.1.1.1) := by
      unfold Tile.Construction.Select.Sites.siteCount
      exact Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (hn.comp Primrec.fst)) (hn.comp Primrec.fst)
    have hfb : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ =>
        firstBelow (commitB y.1.1.1 y.2 y.1.2) (Tile.Construction.Select.Sites.siteCount
            y.1.1.1)) :=
      firstBelow_primrec
        (commitB_primrec.comp (Primrec.pair (hq.comp Primrec.fst) Primrec.snd)).to₂ hcount
    exact (Primrec.option_map hfb
      (Primrec.nat_mod.comp Primrec.snd
        (hn.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
  unfold decodeRank
  exact Primrec.cond (centreAt_primrec.comp hc)
    (Primrec.option_some.comp hseed)
    (Primrec.option_casesOn (sideAt_primrec.comp hc) (Primrec.const none) hfirst)

theorem seedId_primrec : Primrec seedId := by
  change Primrec (fun code : CanonicalTargetCode 2 => (code.seed.head?.getD (⟨[]⟩, 0)).2)
  have hcode : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hcode))
  exact Primrec.snd.comp
    (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
        (Primrec.const ((⟨[]⟩ : PositionCode), 0)))

/-- **The row generator is primitive recursive** in the target code and the
table rank. -/
theorem row_primrec : Primrec₂ row := by
  change Primrec (fun p : CanonicalTargetCode 2 × ℕ =>
    decodeRank p.1.tiles.length (seedId p.1) p.2)
  exact (decodeRank_primrec.comp
    (Primrec.pair
      (Primrec.pair (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp
          Primrec.fst)
        (seedId_primrec.comp Primrec.fst))
      Primrec.snd))

#print axioms centreIdx_eq
#print axioms stationIdx_eq
#print axioms commitB_iff
#print axioms decodeRank_native
#print axioms stationIdx_primrec
#print axioms decodeRank_primrec
#print axioms row_primrec

end

end Tile.Construction.Native.ExecutableDecoder
