/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Ports
public import Tile.ATAM.FiniteRun

@[expose] public section


/-!
# The canonical row-zero stages, and that they are really produced

This module fixes the *canonical intermediate states* of row zero and proves
that each of them is genuinely reachable from the seed by one-tile aTAM growth.
It states exactly what each stage contains and nothing more:

```text
stage L 0                     = the launch layer alone
stage L (n + 1)               = stage L n  with one further cell placed
stage L (26 * i + k)          = the launch layer, columns 0 … i-1 complete,
                                and phases 0 … k-1 of column i
stage L (26 * width)          = the launch layer and every ordinary column
stage L (26 * width + 1)      = the same, plus the end-of-word hub
```

The linear index `n` is the placement counter: cell `n` is phase `n % 26` of
column `n / 26`. That single index is what makes the serial statements of the
next module iterable at arbitrary width — the column index is never a parameter
of a role, only of a coordinate.

## What the row's own state is, and where it comes from

`borrowIn L i` is the borrow entering column `i`: `true` at the least
significant bit, because the probe decrements, and afterwards exactly the borrow
the previous column handed east. It is **not** a free parameter: it is
`Inventory.outBorrow` of the previous column's observed digit and incoming
borrow, hence `Binary.subtractBit` definitionally. Likewise the digit a column
writes is `outDigit`, never chosen.

The digit a column *reads* is `Seed.bit L i`, the digit the launch layer
physically encoded — and the seed's own vacancy theorem `vacant_columnCell` is
stated for exactly that digit, which is why a column of the canonical history
never collides with the launch layer.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no seed and no growth order; everything here stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory
open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry (columnBase sweepPlane signOf)

/-! ## 1. The state a column receives, and the cells it occupies -/

/-- **The borrow entering column `i` of row zero.** The least significant column
receives the fixed initial borrow of a decrement; every later column receives
exactly what the previous column's exit handed east. -/
def borrowIn (L : Layout.Data) : ℕ → Bool
  | 0 => true
  | i + 1 => outBorrow (bit L i) (borrowIn L i)

/-- The least significant column receives the fixed initial borrow. -/
@[simp] theorem borrowIn_zero (L : Layout.Data) : borrowIn L 0 = true := rfl

/-- **The serial handoff, as an equation on state.** The borrow entering column
`i + 1` is the borrow column `i` computed from the digit it observed and the
borrow it received. -/
@[simp] theorem borrowIn_succ (L : Layout.Data) (i : ℕ) :
    borrowIn L (i + 1) = outBorrow (bit L i) (borrowIn L i) := rfl

/-- **The digit column `i` writes**, obtained definitionally from the arithmetic
kernel's single-digit borrow step: never a free parameter of a role. -/
def outDigit (L : Layout.Data) (i : ℕ) : Bool := outBit (bit L i) (borrowIn L i)

/-- **The cell of phase `k` of column `i` of row zero**, in the frame the layout
supplies. The column reads the digit the seed encoded and writes the digit the
arithmetic kernel computes, so no coordinate here is a free choice. -/
def colCell (L : Layout.Data) (i : ℕ) (k : Fin 26) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (Incidence.columnCell i 0 (bit L i) (outDigit L i) k)

/-- **The role at phase `k` of column `i` of row zero**: the body role of the
digit that column observes under the borrow it receives. -/
def colRole (L : Layout.Data) (i : ℕ) (k : Fin 26) : Role :=
  .bodyPhase k (bit L i) (borrowIn L i)

/-- **The tile at phase `k` of column `i` of row zero.** -/
def colTile (L : Layout.Data) (i : ℕ) (k : Fin 26) : TileType 3 (GluePort Glue) :=
  roleTile (colRole L i k)

/-- Every tile of a canonical column belongs to the fixed finite inventory. -/
theorem colTile_mem_tileSet (L : Layout.Data) (i : ℕ) (k : Fin 26) :
    colTile L i k ∈ tileSet := roleTile_mem_tileSet _

/-! ### The three named cells of a column -/

/-- **Phase zero of a column is its hub.** The hub tile depends on the incoming
borrow alone, which is why this identification is independent of the digit. -/
theorem colCell_zero (L : Layout.Data) (i : ℕ) : colCell L i 0 = hubCell L i :=
  (hubCell_eq_columnCell L i (bit L i) (outDigit L i)).symm

/-- **The hub tile of a column carries only the borrow it received.** -/
theorem colTile_zero (L : Layout.Data) (i : ℕ) :
    colTile L i 0 = hubTile (borrowIn L i) := rfl

/-- **Phase one of a column is the free reader door**: the micro-`z` cell the
seed deliberately left vacant, on the side opposite the bump. -/
theorem colCell_one (L : Layout.Data) (i : ℕ) :
    colCell L i 1 = freeDoorCell L i := by
  rw [colCell, freeDoorCell_eq_probe, Incidence.columnCell_one]

/-- **Phase twenty-five of a column is its exit**, three lanes east of the hub,
in the hub plane. -/
theorem colCell_exit (L : Layout.Data) (i : ℕ) :
    colCell L i 25 = Frame.frameEmbed L (pt (columnBase i + 3) 0 0) := by
  rw [colCell, Incidence.columnCell_exit]
  norm_num [sweepPlane]

/-! ## 2. Where a column's faces point

Every geometric fact the dynamic classification consumes, in oriented form. -/

/-- **The step from phase `k` to phase `k + 1`** of a canonical column is the
face the wiring table names, in the accepted coordinates. -/
theorem colCell_succ (L : Layout.Data) (i : ℕ) (k : Fin 25) :
    Tile.Geometry.Position.translate (phaseStep (bit L i) (borrowIn L i) k).step
        (colCell L i k.castSucc) = colCell L i k.succ := by
  rw [colCell, colCell, ← Frame.frameEmbed_translate]
  exact congrArg _ (bodyStep_geometry i 0 (bit L i) (outDigit L i) k).symm

/-- **The exit of a column faces the next column's hub**, one east step away.
This is the only channel by which a later column learns any state. -/
theorem colCell_exit_east (L : Layout.Data) (i : ℕ) :
    Tile.Geometry.Position.translate east.step (colCell L i 25) =
      hubCell L (i + 1) := by
  rw [colCell, ← Frame.frameEmbed_translate, hubCell_eq_columnCell L (i + 1)
    (bit L (i + 1)) (outDigit L (i + 1))]
  exact congrArg _
    (Incidence.oriented_exit_nextHub i 0 (bit L i) (outDigit L i)
      (bit L (i + 1)) (outDigit L (i + 1))).symm

/-- **The cell one lane west of a hub**: the seed's start tile at column zero,
and the previous column's exit at every later column. -/
def westOfHub (L : Layout.Data) (i : ℕ) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase i - 1) 0 0)

/-- A hub's west face points at that cell. -/
theorem hubCell_west (L : Layout.Data) (i : ℕ) :
    Tile.Geometry.Position.translate west.step (hubCell L i) = westOfHub L i := by
  rw [hubCell, westOfHub, ← Frame.frameEmbed_translate]
  congr 1
  funext m
  fin_cases m <;>
    simp [west_step, pt, Tile.Geometry.Position.translate_apply]
  omega

/-- **West of hub zero is the seed's start tile**, the one cell of the launch
layer with a face pointing into vacuum. -/
theorem westOfHub_zero (L : Layout.Data) : westOfHub L 0 = sitePos L .start := by
  rw [westOfHub, sitePos, localPos]
  norm_num [columnBase]

/-- **West of a later hub is the previous column's exit.** -/
theorem westOfHub_succ (L : Layout.Data) (i : ℕ) :
    westOfHub L (i + 1) = colCell L i 25 := by
  rw [westOfHub, colCell_exit]
  congr 1
  funext m
  fin_cases m <;> simp [pt, columnBase]
  ring

/-- **A hub's micro-`z` faces point at the two reader doors.** Reading the face
`bumpSide s` from a hub lands on the micro cell of sign `s`; which of the two is
occupied is what the launch layer decides. -/
theorem hubCell_bumpSide (L : Layout.Data) (i : ℕ) (s : Bool) :
    Tile.Geometry.Position.translate (bumpSide s).step (hubCell L i) =
      Frame.frameEmbed L (pt (columnBase i) 0 (signOf s)) := by
  rw [hubCell, ← Frame.frameEmbed_translate]
  congr 1
  funext m
  fin_cases m <;>
    simp [bumpSide_step, pt, Tile.Geometry.Position.translate_apply]

/-- The blocked reader door of an ordinary hub is the micro cell of the digit's
own sign. -/
theorem hubCell_bumpSide_bit (L : Layout.Data) (i : ℕ) :
    Tile.Geometry.Position.translate (bumpSide (bit L i)).step (hubCell L i) =
      bumpCell L i := by
  rw [hubCell_bumpSide, bumpCell]

/-- The free reader door of an ordinary hub is the micro cell of the opposite
sign, which is phase one of that column. -/
theorem hubCell_bumpSide_not_bit (L : Layout.Data) (i : ℕ) :
    Tile.Geometry.Position.translate (bumpSide (!bit L i)).step (hubCell L i) =
      freeDoorCell L i := by
  rw [hubCell_bumpSide, freeDoorCell]
  congr 2
  cases bit L i <;> simp [signOf]

/-- At the sentinel column both micro faces of the hub land on sentinel
blockers. -/
theorem hubCell_bumpSide_sentinel (L : Layout.Data) (s : Bool) :
    Tile.Geometry.Position.translate (bumpSide s).step (hubCell L L.width) =
      sentinelCell L s := by
  rw [hubCell_bumpSide, sentinelCell]

/-- Every micro-`z` face is `bumpSide` of one digit. -/
theorem eq_bumpSide (d : Tile.Geometry.Direction 3) (h : d = up ∨ d = dn) :
    ∃ s : Bool, d = bumpSide s := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-! ## 3. Distinct indices are distinct cells

Column indices are separated by the four-lane window of the accepted
coordinates; phases inside one column by `columnCell_injective`. -/

/-- **A canonical cell names its column and its phase uniquely.** -/
theorem colCell_inj (L : Layout.Data) {i i' : ℕ} {k k' : Fin 26}
    (h : colCell L i k = colCell L i' k') : i = i' ∧ k = k' := by
  have hloc := Frame.frameEmbed_injective L h
  have hx := Geometry.columnPath_x_bounds i 0 (bit L i) (outDigit L i)
    (Incidence.columnCell_mem i 0 (bit L i) (outDigit L i) k)
  have hx' := Geometry.columnPath_x_bounds i' 0 (bit L i') (outDigit L i')
    (Incidence.columnCell_mem i' 0 (bit L i') (outDigit L i') k')
  rw [hloc] at hx
  simp only [columnBase] at hx hx'
  have hii : i = i' := by
    have h1 : (i : ℤ) = (i' : ℤ) := by omega
    exact_mod_cast h1
  subst hii
  exact ⟨rfl, Incidence.columnCell_injective i 0 (bit L i) (outDigit L i) hloc⟩

/-! ## 4. The placement counter

One linear index for the whole row: cell `n` is phase `n % 26` of column
`n / 26`. -/

/-- The phase of placement number `n`. -/
def phaseIdx (n : ℕ) : Fin 26 := ⟨n % 26, Nat.mod_lt _ (by omega)⟩

/-- The exit phase, as an anonymous index. -/
theorem fin26_exit : (⟨25, by omega⟩ : Fin 26) = 25 := rfl

/-- The cell placed at step `n` of the canonical row-zero growth. -/
def cellAt (L : Layout.Data) (n : ℕ) : Tile.Geometry.Position 3 :=
  colCell L (n / 26) (phaseIdx n)

/-- The tile placed at step `n` of the canonical row-zero growth. -/
def tileAt (L : Layout.Data) (n : ℕ) : TileType 3 (GluePort Glue) :=
  colTile L (n / 26) (phaseIdx n)

/-- The placement counter, decoded. -/
theorem cellAt_eq (L : Layout.Data) (i : ℕ) {k : ℕ} (hk : k < 26) :
    cellAt L (26 * i + k) = colCell L i ⟨k, hk⟩ := by
  rw [cellAt, phaseIdx]
  congr 1
  · omega
  · exact Fin.ext (by simp; omega)

/-- The placement counter, decoded on tiles. -/
theorem tileAt_eq (L : Layout.Data) (i : ℕ) {k : ℕ} (hk : k < 26) :
    tileAt L (26 * i + k) = colTile L i ⟨k, hk⟩ := by
  rw [tileAt, phaseIdx]
  congr 1
  · omega
  · exact Fin.ext (by simp; omega)

/-- **The placement counter is injective**: no cell is scheduled twice. -/
theorem cellAt_inj (L : Layout.Data) {m n : ℕ} (h : cellAt L m = cellAt L n) :
    m = n := by
  obtain ⟨hi, hk⟩ := colCell_inj L h
  have hkk : m % 26 = n % 26 := congrArg Fin.val hk
  omega

/-! ## 5. The canonical stages -/

/-- **The canonical stage after `n` placements.** Stage zero is the launch layer
alone; every later stage adds exactly the next cell of the serial row-zero
growth, in the one order the physics permits. -/
noncomputable def stage (L : Layout.Data) : ℕ → RawAssembly 3 (GluePort Glue)
  | 0 => rawSeed L
  | n + 1 => (stage L n).place (cellAt L n) (tileAt L n)

/-- Stage zero is the launch layer. -/
@[simp] theorem stage_zero (L : Layout.Data) : stage L 0 = rawSeed L := rfl

/-- Each stage adds exactly one cell. -/
theorem stage_succ (L : Layout.Data) (n : ℕ) :
    stage L (n + 1) = (stage L n).place (cellAt L n) (tileAt L n) := rfl

/-- **A stage agrees with the launch layer away from the cells it placed.** -/
theorem stage_apply_of_ne (L : Layout.Data) {n : ℕ} {p : Tile.Geometry.Position 3}
    (h : ∀ m, m < n → cellAt L m ≠ p) : stage L n p = rawSeed L p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stage_succ, Configuration.place_of_ne _ _ (fun hp => h n (by omega) hp.symm)]
      exact ih fun m hm => h m (by omega)

/-- **Every already-scheduled cell carries its canonical tile.** -/
theorem stage_apply_cellAt (L : Layout.Data) {m n : ℕ} (h : m < n) :
    stage L n (cellAt L m) = some (tileAt L m) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge m n with hm | hm
      · rw [stage_succ, Configuration.place_of_ne _ _
          (fun hEq => absurd (cellAt_inj L hEq) (by omega))]
        exact ih hm
      · have hmn : m = n := by omega
        subst hmn
        rw [stage_succ, Configuration.place_same]

/-- **Exactly what a stage contains.** An occupied cell of a stage is a cell of
the launch layer with its own seed tile, or one of the already-scheduled
canonical cells with its own canonical tile. There is no third possibility. -/
theorem stage_occupied (L : Layout.Data) {n : ℕ} {p : Tile.Geometry.Position 3}
    {u : TileType 3 (GluePort Glue)} (h : stage L n p = some u) :
    rawSeed L p = some u ∨ ∃ m, m < n ∧ p = cellAt L m ∧ u = tileAt L m := by
  induction n with
  | zero => exact Or.inl h
  | succ n ih =>
      rw [stage_succ] at h
      by_cases hp : p = cellAt L n
      · subst hp
        rw [Configuration.place_same] at h
        exact Or.inr ⟨n, by omega, rfl, (Option.some.inj h).symm⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        rcases ih h with h1 | ⟨m, hm, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨m, by omega, h2, h3⟩

/-! ## 6. A canonical cell is never a cell of the launch layer

The seed's own vacancy theorems, read at the canonical history: an ordinary
column reads the digit the seed encoded, so its free branch is on the side the
seed deliberately left open, and the sentinel hub is a hub like any other. -/

/-- **Every cell of an ordinary canonical column is vacant in the launch
layer.** This is `Vacancy.vacant_columnCell` at the digit the seed encoded. -/
theorem rawSeed_vacant_colCell (L : Layout.Data) {i : ℕ} (hi : i < L.width)
    (k : Fin 26) : rawSeed L (colCell L i k) = none :=
  vacant_columnCell L hi (outDigit L i) k

/-- **The scheduled cell of any placement up to the sentinel hub is vacant in
the launch layer.** Ordinary columns are covered cell by cell; the last
scheduled cell is the sentinel hub, and the seed fills a hub's doors, never a
hub. -/
theorem rawSeed_vacant_cellAt (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width) :
    rawSeed L (cellAt L n) = none := by
  rcases Nat.lt_or_ge (n / 26) L.width with hi | hi
  · exact rawSeed_vacant_colCell L hi _
  · have hzero : n % 26 = 0 := by omega
    have hw : n / 26 = L.width := by omega
    rw [cellAt, hw, phaseIdx]
    have : (⟨n % 26, Nat.mod_lt _ (by omega)⟩ : Fin 26) = 0 := Fin.ext (by simpa using hzero)
    rw [this, colCell_zero]
    exact vacant_hubCell L L.width

/-- **The next scheduled cell is vacant in its own stage**: it is not a cell of
the launch layer, and the placement counter never schedules a cell twice. -/
theorem stage_vacant_cellAt (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width) :
    stage L n (cellAt L n) = none := by
  rw [stage_apply_of_ne L (fun m hm hEq => absurd (cellAt_inj L hEq) (by omega))]
  exact rawSeed_vacant_cellAt L hn

/-- **Every stage still contains the launch layer**, so the occupancy facts of
`Seed.Vacancy` remain available at every stage. -/
theorem stage_subconfiguration (L : Layout.Data) {n : ℕ}
    (hn : n ≤ 26 * L.width + 1) :
    Configuration.IsSubconfiguration (rawSeed L) (stage L n) := by
  induction n with
  | zero => exact Configuration.isSubconfiguration_refl _
  | succ n ih =>
      intro p a hp
      rw [stage_succ]
      by_cases hq : p = cellAt L n
      · subst hq
        rw [rawSeed_vacant_cellAt L (by omega)] at hp
        exact absurd hp (by simp)
      · rw [Configuration.place_of_ne _ _ hq]
        exact ih (by omega) _ _ hp

/-! ## 7. Every canonical placement is a genuine attachment

The two enabling seams of the construction, and nothing else: a hub is enabled
by the borrow its west neighbour publishes — the seed's start tile at column
zero, the previous column's exit afterwards — and every later phase of a column
is enabled by the intra-column seam of its own history. -/

/-- **The next canonical placement is enabled.** For every stage up to and
including the one that places the end-of-word hub, the scheduled cell and tile
satisfy the system's attachment test in that stage. -/
theorem stage_canAttach_next (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width)
    {st : (system L).State} (hst : st.1 = stage L n) :
    (system L).CanAttach st (cellAt L n) (tileAt L n) := by
  have hvac : st.1 (cellAt L n) = none := by
    rw [hst]; exact stage_vacant_cellAt L hn
  have hlt : n % 26 < 26 := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos (n % 26) with hmod | hmod
  · -- Phase zero: the hub, enabled by the borrow published one lane west.
    have hidx : phaseIdx n = 0 := Fin.ext (by simpa [phaseIdx] using hmod)
    have hcell : cellAt L n = hubCell L (n / 26) := by
      rw [cellAt, hidx, colCell_zero]
    have htile : tileAt L n = roleTile (colRole L (n / 26) 0) := by
      rw [tileAt, hidx, colTile]
    rw [hcell, htile]
    rw [hcell] at hvac
    cases hi : n / 26 with
    | zero =>
        -- Column zero reads the fixed initial borrow off the start tile.
        have hzero : n = 0 := by omega
        have hnb : st.1 (Tile.Geometry.Position.translate west.step (hubCell L 0)) =
            some (roleTile (role L .start)) := by
          rw [hubCell_west, westOfHub_zero, hst, hzero, stage_zero,
            rawSeed_sitePos (s := .start) trivial]
        rw [hi] at hvac
        exact canAttach_intro L (colRole L 0 0) west hvac hnb rfl rfl
    | succ m =>
        -- A later column reads the borrow the previous exit published east.
        have hprev : 26 * m + 25 < n := by omega
        have hnb : st.1 (Tile.Geometry.Position.translate west.step
            (hubCell L (m + 1))) = some (colTile L m 25) := by
          rw [hubCell_west, westOfHub_succ, hst,
            show colCell L m 25 = cellAt L (26 * m + 25) from by
              rw [cellAt_eq L m (show 25 < 26 by omega), fin26_exit],
            stage_apply_cellAt L hprev, tileAt_eq L m (show 25 < 26 by omega),
            fin26_exit]
        rw [hi] at hvac
        refine canAttach_intro L (colRole L (m + 1) 0) west hvac hnb rfl ?_
        rw [west_opposite, colTile, colRole]
        exact (seam_columnBorrow (bit L m) (borrowIn L m)).1
  · -- A later phase of a column, enabled by the intra-column seam of its own
    -- observed digit and incoming borrow.
    have hj25 : n % 26 - 1 < 25 := by omega
    have hidx : phaseIdx n = (⟨n % 26 - 1, hj25⟩ : Fin 25).succ :=
      Fin.ext (by simp [phaseIdx]; omega)
    have hprevcell : cellAt L (n - 1) =
        colCell L (n / 26) (⟨n % 26 - 1, hj25⟩ : Fin 25).castSucc := by
      rw [cellAt]
      congr 1
      · omega
      · exact Fin.ext (by simp [phaseIdx]; omega)
    have hprevtile : tileAt L (n - 1) =
        colTile L (n / 26) (⟨n % 26 - 1, hj25⟩ : Fin 25).castSucc := by
      rw [tileAt]
      congr 1
      · omega
      · exact Fin.ext (by simp [phaseIdx]; omega)
    have hcell : cellAt L n =
        colCell L (n / 26) (⟨n % 26 - 1, hj25⟩ : Fin 25).succ := by rw [cellAt, hidx]
    have htile : tileAt L n =
        roleTile (colRole L (n / 26) (⟨n % 26 - 1, hj25⟩ : Fin 25).succ) := by
      rw [tileAt, hidx, colTile]
    have hstep := colCell_succ L (n / 26) ⟨n % 26 - 1, hj25⟩
    have hgeo : Tile.Geometry.Position.translate
        (phaseStep (bit L (n / 26)) (borrowIn L (n / 26))
          ⟨n % 26 - 1, hj25⟩).opposite.step (cellAt L n) = cellAt L (n - 1) := by
      rw [hcell, hprevcell, ← hstep, Tile.Geometry.Direction.step_opposite,
        Tile.Geometry.Position.translate_neg]
    have hnb : st.1 (Tile.Geometry.Position.translate
        (phaseStep (bit L (n / 26)) (borrowIn L (n / 26))
          ⟨n % 26 - 1, hj25⟩).opposite.step (cellAt L n)) =
        some (tileAt L (n - 1)) := by
      rw [hgeo, hst]
      exact stage_apply_cellAt L (show n - 1 < n by omega)
    rw [htile]
    refine canAttach_intro L (colRole L (n / 26) (⟨n % 26 - 1, hj25⟩ : Fin 25).succ)
      (phaseStep (bit L (n / 26)) (borrowIn L (n / 26))
        ⟨n % 26 - 1, hj25⟩).opposite
      (g := .bodySeam ⟨n % 26 - 1, hj25⟩ (bit L (n / 26)) (borrowIn L (n / 26)))
      hvac hnb ?_ ?_
    · rw [colRole]
      exact (seam_body (bit L (n / 26)) (borrowIn L (n / 26)) ⟨n % 26 - 1, hj25⟩).2
    · rw [hprevtile, Tile.Geometry.Direction.opposite_opposite, colTile, colRole]
      exact (seam_body (bit L (n / 26)) (borrowIn L (n / 26)) ⟨n % 26 - 1, hj25⟩).1

/-! ## 8. The canonical stages are genuinely produced

Not a hypothesised configuration: an explicit chronological placement list whose
every entry is the attachment proved above. -/

/-- The chronological placement scheduled at step `n`. -/
noncomputable def stagePlacement (L : Layout.Data) (n : ℕ) : (system L).Placement :=
  ⟨cellAt L n, tileAt L n⟩

/-- The chronological placement list of the first `n` canonical placements. -/
noncomputable def stagePlacements (L : Layout.Data) (n : ℕ) :
    List ((system L).Placement) := (List.range n).map (stagePlacement L)

/-- **Every canonical stage is genuinely produced from the seed**, by the
explicit chronological run of its own placements. -/
theorem stage_placementRun (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width + 1) :
    ∃ st : (system L).State, st.1 = stage L n ∧
      (system L).PlacementRun (system L).seedState (stagePlacements L n) st := by
  induction n with
  | zero =>
      exact ⟨(system L).seedState, rfl, by
        simpa [stagePlacements] using System.PlacementRun.nil (system L).seedState⟩
  | succ n ih =>
      obtain ⟨st, hst, hrun⟩ := ih (by omega)
      have hattach := stage_canAttach_next L (n := n) (by omega) hst
      refine ⟨(system L).attachState st (cellAt L n) (tileAt L n) hattach, ?_, ?_⟩
      · rw [System.attachState_val, hst, stage_succ]
      · rw [stagePlacements, List.range_succ, List.map_append]
        exact System.PlacementRun.snoc _ hrun hattach rfl

/-- **Every canonical stage is a legal state reachable from the seed.** -/
theorem stage_finiteProduces (L : Layout.Data) {n : ℕ}
    (hn : n ≤ 26 * L.width + 1) :
    ∃ st : (system L).State, st.1 = stage L n ∧
      (system L).FiniteProduces (system L).seedState st := by
  obtain ⟨st, hst, hrun⟩ := stage_placementRun L hn
  exact ⟨st, hst, System.PlacementRun.toFiniteProduces _ hrun⟩

end Seed
end CounterProbe
end Gadgets
end Tile
