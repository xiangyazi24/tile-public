/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Frontier

@[expose] public section


/-!
# The occupancy launch layer of the counter probe

The public interface of the counter probe's seed. The construction itself is
built in eight modules under `CounterProbe/Seed/`; this file is their closure and
states the five dynamic facts the launch layer exists to provide.

```text
Seed/Word.lean       the fixed-width word the seed encodes
Seed/Sites.lean      the cells it occupies, their roles, and the parent tree
Seed/Assembly.lean   the assembly: support partition, finiteness, IsAssembly, Stable 1
Seed/Vacancy.lean    intentional occupancy, and vacancy of everything else
Seed/Launch.lean     the temperature-one System, and the attachment law
Seed/Ports.lean      which face carries which seam, and who consumes it
Seed/Column.lean     the canonical row-zero stages, and that they are produced
Seed/Frontier.lean   the exact growth front of every stage
```

## What the launch layer is

A *virtual row minus one*. The seed writes into the control neighbours of row
zero's hubs exactly what a previous row would have written: for each logical bit
a **guard** filling the outward end-of-word door and a **bump** filling one of
the two micro-`z` reader doors, on the side the digit names; and at the sentinel
column a pair of **blockers** filling *both* reader doors while the outward door
is deliberately left open.

Every blocker's face toward the hub is blank. A door is therefore removed
because its cell is **filled**, never because a glue failed to match — and the
digit is read off *which door stayed vacant*. That is the whole mechanism, and
it is why the seed can encode an arbitrary fixed-width word without any role,
glue or tile being indexed by a width, a value, a row, a bit position or a
coordinate.

## The five dynamic facts

1. `system` — a concrete temperature-one `System 3 Glue` over the fixed finite
   inventory, with this launch layer as its seed.
2. `initial_canAttach_iff` — over an arbitrary position and an arbitrary tile of
   the inventory, the seed enables exactly one attachment: the hub of logical
   bit zero, carrying the fixed initial borrow.
3. `first_branch_canAttach_iff` — after that hub is placed, exactly one
   attachment is enabled: the reader branch in the micro-`z` door the seed left
   vacant, carrying the digit that door names.
4. `hub_impossible_before_exit` and `hub_after_exit_canAttach_iff` — the serial
   handoff, at an arbitrary logical bit: the hub of bit `i + 1` cannot attach at
   any stage before the exit of column `i` is placed, and once that exit is
   placed exactly the hub carrying its outgoing borrow attaches.
5. `sentinel_endpoint_canAttach_iff` — at the sentinel column both bit branches
   are impossible and the end-of-word continuation is the unique enabled
   placement.

Every one of these is proved from the semantic `System.CanAttach`, quantified
over every position of the lattice and every tile of the inventory, and every
for every canonical stage there is a genuine `FiniteProduces` carrying it,
given explicitly by `canonical_stage_produced`.

## Not a transcription

Meunier et al. §4.2.3 gives no seed table, no coordinates and no growth order:
the launch layer is a certified reimplementation of the visual mechanism their
figures describe, and stands on its own proofs. No paper erratum is claimed.

**Residual.** These are statements about row zero of the counter: the launch
layer, the serial reader, and the end-of-word entry. The arithmetic layer's
later rows, the return path and the centre claim are not in scope here.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory

/-! ## 1. Decoding the first placements -/

/-- The placement counter at a multiple of twenty-six is a hub. -/
theorem cellAt_column_hub (L : Layout.Data) (i : ℕ) :
    cellAt L (26 * i) = hubCell L i := by
  rw [cellAt_hub L (show (26 * i) % 26 = 0 by omega),
    show (26 * i) / 26 = i by omega]

/-- The tile placed at a hub is the hub tile of the borrow that column
receives. -/
theorem tileAt_column_hub (L : Layout.Data) (i : ℕ) :
    tileAt L (26 * i) = hubTile (borrowIn L i) := by
  have hval := tileAt_eq L i (show 0 < 26 by omega)
  rw [Nat.add_zero] at hval
  rw [hval]
  rfl

/-- The first placement of the whole probe is hub zero. -/
theorem cellAt_zero (L : Layout.Data) : cellAt L 0 = hubCell L 0 := by
  simpa using cellAt_column_hub L 0

/-- …carrying the fixed initial borrow. -/
theorem tileAt_zero (L : Layout.Data) : tileAt L 0 = hubTile true := by
  simpa using tileAt_column_hub L 0

/-- The second placement is the reader branch of logical bit zero. -/
theorem cellAt_one (L : Layout.Data) : cellAt L 1 = freeDoorCell L 0 := by
  have hval := cellAt_eq L 0 (show 1 < 26 by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at hval
  rw [hval, fin26_one, colCell_one]

/-- …and it is the branch tile of the digit that door names, under the fixed
initial borrow. -/
theorem tileAt_one (L : Layout.Data) :
    tileAt L 1 = roleTile (.bodyPhase 1 (bit L 0) true) := by
  have hval := tileAt_eq L 0 (show 1 < 26 by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at hval
  rw [hval, fin26_one]
  rfl

/-! ## 2. The state after hub zero, and after a completed column

Named so that the classification theorems below can say exactly what the state
they classify contains. -/

/-- **The state after hub zero**: the launch layer with the hub of logical bit
zero placed on it, and nothing else. -/
theorem stage_one_eq (L : Layout.Data) :
    stage L 1 = (rawSeed L).place (hubCell L 0) (hubTile true) := by
  rw [stage_succ, stage_zero, cellAt_zero, tileAt_zero]

/-- **The canonical exit is in the state that follows it.** This is an identity
about the total recursion `stage`: after its formal column `i` is complete, the
exit cell carries the corresponding exit tile. It has physical reachability
content for `i < L.width`, where `canonical_stage_produced` supplies a produced
state. -/
theorem stage_exit_placed (L : Layout.Data) (i : ℕ) :
    stage L (26 * (i + 1)) (colCell L i 25) =
      some (roleTile (.bodyPhase 25 (bit L i) (borrowIn L i))) := by
  have hcell : colCell L i 25 = cellAt L (26 * i + 25) := by
    rw [cellAt_exit L (show (26 * i + 25) % 26 = 25 by omega)]
    congr 1
    omega
  have htile : tileAt L (26 * i + 25) =
      roleTile (.bodyPhase 25 (bit L i) (borrowIn L i)) := by
    rw [tileAt_eq L i (show 25 < 26 by omega), fin26_exit]
    rfl
  rw [hcell, stage_apply_cellAt L (show 26 * i + 25 < 26 * (i + 1) by omega), htile]

/-! ## 3. Gate one: the temperature-one system

`system` is defined in `Seed/Launch.lean`; these are its defining data, and the
fact that every canonical state of row zero is genuinely produced from it. -/

/-- **The probe's system is at temperature one**, over the fixed finite
inventory, seeded by the launch layer. -/
theorem system_is_temperature_one (L : Layout.Data) :
    (system L).TemperatureOne ∧ (system L).tileSet = tileSet ∧
      (system L).seed = rawSeed L := ⟨rfl, rfl, rfl⟩

/-- **Every canonical stage of row zero is genuinely produced from the seed**,
by an explicit chronological run of one-tile attachments. -/
theorem canonical_stage_produced (L : Layout.Data) {n : ℕ}
    (hn : n ≤ 26 * L.width + 1) :
    ∃ st : (system L).State, st.1 = stage L n ∧
      (system L).FiniteProduces (system L).seedState st :=
  stage_finiteProduces L hn

/-! ## 4. Gate two: the exact initial candidates -/

/-- **The exact initial candidate.** For an arbitrary position of the lattice
and an arbitrary tile of the inventory, that tile attaches to the bare launch
layer exactly when the position is the hub of logical bit zero and the tile is
the hub tile of the fixed initial borrow.

Both directions are proved from the semantic `CanAttach`. The uniqueness half is
`Sites.port_positive_occupied` made dynamic: every positive face of the launch
layer points at another occupied cell of the launch layer, with the single
advertised exception of the start tile's east face. -/
theorem initial_canAttach_iff (L : Layout.Data) (p : Tile.Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach (system L).seedState p t ↔
      p = hubCell L 0 ∧ t = hubTile true := by
  rw [stage_canAttach_iff L (n := 0) (by omega) (st := (system L).seedState) rfl p t,
    cellAt_zero, tileAt_zero]

/-! ## 5. Gate three: the vacancy-selected bit branch -/

/-- **The exact candidate after hub zero, and it reads the encoded digit.** Once
the hub of logical bit zero is placed, an arbitrary tile of the inventory
attaches at an arbitrary position exactly when the position is the reader door
the launch layer left vacant and the tile is the branch tile of the digit that
door names.

The digit enters through the *position*: the free door is the micro-`z` cell on
the side opposite the bump, so the two encoded digits select two different
cells — and the branch tiles of the two digits are different tiles. -/
theorem first_branch_canAttach_iff (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L 1) (p : Tile.Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      p = freeDoorCell L 0 ∧ t = roleTile (.bodyPhase 1 (bit L 0) true) := by
  have hw := L.one_le_width
  rw [stage_canAttach_iff L (n := 1) (by omega) hst p t, cellAt_one, tileAt_one]

/-- **The branch is selected by vacancy, on the side the digit names.** The
enabled cell is one micro-`z` step from the hub, away from the bump; the other
micro-`z` door is the one the launch layer filled. -/
theorem first_branch_is_the_vacant_door (L : Layout.Data) :
    freeDoorCell L 0 =
        Tile.Geometry.Position.translate (micro (bit L 0)).step (hubCell L 0) ∧
      bumpCell L 0 =
        Tile.Geometry.Position.translate (bumpSide (bit L 0)).step (hubCell L 0) :=
  ⟨freeDoorCell_eq_translate L 0, bumpCell_eq_translate L 0⟩

/-- **No bond comes from the blocker.** The bump's face toward the hub it blocks
is blank, so the door it fills is removed by occupancy alone. -/
theorem blocked_door_is_blank (b : Bool) :
    port (.seedBump b) (bumpSide b).opposite = none :=
  (blocker_blank_hub_positive b true).2.2.2.2.2.2.2.2.1

/-- **The two encoded digits are genuinely distinguished.** The branch tiles of
the two digits are different tiles, so the classification above really reports
the digit the launch layer encoded rather than a tile common to both. -/
theorem first_branch_distinguishes_digits (borrow : Bool) :
    roleTile (.bodyPhase 1 true borrow) ≠ roleTile (.bodyPhase 1 false borrow) :=
  bodyPhase_live_bit 1 rfl borrow

/-- **Nothing attaches in the blocked door.** It is filled by the launch
layer's bump. -/
theorem no_attach_in_blocked_door (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L 1) (t : TileType 3 (GluePort Glue)) :
    ¬ (system L).CanAttach st (bumpCell L 0) t := by
  intro hattach
  obtain ⟨hp, -⟩ := (first_branch_canAttach_iff L hst _ t).mp hattach
  rw [bumpCell, freeDoorCell] at hp
  have := congrFun (Frame.frameEmbed_injective L hp) 2
  simp only [Layout.pt_two] at this
  exact Geometry.signOf_ne_zero (bit L 0) (by omega)

/-! ## 6. Gate four: the serial handoff, at an arbitrary logical bit -/

/-- **A later hub cannot attach before the exit that feeds it.** At every stage
of the canonical growth up to and including the last cell before the exit of
column `i`, no tile of the inventory attaches at the hub of logical bit `i + 1`.

The hub's own outward door and one reader door are filled by the launch layer,
whose faces toward it are blank; its remaining neighbours belong to column
`i + 1` itself, which does not exist yet; and the borrow chain — the only label
that hub reads — is published by the exit of column `i` alone. These physical
facts are packaged by `stage_canAttach_iff`, which the proof below instantiates.
-/
theorem hub_impossible_before_exit (L : Layout.Data) {i n : ℕ} (hi : i < L.width)
    (hn : n ≤ 26 * i + 25) {st : (system L).State} (hst : st.1 = stage L n)
    (t : TileType 3 (GluePort Glue)) :
    ¬ (system L).CanAttach st (hubCell L (i + 1)) t := by
  intro hattach
  obtain ⟨hp, -⟩ :=
    (stage_canAttach_iff L (show n ≤ 26 * L.width by omega) hst _ t).mp hattach
  have hEq : cellAt L (26 * (i + 1)) = cellAt L n := by
    rw [cellAt_column_hub L (i + 1), ← hp]
  have := cellAt_inj L hEq
  omega

/-- **After the canonical exit, exactly the hub carrying its outgoing borrow
attaches.** For an arbitrary position and an arbitrary tile of the inventory, in
the state that has just completed column `i`, the enabled placement is exactly
the hub of logical bit `i + 1` carrying `outBorrow` of the digit column `i`
observed and the borrow it received — that is, `Binary.subtractBit`
definitionally, never a chosen parameter.

Together with `hub_impossible_before_exit` this is the serial handoff: state
crosses a column boundary through the borrow chain and through nothing else,
and it does so exactly once, at exactly the right time. -/
theorem hub_after_exit_canAttach_iff (L : Layout.Data) {i : ℕ}
    (hi : i + 1 ≤ L.width) {st : (system L).State}
    (hst : st.1 = stage L (26 * (i + 1))) (p : Tile.Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      p = hubCell L (i + 1) ∧ t = hubTile (outBorrow (bit L i) (borrowIn L i)) := by
  rw [stage_canAttach_iff L (show 26 * (i + 1) ≤ 26 * L.width by omega) hst p t,
    cellAt_column_hub L (i + 1), tileAt_column_hub L (i + 1)]
  rfl

/-- **The serial order is forced.** Because exactly one placement is enabled at
each canonical stage, every one-tile step out of a canonical stage lands on the
next one. The reader is serial as a matter of physics, not of scheduling: no
fairness assumption and no terminality hypothesis is used anywhere. -/
theorem serial_order_forced (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width)
    {st st' : (system L).State} (hst : st.1 = stage L n)
    (hstep : (system L).OneStep st st') : st'.1 = stage L (n + 1) :=
  stage_oneStep_unique L hn hst hstep

/-! ## 7. Gate five: the sentinel column -/

/-- **The end-of-word hub is reached by the same serial handoff.** The sentinel
column's hub is the placement that follows the exit of the last ordinary
column. -/
theorem sentinel_hub_canAttach_iff (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L (26 * L.width)) (p : Tile.Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      p = hubCell L L.width ∧ t = hubTile (borrowIn L L.width) := by
  rw [stage_canAttach_iff L (le_refl _) hst p t, cellAt_column_hub L L.width,
    tileAt_column_hub L L.width]

/-- **The sentinel classifier.** At the end-of-word column, an arbitrary tile of
the inventory attaches at an arbitrary position exactly when the position is the
sentinel hub's outward door and the tile is the end-of-word head carrying the
borrow that hub received.

This classifies the sentinel *state*: it does not merely exhibit one end-of-word
route, it proves that no other placement of any tile anywhere is enabled. -/
theorem sentinel_endpoint_canAttach_iff (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L (26 * L.width + 1)) (p : Tile.Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      p = doorCell L L.width ∧
        t = roleTile (.headPhase 0 (borrowIn L L.width)) :=
  sentinel_canAttach_iff L hst p t

/-- **Both bit branches are impossible at the sentinel.** The two micro-`z`
reader doors of the end-of-word hub are filled by the launch layer's sentinel
blockers, so neither of them admits any tile at all. -/
theorem sentinel_no_micro_branch (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L (26 * L.width + 1)) (s : Bool)
    (t : TileType 3 (GluePort Glue)) :
    ¬ (system L).CanAttach st (sentinelCell L s) t := by
  intro hattach
  obtain ⟨hp, -⟩ := (sentinel_canAttach_iff L hst _ t).mp hattach
  exact doorCell_ne_sentinelCell L s hp.symm

/-- A reader branch and an end-of-word head are different tiles: the branch
reads an intra-column seam where the head reads the end-of-word door. Decided on
the constant wiring table alone. -/
theorem branch_ne_head (b borrow borrow' : Bool) :
    roleTile (.bodyPhase 1 b borrow) ≠ roleTile (.headPhase 0 borrow') := by
  revert b borrow borrow'
  decide

/-- **No reader branch attaches anywhere at the sentinel.** Not only are the two
door cells blocked: the branch tile of a column that observed a digit is not the
tile the sentinel state enables, so no reader continuation is available at any
position whatever. -/
theorem sentinel_no_reader_tile (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L (26 * L.width + 1)) (b borrow : Bool)
    (p : Tile.Geometry.Position 3) :
    ¬ (system L).CanAttach st p (roleTile (.bodyPhase 1 b borrow)) := by
  intro hattach
  obtain ⟨-, ht⟩ := (sentinel_canAttach_iff L hst p _).mp hattach
  exact branch_ne_head b borrow (borrowIn L L.width) ht

/-- **The end-of-word continuation is enabled**, at the door the sentinel arms
were routed around. -/
theorem sentinel_eow_enabled (L : Layout.Data) {st : (system L).State}
    (hst : st.1 = stage L (26 * L.width + 1)) :
    (system L).CanAttach st (doorCell L L.width)
      (roleTile (.headPhase 0 (borrowIn L L.width))) :=
  (sentinel_canAttach_iff L hst _ _).mpr ⟨rfl, rfl⟩

/-! ## 8. The first physical end-of-word continuation -/

/-- The actual first EOW placement after the row-zero sentinel hub. -/
noncomputable def sentinelEowPlacement (L : Layout.Data) :
    (system L).Placement :=
  ⟨doorCell L L.width,
    roleTile (.headPhase 0 (borrowIn L L.width))⟩

/-- Arithmetic companion to the first physical return step.  For positive
input the row-zero word decrements to the arithmetic row-one word; no physical
row-one claim is made here. -/
theorem seed_word_subtractOne_rowOne
    (L : Layout.Data) (hpos : 0 < L.initial) :
    Binary.subtractOne (word L) =
      some (Binary.rowWord L.width L.initial 1) := by
  rw [word_eq_rowWord]
  simpa using
    (Binary.subtractOne_rowWord
      (width := L.width) (h := L.initial) (r := 0)
      L.initial_lt hpos)

/-- The canonical row-zero run reaches the sentinel hub and then performs the
real first EOW-head attachment in the same `Seed.system L`.  The endpoint is
not asserted to be a complete row-one frame. -/
theorem rowZero_eowHead_transition
    (L : Layout.Data) (hpos : 0 < L.initial) :
    ∃ before finish : (system L).State,
      before.1 = stage L (26 * L.width + 1) ∧
      (system L).CanAttach before
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile ∧
      (system L).OneStep before finish ∧
      (system L).PlacementRun (system L).seedState
        (stagePlacements L (26 * L.width + 1) ++
          [sentinelEowPlacement L]) finish ∧
      (system L).FiniteProduces (system L).seedState finish ∧
      finish.1 = before.1.place
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile ∧
      Binary.subtractOne (word L) =
        some (Binary.rowWord L.width L.initial 1) := by
  obtain ⟨before, hbefore, hrun⟩ :=
    stage_placementRun L (n := 26 * L.width + 1) (by omega)
  have henabled :
      (system L).CanAttach before
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile := by
    simpa [sentinelEowPlacement] using
      sentinel_eow_enabled L hbefore
  let finish : (system L).State :=
    (system L).attachState before
      (sentinelEowPlacement L).position
      (sentinelEowPlacement L).tile henabled
  have hstep : (system L).OneStep before finish := by
    simpa [finish] using
      (system L).canAttach_oneStep before
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile henabled
  have hrun' :
      (system L).PlacementRun (system L).seedState
        (stagePlacements L (26 * L.width + 1) ++
          [sentinelEowPlacement L]) finish := by
    exact System.PlacementRun.snoc _ hrun henabled rfl
  have hfinish :
      finish.1 = before.1.place
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile := by
    simpa [finish] using
      (system L).attachState_val before
        (sentinelEowPlacement L).position
        (sentinelEowPlacement L).tile henabled
  exact ⟨before, finish, hbefore, henabled, hstep, hrun',
    System.PlacementRun.toFiniteProduces _ hrun', hfinish,
    seed_word_subtractOne_rowOne L hpos⟩

end Seed
end CounterProbe
end Gadgets
end Tile
