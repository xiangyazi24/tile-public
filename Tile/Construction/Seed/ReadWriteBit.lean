/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.CheckedPlacementRun
import Tile.ATAM.Frontier
import Tile.ATAM.SingletonRoot
import Tile.Checker.ExactSuccessor
import Tile.Gadgets.Footprint
import Tile.Construction.Seed.Alphabet
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Aesop

/-!
This file proves the scoped File 3 replacement contract.  Its two coordinate
fixtures are chosen realizations of the paper's geometric-bit mechanism, not a
literal refinement of Figures 8--10 or an embedding into the final universal
platform.  The source-underdetermined causal seam is completed by one explicitly
recorded, target-independent completion-glue gate.  That gate is an
implementation refinement, not a mechanism stated in the paper.

# Source-constrained chronology-safe read/write bit

The gadget has two geometric modes but one literal fixed tile inventory.

For both modes a single-tile-wide writer starts in plane `z = 0`, steps up to
`z = 1`, crosses, and descends back to `z = 0` to place one common blocker tile.
The blocker is itself the final writer tile.  It exposes the one glue
`Glue.complete`; the common reader entrance consumes that glue.  Therefore the
reader cannot begin before the blocker exists.

The common completion glue is bit-neutral.  The two modes differ in their
writer geometry and in the reader return direction induced after the common
entry follows that geometry; no mode-specific release glue supplies the bit:

* mode `zero` places the blocker in the upper branch cell, then the reader
  reaches the branch point and can grow only downward;
* mode `one` mirrors the construction, places the same blocker tile in the
  lower branch cell, then the reader can grow only upward.

Blocking is occupancy.  The losing branch theorem below never appeals to a
mismatch.  It unfolds the vacancy conjunct of `System.CanAttach`, rewrites the
blocked target by the already-present blocker tile, and derives contradiction.
A separate legal, stable, same-inventory counterfactual retains the reader
entry, return, and branch but omits the blocker; both branch tiles attach there.
That state is also proved not producible from the original singleton seed, so
the negative control is not hidden behind an unreachable production premise.

The scheduler argument is not inferred from the advertised chronology.  For
all nine finite stages, `candidateSet_eq_expected` is backed by kernel reduction
of the complete semantic `CanAttach` scan over the whole fixed inventory.  The
scan is complete because positive-temperature attachment has an occupied
neighbour, and every occupied stage cell is one of the finite designed cells.
Consequently every finite production is one of those nine stages.  This yields
`chronology_invariant_oneStep`, an invariant-preservation theorem for every
single attachment from every reachable prefix.  The omega half of
`blocker_before_reader_all_interleavings` uses finite birth of the reader tile
and persistence into the pointwise limit.

The completion repair costs exactly one glue class, recorded by
`completionGlue_card`.  It is target-independent.

The two mode-dependent singleton seeds below are proof harnesses establishing
local non-vacuity under the same inventory.  They are not the paper's data
delivery mechanism.  Later word composition must replace them with a serial
upstream handoff and passive future fixtures.

## UNPROVED statements

**UNPROVED -- literal Figure 8--10 refinement.**  The paper supplies pictures
and an ordering narrative but no literal tile table or exact coordinates.  The
statement still open is: the specific source drawings, if completed to an aTAM
tile table, refine this certified two-mode contract tile-for-tile.

**DISCHARGED (2026-09-19) -- arbitrary word composition.**  File 4 exists: the
41-module `Tile.Construction.Seed.ReadWriteWord*` family, with `ReadWriteWordGate.paperReadWriteWord`
as its gate.  Its inventory is `Tile.Construction.Seed.ReadWriteWordFixture.scopedWordStock`, 44 values
with no word parameter.  One wording boundary remains recorded rather than
repaired: the composition realized there is an east-going serial chain at stride
eight, not the back-and-forth zig-zag this comment originally promised.

**DISCHARGED (2026-09-19) -- contextual restart and passive future copies.**
`ReadWriteWordFrontier.preparedSeed_future_passive` and
`indexedCellStart_future_passive` prove that every not-yet-reached copy admits no
attachment at any handoff state, by coordinate rather than by a per-copy label.
`ReadWriteWordFrontier.word_frontier` gives the exact whole-lattice frontier at
every producible state, and `systemNE_no_omegaProduces` shows the composed system
has no omega productions, so `word_terminal_complete` gives liveness in the
universal form.  The composed system does not union independently live singleton
seeds; it uses the word-length prepared seed fixture.

**UNPROVED -- final-platform embedding.**  The later paper-path files must prove
that translated/rotated copies of this local atom coexist with the eventual
counter, competition, return, output and seed roles in one final fixed
inventory without introducing any additional `CanAttach` event in this
footprint.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ReadWriteBit

open Tile.ATAM
open Tile.Geometry

abbrev Position3 := Geometry.Position 3

/-! ## Modes and directions -/

set_option backward.isDefEq.respectTransparency false in
inductive BitMode where
  | zero
  | one
  deriving DecidableEq, Fintype, Repr

/-- Positive x. -/
def xp : Direction 3 := ⟨0, .positive⟩

/-- Negative x. -/
def xm : Direction 3 := ⟨0, .negative⟩

/-- Positive y. -/
def yp : Direction 3 := ⟨1, .positive⟩

/-- Negative y. -/
def ym : Direction 3 := ⟨1, .negative⟩

/-- Positive z. -/
def zp : Direction 3 := ⟨2, .positive⟩

/-- Negative z. -/
def zm : Direction 3 := ⟨2, .negative⟩

/-! ## The read/write summand of the shared fixed alphabet -/

abbrev Glue := Tile.Construction.Seed.Alphabet.Glue
abbrev Role := Tile.Construction.Seed.Alphabet.ReadWriteRole

namespace Glue

abbrev w0a : Glue := .readWrite .w0a
abbrev w0b : Glue := .readWrite .w0b
abbrev w0c : Glue := .readWrite .w0c
abbrev w1a : Glue := .readWrite .w1a
abbrev w1b : Glue := .readWrite .w1b
abbrev w1c : Glue := .readWrite .w1c
abbrev blockIn : Glue := .readWrite .blockIn
abbrev complete : Glue := .readWrite .complete
abbrev r0a : Glue := .readWrite .r0a
abbrev r0b : Glue := .readWrite .r0b
abbrev r1a : Glue := .readWrite .r1a
abbrev r1b : Glue := .readWrite .r1b
abbrev u0 : Glue := .readWrite .u0
abbrev d0 : Glue := .readWrite .d0
abbrev u1 : Glue := .readWrite .u1
abbrev d1 : Glue := .readWrite .d1

end Glue

/-- The evolving shared glue carrier contains 98 preserved identities, the 16
identities of this bit atom, 17 fixed word-handoff identities, and one private
fixture-bond identity. -/
theorem glue_card : Fintype.card Glue = 132 := Tile.Construction.Seed.Alphabet.glue_card

/-- The role carrier is literally fixed. -/
theorem role_card : Fintype.card Role = 18 := Tile.Construction.Seed.Alphabet.readWriteRole_card

/-- The chronology repair adds one distinguished completion class. -/
def completionGlueSet : Finset Glue := {.complete}

/-- Exactly one completion-glue class is used. -/
theorem completionGlue_card : completionGlueSet.card = 1 := by decide

/-- Unit-strength standard aTAM glue physics. -/
def physics : GluePhysics Glue := Tile.Construction.Seed.Alphabet.physics

@[simp]
theorem physics_strength (glue : Glue) : physics.strength glue = 1 := rfl

/-- The one fixed tile table shared by both bit values. -/
def tile : Role → TileType 3 (GluePort Glue)
  | .root0 => fun e =>
      if e = zp then some .w0a else none
  | .rise0 => fun e =>
      if e = zm then some .w0a
      else if e = xm then some .w0b
      else none
  | .turn0 => fun e =>
      if e = xp then some .w0b
      else if e = ym then some .w0c
      else none
  | .preBlock0 => fun e =>
      if e = yp then some .w0c
      else if e = zm then some .blockIn
      else none
  | .root1 => fun e =>
      if e = zp then some .w1a else none
  | .rise1 => fun e =>
      if e = zm then some .w1a
      else if e = xm then some .w1b
      else none
  | .turn1 => fun e =>
      if e = xp then some .w1b
      else if e = yp then some .w1c
      else none
  | .preBlock1 => fun e =>
      if e = ym then some .w1c
      else if e = zm then some .blockIn
      else none
  | .blocker => fun e =>
      if e = zp then some .blockIn
      else if e = xp then some .complete
      else none
  | .entry => fun e =>
      if e = xm then some .complete
      else if e = ym then some .r0a
      else if e = yp then some .r1a
      else none
  | .return0 => fun e =>
      if e = yp then some .r0a
      else if e = xm then some .r0b
      else none
  | .return1 => fun e =>
      if e = ym then some .r1a
      else if e = xm then some .r1b
      else none
  | .branch0 => fun e =>
      if e = xp then some .r0b
      else if e = yp then some .u0
      else if e = ym then some .d0
      else none
  | .branch1 => fun e =>
      if e = xp then some .r1b
      else if e = yp then some .u1
      else if e = ym then some .d1
      else none
  | .up0 => fun e =>
      if e = ym then some .u0 else none
  | .down0 => fun e =>
      if e = yp then some .d0 else none
  | .up1 => fun e =>
      if e = ym then some .u1 else none
  | .down1 => fun e =>
      if e = yp then some .d1 else none

/-- Distinct role names give distinct six-faced tile values. -/
theorem tile_injective : Function.Injective tile := by decide

/-- Complete fixed physical inventory. -/
def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  Finset.univ.image tile

@[simp]
theorem tile_mem_tileSet (role : Role) : tile role ∈ tileSet := by
  exact Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

/-- The complete physical inventory has exactly eighteen tile values. -/
theorem tileSet_card : tileSet.card = 18 := by decide

/-! ## Mode-dependent role names -/

/-- Root role of one mode. -/
def rootRole : BitMode → Role
  | .zero => .root0
  | .one => .root1

/-- First elevated writer role. -/
def riseRole : BitMode → Role
  | .zero => .rise0
  | .one => .rise1

/-- Horizontal elevated writer role. -/
def turnRole : BitMode → Role
  | .zero => .turn0
  | .one => .turn1

/-- Last elevated writer role immediately above the blocker. -/
def preBlockRole : BitMode → Role
  | .zero => .preBlock0
  | .one => .preBlock1

/-- Reader return role. -/
def returnRole : BitMode → Role
  | .zero => .return0
  | .one => .return1

/-- Reader branch-point role. -/
def branchRole : BitMode → Role
  | .zero => .branch0
  | .one => .branch1

/-- Surviving branch role. -/
def liveRole : BitMode → Role
  | .zero => .down0
  | .one => .up1

/-- Losing branch role, whose target is occupied by the blocker. -/
def blockedRole : BitMode → Role
  | .zero => .up0
  | .one => .down1

/-! ## Concrete 3D geometry -/

/-- Cartesian lattice point. -/
def pt (x y z : ℤ) : Position3 := ![x, y, z]

/-- Writer root. -/
def rootPosition : BitMode → Position3
  | .zero => pt 2 2 0
  | .one => pt 2 (-2) 0

/-- First writer cell, one plane above the root. -/
def risePosition : BitMode → Position3
  | .zero => pt 2 2 1
  | .one => pt 2 (-2) 1

/-- Elevated horizontal turn. -/
def turnPosition : BitMode → Position3
  | .zero => pt 1 2 1
  | .one => pt 1 (-2) 1

/-- Elevated cell immediately above the eventual blocker. -/
def preBlockPosition : BitMode → Position3
  | .zero => pt 1 1 1
  | .one => pt 1 (-1) 1

/-- Upper branch coordinate. -/
def upPosition : Position3 := pt 1 1 0

/-- Lower branch coordinate. -/
def downPosition : Position3 := pt 1 (-1) 0

/-- Geometric blocker coordinate.  The same blocker role occupies different
branch cells in the two modes. -/
def blockerPosition : BitMode → Position3
  | .zero => upPosition
  | .one => downPosition

/-- Common reader-entry role, placed east of the completed blocker. -/
def entryPosition : BitMode → Position3
  | .zero => pt 2 1 0
  | .one => pt 2 (-1) 0

/-- Reader return cell shared geometrically by both modes. -/
def returnPosition : Position3 := pt 2 0 0

/-- Common branch point. -/
def branchPosition : Position3 := pt 1 0 0

/-- Surviving branch coordinate. -/
def livePosition : BitMode → Position3
  | .zero => downPosition
  | .one => upPosition

/-- The writer really rises into the third dimension and later descends. -/
theorem writer_3d_steps (mode : BitMode) :
    Position.translate zp.step (rootPosition mode) = risePosition mode ∧
      Position.translate zm.step (preBlockPosition mode) = blockerPosition mode := by
  cases mode <;> decide

/-- The completed blocker exposes the reader handoff one horizontal step away. -/
theorem blocker_to_entry (mode : BitMode) :
    Position.translate xp.step (blockerPosition mode) = entryPosition mode := by
  cases mode <;> decide

/-- The intended return cell is one step past the entry in the mode-specific
backtracking direction. -/
theorem entry_to_return (mode : BitMode) :
    (match mode with
      | .zero => Position.translate ym.step (entryPosition mode)
      | .one => Position.translate yp.step (entryPosition mode)) = returnPosition := by
  cases mode <;> decide

/-- The return path reaches the common branch point by moving west. -/
theorem return_to_branch :
    Position.translate xm.step returnPosition = branchPosition := by decide

set_option backward.isDefEq.respectTransparency false in
/-- Every designed cell is named by one finite slot. -/
inductive PositionSlot where
  | root | rise | turn | preBlock | blocker | entry | ret | branch | live
  deriving DecidableEq, Fintype, Repr

/-- Coordinates of the nine cells actually occupied by a complete run. -/
def slotPosition (mode : BitMode) : PositionSlot → Position3
  | .root => rootPosition mode
  | .rise => risePosition mode
  | .turn => turnPosition mode
  | .preBlock => preBlockPosition mode
  | .blocker => blockerPosition mode
  | .entry => entryPosition mode
  | .ret => returnPosition
  | .branch => branchPosition
  | .live => livePosition mode

/-- All nine mode cells are distinct. -/
theorem slotPosition_injective (mode : BitMode) :
    Function.Injective (slotPosition mode) := by
  cases mode <;> decide

/-- Finite designed cell set. -/
def modePositions (mode : BitMode) : Finset Position3 :=
  Finset.univ.image (slotPosition mode)

/-- Finite protected body exported for contextual composition.  Its derived
collar and escape ring contain every attachment view that a later word proof
must keep unchanged except at an explicitly authorized handoff. -/
def footprint (mode : BitMode) : Tile.Gadgets.Footprint 3 :=
  ⟨modePositions mode⟩

/-- Complete finite scan associated with the protected bit footprint. -/
def protectedRegion (mode : BitMode) : Finset Position3 :=
  (footprint mode).scanned

@[simp]
theorem footprint_core (mode : BitMode) :
    (footprint mode).core = modePositions mode := rfl

/-- The mode really uses nine different lattice cells. -/
theorem modePositions_card (mode : BitMode) : (modePositions mode).card = 9 := by
  rw [modePositions, Finset.card_image_of_injective _ (slotPosition_injective mode)]
  decide

/-- Each slot is in the designed set. -/
theorem slot_mem_modePositions (mode : BitMode) (slot : PositionSlot) :
    slotPosition mode slot ∈ modePositions mode := by
  exact Finset.mem_image.mpr ⟨slot, Finset.mem_univ _, rfl⟩

/-- Six-plane paper slice. -/
def InSixPlanes (position : Position3) : Prop :=
  0 ≤ position 2 ∧ position 2 < 6

/-- Every cell used by either bit mode stays in the paper's six-plane slice. -/
theorem all_used_positions_in_six_planes
    (mode : BitMode) (slot : PositionSlot) :
    InSixPlanes (slotPosition mode slot) := by
  have hz : slotPosition mode slot 2 = 0 ∨ slotPosition mode slot 2 = 1 := by
    cases mode <;> cases slot <;> decide
  rcases hz with hz | hz <;> simp [InSixPlanes, hz]

/-- More specifically, this atom uses only `z = 0` and `z = 1`. -/
theorem all_used_positions_in_L0
    (mode : BitMode) (slot : PositionSlot) :
    slotPosition mode slot 2 = 0 ∨ slotPosition mode slot 2 = 1 := by
  cases mode <;> cases slot <;> decide

/-! ## Two seeds, one literal inventory -/

/-- Singleton seed for one geometric bit mode. -/
def seed (mode : BitMode) : RawAssembly 3 (GluePort Glue) :=
  System.SingletonRoot.raw (rootPosition mode) (tile (rootRole mode))

/-- Temperature-one system.  The two modes differ only in the singleton seed;
physics and the complete physical inventory are identical. -/
def system (mode : BitMode) : System 3 Glue where
  glue := physics
  tileSet := tileSet
  seed := seed mode
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [seed, System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro position candidate hcandidate
    by_cases hposition : position = rootPosition mode
    · subst position
      have htile : tile (rootRole mode) = candidate :=
        Configuration.value_unique
          (System.SingletonRoot.raw_root (rootPosition mode) (tile (rootRole mode)))
          hcandidate
      subst candidate
      exact tile_mem_tileSet (rootRole mode)
    · change System.SingletonRoot.raw (rootPosition mode) (tile (rootRole mode))
        position = some candidate at hcandidate
      rw [System.SingletonRoot.raw_of_ne (tile (rootRole mode)) hposition] at hcandidate
      contradiction
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected
      physics.interactionLaw (rootPosition mode) (tile (rootRole mode)))

@[simp]
theorem system_temperature (mode : BitMode) : (system mode).temperature = 1 := rfl

@[simp]
theorem system_glue (mode : BitMode) : (system mode).glue = physics := rfl

@[simp]
theorem system_tileSet (mode : BitMode) : (system mode).tileSet = tileSet := rfl

@[simp]
theorem system_seed (mode : BitMode) : (system mode).seed = seed mode := rfl

/-- The two bit values really use the same fixed tile inventory. -/
theorem same_fixed_tileSet :
    (system .zero).tileSet = (system .one).tileSet := rfl

/-- They also use the same glue physics. -/
theorem same_fixed_physics :
    (system .zero).glue = (system .one).glue := rfl

/-! ## Checked chronology and canonical prefix states -/

/-! ### Concrete placements -/

def risePlacement (mode : BitMode) : (system mode).Placement :=
  ⟨risePosition mode, tile (riseRole mode)⟩

def turnPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨turnPosition mode, tile (turnRole mode)⟩

def preBlockPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨preBlockPosition mode, tile (preBlockRole mode)⟩

def blockerPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨blockerPosition mode, tile .blocker⟩

def entryPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨entryPosition mode, tile .entry⟩

def returnPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨returnPosition, tile (returnRole mode)⟩

def branchPlacement (mode : BitMode) : (system mode).Placement :=
  ⟨branchPosition, tile (branchRole mode)⟩

def livePlacement (mode : BitMode) : (system mode).Placement :=
  ⟨livePosition mode, tile (liveRole mode)⟩

def writerPlacements (mode : BitMode) : List (system mode).Placement :=
  [risePlacement mode, turnPlacement mode, preBlockPlacement mode,
    blockerPlacement mode]

def readerPlacements (mode : BitMode) : List (system mode).Placement :=
  [entryPlacement mode, returnPlacement mode, branchPlacement mode,
    livePlacement mode]

def fullPlacements (mode : BitMode) : List (system mode).Placement :=
  writerPlacements mode ++ readerPlacements mode

theorem checked_stock (mode : BitMode) :
    System.placementTileSet (system mode) (fullPlacements mode) ⊆
      (system mode).tileSet := by
  cases mode <;> decide

theorem checked_chronology (mode : BitMode) :
    System.rawChronologyB (system mode) (system mode).seedState.1
      (fullPlacements mode) = true := by
  cases mode <;> decide

theorem checked_path (mode : BitMode) :
    System.placementTileSet (system mode) (fullPlacements mode) ⊆
        (system mode).tileSet ∧
      System.rawChronologyB (system mode) (system mode).seedState.1
        (fullPlacements mode) = true :=
  ⟨checked_stock mode, checked_chronology mode⟩

theorem exists_full_run (mode : BitMode) :
    ∃ finish : (system mode).State,
      (system mode).PlacementRun (system mode).seedState
        (fullPlacements mode) finish :=
  (System.checkedPlacementRun_iff (system mode) (system mode).seedState
    (fullPlacements mode)).mp (checked_path mode)

noncomputable def finalState (mode : BitMode) : (system mode).State :=
  (exists_full_run mode).choose

theorem full_run (mode : BitMode) :
    (system mode).PlacementRun (system mode).seedState
      (fullPlacements mode) (finalState mode) :=
  (exists_full_run mode).choose_spec

theorem full_run_checked (mode : BitMode) :
    System.placementTileSet (system mode) (fullPlacements mode) ⊆
        (system mode).tileSet ∧
      System.rawChronologyB (system mode) (system mode).seedState.1
        (fullPlacements mode) = true :=
  checked_path mode

/-! ### The nine exact prefix states -/

set_option backward.isDefEq.respectTransparency false in
inductive Stage where
  | beforeRise
  | beforeTurn
  | beforePreBlock
  | beforeBlock
  | beforeEntry
  | beforeReturn
  | beforeBranch
  | beforeOutput
  | done
  deriving DecidableEq, Fintype, Repr

def prefixPlacements (mode : BitMode) : Stage → List (system mode).Placement
  | .beforeRise => []
  | .beforeTurn => [risePlacement mode]
  | .beforePreBlock => [risePlacement mode, turnPlacement mode]
  | .beforeBlock =>
      [risePlacement mode, turnPlacement mode, preBlockPlacement mode]
  | .beforeEntry => writerPlacements mode
  | .beforeReturn => writerPlacements mode ++ [entryPlacement mode]
  | .beforeBranch =>
      writerPlacements mode ++ [entryPlacement mode, returnPlacement mode]
  | .beforeOutput =>
      writerPlacements mode ++
        [entryPlacement mode, returnPlacement mode, branchPlacement mode]
  | .done => fullPlacements mode

def suffixPlacements (mode : BitMode) : Stage → List (system mode).Placement
  | .beforeRise => fullPlacements mode
  | .beforeTurn =>
      [turnPlacement mode, preBlockPlacement mode, blockerPlacement mode,
        entryPlacement mode, returnPlacement mode, branchPlacement mode,
        livePlacement mode]
  | .beforePreBlock =>
      [preBlockPlacement mode, blockerPlacement mode, entryPlacement mode,
        returnPlacement mode, branchPlacement mode, livePlacement mode]
  | .beforeBlock =>
      [blockerPlacement mode, entryPlacement mode, returnPlacement mode,
        branchPlacement mode, livePlacement mode]
  | .beforeEntry => readerPlacements mode
  | .beforeReturn =>
      [returnPlacement mode, branchPlacement mode, livePlacement mode]
  | .beforeBranch => [branchPlacement mode, livePlacement mode]
  | .beforeOutput => [livePlacement mode]
  | .done => []

@[simp]
theorem prefix_append_suffix (mode : BitMode) (stage : Stage) :
    prefixPlacements mode stage ++ suffixPlacements mode stage =
      fullPlacements mode := by
  cases stage <;> rfl

theorem exists_stage_split (mode : BitMode) (stage : Stage) :
    ∃ middle : (system mode).State,
      (system mode).PlacementRun (system mode).seedState
        (prefixPlacements mode stage) middle ∧
      (system mode).PlacementRun middle
        (suffixPlacements mode stage) (finalState mode) := by
  have run :
      (system mode).PlacementRun (system mode).seedState
        (prefixPlacements mode stage ++ suffixPlacements mode stage)
        (finalState mode) := by
    rw [prefix_append_suffix]
    exact full_run mode
  exact System.PlacementRun.splitAppend (system mode)
    (prefixPlacements mode stage) (suffixPlacements mode stage) run

noncomputable def stateAt (mode : BitMode) (stage : Stage) :
    (system mode).State :=
  (exists_stage_split mode stage).choose

theorem prefix_run (mode : BitMode) (stage : Stage) :
    (system mode).PlacementRun (system mode).seedState
      (prefixPlacements mode stage) (stateAt mode stage) :=
  (exists_stage_split mode stage).choose_spec.1

theorem suffix_run (mode : BitMode) (stage : Stage) :
    (system mode).PlacementRun (stateAt mode stage)
      (suffixPlacements mode stage) (finalState mode) :=
  (exists_stage_split mode stage).choose_spec.2

theorem stateAt_beforeRise_eq_seedState (mode : BitMode) :
    stateAt mode .beforeRise = (system mode).seedState := by
  apply (System.PlacementRun.nil_iff (system mode)
    (system mode).seedState (stateAt mode .beforeRise)).mp
  simpa [prefixPlacements] using prefix_run mode .beforeRise

noncomputable def s1 (mode : BitMode) : (system mode).State := stateAt mode .beforeTurn
noncomputable def s2 (mode : BitMode) : (system mode).State := stateAt mode .beforePreBlock
noncomputable def s3 (mode : BitMode) : (system mode).State := stateAt mode .beforeBlock
noncomputable def s4 (mode : BitMode) : (system mode).State := stateAt mode .beforeEntry
noncomputable def s5 (mode : BitMode) : (system mode).State := stateAt mode .beforeReturn
noncomputable def s6 (mode : BitMode) : (system mode).State := stateAt mode .beforeBranch
noncomputable def s7 (mode : BitMode) : (system mode).State := stateAt mode .beforeOutput
noncomputable def s8 (mode : BitMode) : (system mode).State := stateAt mode .done

private theorem head_canAttach
    {mode : BitMode} {before finish : (system mode).State}
    {placement : (system mode).Placement}
    {rest : List (system mode).Placement}
    (run : (system mode).PlacementRun before (placement :: rest) finish) :
    (system mode).CanAttach before placement.position placement.tile := by
  cases run with
  | cons enabled _ => exact enabled

def nextPlacement (mode : BitMode) : Stage → (system mode).Placement
  | .beforeRise => risePlacement mode
  | .beforeTurn => turnPlacement mode
  | .beforePreBlock => preBlockPlacement mode
  | .beforeBlock => blockerPlacement mode
  | .beforeEntry => entryPlacement mode
  | .beforeReturn => returnPlacement mode
  | .beforeBranch => branchPlacement mode
  | .beforeOutput => livePlacement mode
  | .done => livePlacement mode

theorem next_canAttach (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    (system mode).CanAttach (stateAt mode stage)
      (nextPlacement mode stage).position (nextPlacement mode stage).tile := by
  cases stage with
  | beforeRise =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeRise)
  | beforeTurn =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeTurn)
  | beforePreBlock =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforePreBlock)
  | beforeBlock =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeBlock)
  | beforeEntry =>
      simpa [suffixPlacements, readerPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeEntry)
  | beforeReturn =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeReturn)
  | beforeBranch =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeBranch)
  | beforeOutput =>
      simpa [suffixPlacements, nextPlacement] using
        head_canAttach (suffix_run mode .beforeOutput)
  | done => exact (hactive rfl).elim

theorem riseAttach (mode : BitMode) :
    (system mode).CanAttach (system mode).seedState
      (risePosition mode) (tile (riseRole mode)) := by
  rw [← stateAt_beforeRise_eq_seedState mode]
  simpa [nextPlacement, risePlacement] using
    next_canAttach mode .beforeRise (by decide)

theorem turnAttach (mode : BitMode) :
    (system mode).CanAttach (s1 mode)
      (turnPosition mode) (tile (turnRole mode)) := by
  simpa [s1, nextPlacement, turnPlacement] using
    next_canAttach mode .beforeTurn (by decide)

theorem preBlockAttach (mode : BitMode) :
    (system mode).CanAttach (s2 mode)
      (preBlockPosition mode) (tile (preBlockRole mode)) := by
  simpa [s2, nextPlacement, preBlockPlacement] using
    next_canAttach mode .beforePreBlock (by decide)

theorem blockerAttach (mode : BitMode) :
    (system mode).CanAttach (s3 mode)
      (blockerPosition mode) (tile .blocker) := by
  simpa [s3, nextPlacement, blockerPlacement] using
    next_canAttach mode .beforeBlock (by decide)

theorem entryAttach (mode : BitMode) :
    (system mode).CanAttach (s4 mode)
      (entryPosition mode) (tile .entry) := by
  simpa [s4, nextPlacement, entryPlacement] using
    next_canAttach mode .beforeEntry (by decide)

theorem returnAttach (mode : BitMode) :
    (system mode).CanAttach (s5 mode)
      returnPosition (tile (returnRole mode)) := by
  simpa [s5, nextPlacement, returnPlacement] using
    next_canAttach mode .beforeReturn (by decide)

theorem branchAttach (mode : BitMode) :
    (system mode).CanAttach (s6 mode)
      branchPosition (tile (branchRole mode)) := by
  simpa [s6, nextPlacement, branchPlacement] using
    next_canAttach mode .beforeBranch (by decide)

theorem liveAttach (mode : BitMode) :
    (system mode).CanAttach (s7 mode)
      (livePosition mode) (tile (liveRole mode)) := by
  simpa [s7, nextPlacement, livePlacement] using
    next_canAttach mode .beforeOutput (by decide)

theorem writer_run (mode : BitMode) :
    (system mode).PlacementRun (system mode).seedState
      (writerPlacements mode) (s4 mode) := by
  simpa [prefixPlacements, s4] using prefix_run mode .beforeEntry

theorem reader_run (mode : BitMode) :
    (system mode).PlacementRun (s4 mode)
      (readerPlacements mode) (s8 mode) := by
  have hsuffix := suffix_run mode .beforeEntry
  have hdone : finalState mode = s8 mode := by
    exact (full_run mode).final_unique (system mode)
      (by simpa [prefixPlacements, s8] using prefix_run mode .done)
  simpa [s4, s8, suffixPlacements, hdone] using hsuffix

theorem writer_places_blocker (mode : BitMode) :
    (s4 mode).1 (blockerPosition mode) = some (tile .blocker) := by
  have hmem : blockerPlacement mode ∈ writerPlacements mode := by
    simp [writerPlacements]
  simpa [blockerPlacement] using
    (writer_run mode).final_value_of_mem (system mode) hmem

theorem reader_places_live_output (mode : BitMode) :
    (s8 mode).1 (livePosition mode) = some (tile (liveRole mode)) := by
  have hmem : livePlacement mode ∈ readerPlacements mode := by
    simp [readerPlacements]
  simpa [livePlacement] using
    (reader_run mode).final_value_of_mem (system mode) hmem

/-- Physical completion predicate consumed by word composition.  It reads the
actual surviving output cell rather than returning the mode parameter by
definition. -/
def Completed (mode : BitMode) (state : (system mode).State) : Prop :=
  state.1 (livePosition mode) = some (tile (liveRole mode))

theorem finalState_completed (mode : BitMode) :
    Completed mode (s8 mode) :=
  reader_places_live_output mode

/-! ## Finite support confinement and a complete semantic scan -/

/-- Every placement in the complete chronology targets a designed cell. -/
theorem full_placement_position_mem_modePositions
    (mode : BitMode) {placement : (system mode).Placement}
    (hmem : placement ∈ fullPlacements mode) :
    placement.position ∈ modePositions mode := by
  unfold fullPlacements writerPlacements readerPlacements at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · simpa [risePlacement, slotPosition] using slot_mem_modePositions mode .rise
  · simpa [turnPlacement, slotPosition] using slot_mem_modePositions mode .turn
  · simpa [preBlockPlacement, slotPosition] using
      slot_mem_modePositions mode .preBlock
  · simpa [blockerPlacement, slotPosition] using
      slot_mem_modePositions mode .blocker
  · simpa [entryPlacement, slotPosition] using slot_mem_modePositions mode .entry
  · simpa [returnPlacement, slotPosition] using slot_mem_modePositions mode .ret
  · simpa [branchPlacement, slotPosition] using
      slot_mem_modePositions mode .branch
  · simpa [livePlacement, slotPosition] using slot_mem_modePositions mode .live

/-- Every prefix placement occurs in the complete chronology. -/
theorem prefix_placement_mem_full
    (mode : BitMode) (stage : Stage)
    {placement : (system mode).Placement}
    (hmem : placement ∈ prefixPlacements mode stage) :
    placement ∈ fullPlacements mode := by
  cases stage <;>
    simp_all [prefixPlacements, fullPlacements, writerPlacements, readerPlacements] <;>
    aesop

/-- Every occupied cell of every canonical stage is a designed cell. -/
theorem stateAt_confined (mode : BitMode) (stage : Stage) :
    ∀ position ∈ (stateAt mode stage).1.support,
      position ∈ modePositions mode := by
  intro position hposition
  have hsupport := (prefix_run mode stage).support_eq (system mode)
  rw [hsupport, Set.mem_union] at hposition
  rcases hposition with hseed | hplaced
  · change position ∈ (seed mode).support at hseed
    rw [seed, System.SingletonRoot.raw_support] at hseed
    have hp : position = rootPosition mode := by
      simpa using hseed
    subst position
    exact slot_mem_modePositions mode .root
  · change ∃ placement ∈ prefixPlacements mode stage,
        placement.position = position at hplaced
    rcases hplaced with ⟨placement, hmem, hpos⟩
    have hp := full_placement_position_mem_modePositions mode
      (prefix_placement_mem_full mode stage hmem)
    simpa [hpos] using hp

/-- Exact occupied-position overapproximation at a canonical prefix: the seed
root together with the positions of the placements already performed. -/
def occupiedPositions (mode : BitMode) (stage : Stage) : Finset Position3 :=
  insert (rootPosition mode)
    ((prefixPlacements mode stage).map System.Placement.position).toFinset

/-- Finite scan at one stage: only neighbours of cells already occupied at
that stage.  Positive temperature makes this scan semantically complete. -/
def scan (mode : BitMode) (stage : Stage) : Finset Position3 :=
  (occupiedPositions mode stage).biUnion Tile.Gadgets.neighborhood

abbrev Candidate := Position3 × TileType 3 (GluePort Glue)

/-- Raw replay of a finite placement list.  Unlike `stateAt`, this is executable
and therefore suitable for reflected frontier checks. -/
def replayRaw (mode : BitMode) :
    RawAssembly 3 (GluePort Glue) → List (system mode).Placement →
      RawAssembly 3 (GluePort Glue)
  | before, [] => before
  | before, placement :: rest =>
      replayRaw mode (before.place placement.position placement.tile) rest

/-- The executable raw configuration at one canonical prefix. -/
def rawAt (mode : BitMode) (stage : Stage) :
    RawAssembly 3 (GluePort Glue) :=
  replayRaw mode (system mode).seedState.1 (prefixPlacements mode stage)

private theorem placementRun_val_eq_replayRaw
    (mode : BitMode) {start finish : (system mode).State}
    {placements : List (system mode).Placement}
    (run : (system mode).PlacementRun start placements finish) :
    finish.1 = replayRaw mode start.1 placements := by
  induction run with
  | nil => rfl
  | @cons before finish placement rest enabled tail ih =>
      simpa only [replayRaw, (system mode).attachState_val] using ih

/-- The noncomputable legal prefix state has exactly the executable raw replay. -/
theorem stateAt_val_eq_rawAt (mode : BitMode) (stage : Stage) :
    (stateAt mode stage).1 = rawAt mode stage := by
  simpa [rawAt] using placementRun_val_eq_replayRaw mode (prefix_run mode stage)

/-- On every canonical local state, physical completion occurs exactly at the
terminal stage. -/
theorem completed_stateAt_iff (mode : BitMode) (stage : Stage) :
    Completed mode (stateAt mode stage) ↔ stage = .done := by
  rw [Completed, stateAt_val_eq_rawAt]
  cases mode <;> cases stage <;> decide

theorem not_completed_before_done (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    ¬Completed mode (stateAt mode stage) := by
  rw [completed_stateAt_iff]
  exact hactive

/-- Semantic candidates over the finite complete scan and the whole inventory.
The filter uses the executable raw prefix, not a choice-defined legal state. -/
def candidateSet (mode : BitMode) (stage : Stage) : Finset Candidate :=
  (scan mode stage ×ˢ (system mode).tileSet).filter fun candidate =>
    System.rawEnabledAtB (system mode) (rawAt mode stage)
      candidate.1 candidate.2 = true

/-- Every semantic attachment at a canonical stage occurs inside `scan`. -/
theorem mem_scan_of_canAttach
    (mode : BitMode) (stage : Stage)
    {position : Position3} {candidate : TileType 3 (GluePort Glue)}
    (hattach : (system mode).CanAttach (stateAt mode stage) position candidate) :
    position ∈ scan mode stage := by
  have henabled : EnabledAt 1 physics.interactionLaw
      (stateAt mode stage).1 position candidate := by
    simpa only [system_temperature, system_glue] using hattach.2
  rcases (enabledAt_one_iff physics.interactionLaw
      (stateAt mode stage).1 position candidate).mp henabled with
    ⟨_, direction, hside⟩
  unfold SupportingSide contribution at hside
  cases hneighbor :
      (stateAt mode stage).1 (Position.translate direction.step position) with
  | none =>
      simp [hneighbor] at hside
  | some neighborTile =>
      let neighborPosition := Position.translate direction.step position
      have hneighborSupport : neighborPosition ∈ (stateAt mode stage).1.support := by
        simp [neighborPosition, Configuration.support, hneighbor]
      have hsupport := (prefix_run mode stage).support_eq (system mode)
      rw [hsupport, Set.mem_union] at hneighborSupport
      have hneighborOccupied : neighborPosition ∈ occupiedPositions mode stage := by
        rcases hneighborSupport with hseed | hplaced
        · change neighborPosition ∈ (seed mode).support at hseed
          rw [seed, System.SingletonRoot.raw_support] at hseed
          have hp : neighborPosition = rootPosition mode := by simpa using hseed
          simp [occupiedPositions, hp]
        · change ∃ placement ∈ prefixPlacements mode stage,
              placement.position = neighborPosition at hplaced
          rcases hplaced with ⟨placement, hmem, hpos⟩
          apply Finset.mem_insert_of_mem
          apply List.mem_toFinset.mpr
          apply List.mem_map.mpr
          exact ⟨placement, hmem, hpos⟩
      refine Finset.mem_biUnion.mpr ⟨neighborPosition, hneighborOccupied, ?_⟩
      apply (Tile.Gadgets.mem_neighborhood_iff neighborPosition position).mpr
      exact Geometry.Adjacent.symm (Geometry.Adjacent.of_step position direction)

/-- The finite set `candidateSet` is extensionally the real semantic
`CanAttach` relation at every canonical stage. -/
theorem mem_candidateSet_iff
    (mode : BitMode) (stage : Stage)
    (position : Position3) (candidate : TileType 3 (GluePort Glue)) :
    (position, candidate) ∈ candidateSet mode stage ↔
      (system mode).CanAttach (stateAt mode stage) position candidate := by
  constructor
  · intro hmem
    have hparts := Finset.mem_filter.mp hmem
    have hproduct := Finset.mem_product.mp hparts.1
    refine ⟨hproduct.2, ?_⟩
    have henabled := (System.rawEnabledAtB_eq_true_iff
      (system mode) (rawAt mode stage) position candidate).mp hparts.2
    simpa only [stateAt_val_eq_rawAt] using henabled
  · intro hattach
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨mem_scan_of_canAttach mode stage hattach, hattach.1⟩
    · apply (System.rawEnabledAtB_eq_true_iff
        (system mode) (rawAt mode stage) position candidate).mpr
      simpa only [stateAt_val_eq_rawAt] using hattach.2

/-- Successor stage used by the frontier transport below. -/
def nextStage : Stage → Stage
  | .beforeRise => .beforeTurn
  | .beforeTurn => .beforePreBlock
  | .beforePreBlock => .beforeBlock
  | .beforeBlock => .beforeEntry
  | .beforeEntry => .beforeReturn
  | .beforeReturn => .beforeBranch
  | .beforeBranch => .beforeOutput
  | .beforeOutput => .done
  | .done => .done

theorem prefix_append_nextPlacement (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    prefixPlacements mode stage ++ [nextPlacement mode stage] =
      prefixPlacements mode (nextStage stage) := by
  cases stage <;>
    simp_all [prefixPlacements, nextPlacement, nextStage, writerPlacements,
      readerPlacements, fullPlacements]

/-- Replaying the next certified placement gives the next canonical prefix.
This uses run uniqueness, not definitional reduction of a chosen state. -/
theorem attach_next_eq_nextStage (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    (system mode).attachState (stateAt mode stage)
        (nextPlacement mode stage).position (nextPlacement mode stage).tile
        (next_canAttach mode stage hactive) =
      stateAt mode (nextStage stage) := by
  have first : (system mode).PlacementRun (system mode).seedState
      (prefixPlacements mode stage ++ [nextPlacement mode stage])
      ((system mode).attachState (stateAt mode stage)
        (nextPlacement mode stage).position (nextPlacement mode stage).tile
        (next_canAttach mode stage hactive)) :=
    (prefix_run mode stage).snoc (system mode)
      (next_canAttach mode stage hactive) rfl
  rw [prefix_append_nextPlacement mode stage hactive] at first
  exact first.final_unique (system mode) (prefix_run mode (nextStage stage))

/-- The executable scan packaged as a whole-lattice semantic frontier. -/
def candidateFrontier (mode : BitMode) (stage : Stage) :
    EnabledFrontier (system mode) (stateAt mode stage) where
  moves := candidateSet mode stage
  exact := mem_candidateSet_iff mode stage

/-- Local frontier update after the certified next placement. -/
noncomputable def advancedFrontier (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    EnabledFrontier (system mode)
      ((system mode).attachState (stateAt mode stage)
        (nextPlacement mode stage).position (nextPlacement mode stage).tile
        (next_canAttach mode stage hactive)) :=
  (candidateFrontier mode stage).advance (system_temperature mode)
    (next_canAttach mode stage hactive)

/-! ## Kernel-computed exact candidate sets -/

/-- Before the first writer move, exactly the rise tile is enabled. -/
theorem candidateSet_beforeRise (mode : BitMode) :
    candidateSet mode .beforeRise =
      {(risePosition mode, tile (riseRole mode))} := by
  cases mode <;> decide

/-- Then exactly the elevated turn is enabled. -/
theorem candidateSet_beforeTurn (mode : BitMode) :
    candidateSet mode .beforeTurn =
      {(turnPosition mode, tile (turnRole mode))} := by
  cases mode <;> decide

/-- Then exactly the last elevated writer cell is enabled. -/
theorem candidateSet_beforePreBlock (mode : BitMode) :
    candidateSet mode .beforePreBlock =
      {(preBlockPosition mode, tile (preBlockRole mode))} := by
  cases mode <;> decide

/-- Then exactly the blocker write is enabled. -/
theorem candidateSet_beforeBlock (mode : BitMode) :
    candidateSet mode .beforeBlock =
      {(blockerPosition mode, tile .blocker)} := by
  cases mode <;> decide

private theorem advanced_beforeBlock_moves (mode : BitMode) :
    (advancedFrontier mode .beforeBlock (by decide)).moves =
      {(entryPosition mode, tile .entry)} := by
  change ((candidateSet mode .beforeBlock).filter fun move =>
      move.1 ≠ (nextPlacement mode .beforeBlock).position) ∪
      newMoves (system mode) (stateAt mode .beforeBlock).1
        (nextPlacement mode .beforeBlock).position
        (nextPlacement mode .beforeBlock).tile = _
  rw [candidateSet_beforeBlock, stateAt_val_eq_rawAt]
  cases mode <;> decide

private theorem candidateSet_next_eq_of_advanced_moves
    (mode : BitMode) (stage : Stage) (hactive : stage ≠ .done)
    (moves : Finset Candidate)
    (hmoves : (advancedFrontier mode stage hactive).moves = moves) :
    candidateSet mode (nextStage stage) = moves := by
  apply Finset.ext
  rintro ⟨position, candidate⟩
  rw [mem_candidateSet_iff]
  rw [← attach_next_eq_nextStage mode stage hactive]
  rw [← (advancedFrontier mode stage hactive).exact]
  rw [hmoves]

/-- Only after the blocker has been written is the common reader entrance enabled. -/
theorem candidateSet_beforeEntry (mode : BitMode) :
    candidateSet mode .beforeEntry =
      {(entryPosition mode, tile .entry)} := by
  simpa [nextStage] using candidateSet_next_eq_of_advanced_moves mode
    .beforeBlock (by decide) _ (advanced_beforeBlock_moves mode)

private theorem advanced_beforeEntry_moves (mode : BitMode) :
    (advancedFrontier mode .beforeEntry (by decide)).moves =
      {(returnPosition, tile (returnRole mode))} := by
  change ((candidateSet mode .beforeEntry).filter fun move =>
      move.1 ≠ (nextPlacement mode .beforeEntry).position) ∪
      newMoves (system mode) (stateAt mode .beforeEntry).1
        (nextPlacement mode .beforeEntry).position
        (nextPlacement mode .beforeEntry).tile = _
  rw [candidateSet_beforeEntry, stateAt_val_eq_rawAt]
  cases mode <;> decide

/-- The return is serialized after the reader entrance. -/
theorem candidateSet_beforeReturn (mode : BitMode) :
    candidateSet mode .beforeReturn =
      {(returnPosition, tile (returnRole mode))} := by
  simpa [nextStage] using candidateSet_next_eq_of_advanced_moves mode
    .beforeEntry (by decide) _ (advanced_beforeEntry_moves mode)

private theorem advanced_beforeReturn_moves (mode : BitMode) :
    (advancedFrontier mode .beforeReturn (by decide)).moves =
      {(branchPosition, tile (branchRole mode))} := by
  change ((candidateSet mode .beforeReturn).filter fun move =>
      move.1 ≠ (nextPlacement mode .beforeReturn).position) ∪
      newMoves (system mode) (stateAt mode .beforeReturn).1
        (nextPlacement mode .beforeReturn).position
        (nextPlacement mode .beforeReturn).tile = _
  rw [candidateSet_beforeReturn, stateAt_val_eq_rawAt]
  cases mode <;> decide

/-- The common branch point is serialized after the return. -/
theorem candidateSet_beforeBranch (mode : BitMode) :
    candidateSet mode .beforeBranch =
      {(branchPosition, tile (branchRole mode))} := by
  simpa [nextStage] using candidateSet_next_eq_of_advanced_moves mode
    .beforeReturn (by decide) _ (advanced_beforeReturn_moves mode)

private theorem advanced_beforeBranch_moves (mode : BitMode) :
    (advancedFrontier mode .beforeBranch (by decide)).moves =
      {(livePosition mode, tile (liveRole mode))} := by
  change ((candidateSet mode .beforeBranch).filter fun move =>
      move.1 ≠ (nextPlacement mode .beforeBranch).position) ∪
      newMoves (system mode) (stateAt mode .beforeBranch).1
        (nextPlacement mode .beforeBranch).position
        (nextPlacement mode .beforeBranch).tile = _
  rw [candidateSet_beforeBranch, stateAt_val_eq_rawAt]
  cases mode <;> decide

/-- At the actual read, the complete inventory exposes exactly the surviving
branch candidate.  The other branch cell is already occupied by the blocker. -/
theorem candidateSet_beforeOutput (mode : BitMode) :
    candidateSet mode .beforeOutput =
      {(livePosition mode, tile (liveRole mode))} := by
  simpa [nextStage] using candidateSet_next_eq_of_advanced_moves mode
    .beforeBranch (by decide) _ (advanced_beforeBranch_moves mode)

private theorem advanced_beforeOutput_moves (mode : BitMode) :
    (advancedFrontier mode .beforeOutput (by decide)).moves = ∅ := by
  change ((candidateSet mode .beforeOutput).filter fun move =>
      move.1 ≠ (nextPlacement mode .beforeOutput).position) ∪
      newMoves (system mode) (stateAt mode .beforeOutput).1
        (nextPlacement mode .beforeOutput).position
        (nextPlacement mode .beforeOutput).tile = _
  rw [candidateSet_beforeOutput, stateAt_val_eq_rawAt]
  cases mode <;> decide

/-- After the surviving branch is placed, the local atom is terminal. -/
theorem candidateSet_done (mode : BitMode) :
    candidateSet mode .done = ∅ := by
  simpa [nextStage] using candidateSet_next_eq_of_advanced_moves mode
    .beforeOutput (by decide) _ (advanced_beforeOutput_moves mode)

/-- Total exact table of semantic candidate sets. -/
def expectedCandidates (mode : BitMode) : Stage → Finset Candidate
  | .beforeRise => {(risePosition mode, tile (riseRole mode))}
  | .beforeTurn => {(turnPosition mode, tile (turnRole mode))}
  | .beforePreBlock => {(preBlockPosition mode, tile (preBlockRole mode))}
  | .beforeBlock => {(blockerPosition mode, tile .blocker)}
  | .beforeEntry => {(entryPosition mode, tile .entry)}
  | .beforeReturn => {(returnPosition, tile (returnRole mode))}
  | .beforeBranch => {(branchPosition, tile (branchRole mode))}
  | .beforeOutput => {(livePosition mode, tile (liveRole mode))}
  | .done => ∅

/-- The computed table in one reusable equation. -/
theorem candidateSet_eq_expected (mode : BitMode) (stage : Stage) :
    candidateSet mode stage = expectedCandidates mode stage := by
  cases stage with
  | beforeRise => exact candidateSet_beforeRise mode
  | beforeTurn => exact candidateSet_beforeTurn mode
  | beforePreBlock => exact candidateSet_beforePreBlock mode
  | beforeBlock => exact candidateSet_beforeBlock mode
  | beforeEntry => exact candidateSet_beforeEntry mode
  | beforeReturn => exact candidateSet_beforeReturn mode
  | beforeBranch => exact candidateSet_beforeBranch mode
  | beforeOutput => exact candidateSet_beforeOutput mode
  | done => exact candidateSet_done mode

/-- Advertised next position, with an arbitrary terminal value that is never
used because `done` has no candidate. -/
def expectedPosition (mode : BitMode) : Stage → Position3
  | .beforeRise => risePosition mode
  | .beforeTurn => turnPosition mode
  | .beforePreBlock => preBlockPosition mode
  | .beforeBlock => blockerPosition mode
  | .beforeEntry => entryPosition mode
  | .beforeReturn => returnPosition
  | .beforeBranch => branchPosition
  | .beforeOutput => livePosition mode
  | .done => livePosition mode

/-- Advertised next role, likewise arbitrary at `done`. -/
def expectedRole (mode : BitMode) : Stage → Role
  | .beforeRise => riseRole mode
  | .beforeTurn => turnRole mode
  | .beforePreBlock => preBlockRole mode
  | .beforeBlock => .blocker
  | .beforeEntry => .entry
  | .beforeReturn => returnRole mode
  | .beforeBranch => branchRole mode
  | .beforeOutput => liveRole mode
  | .done => liveRole mode

/-- Any real attachment at a stage is exactly the advertised one; `done` has
none.  This is a whole-inventory, all-position statement. -/
theorem canAttach_eq_expected
    (mode : BitMode) (stage : Stage)
    {position : Position3} {candidate : TileType 3 (GluePort Glue)}
    (hattach : (system mode).CanAttach (stateAt mode stage) position candidate) :
    stage ≠ .done ∧
      position = expectedPosition mode stage ∧
        candidate = tile (expectedRole mode stage) := by
  have hmem : (position, candidate) ∈ candidateSet mode stage :=
    (mem_candidateSet_iff mode stage position candidate).mpr hattach
  rw [candidateSet_eq_expected] at hmem
  cases stage <;>
    simp_all [expectedCandidates, expectedPosition, expectedRole]

/-! ## Every finite interleaving is one canonical prefix -/

/-- Deterministic stage successor; `done` maps to itself but has no actual step. -/
def advanceStage : Stage → Stage
  | .beforeRise => .beforeTurn
  | .beforeTurn => .beforePreBlock
  | .beforePreBlock => .beforeBlock
  | .beforeBlock => .beforeEntry
  | .beforeEntry => .beforeReturn
  | .beforeReturn => .beforeBranch
  | .beforeBranch => .beforeOutput
  | .beforeOutput => .done
  | .done => .done

/-- Appending the advertised next placement to an active prefix gives exactly
the next advertised prefix. -/
theorem prefix_append_next (mode : BitMode) (stage : Stage)
    (hactive : stage ≠ .done) :
    prefixPlacements mode stage ++ [nextPlacement mode stage] =
      prefixPlacements mode (advanceStage stage) := by
  cases stage <;>
    simp_all [prefixPlacements, nextPlacement, advanceStage, writerPlacements,
      readerPlacements, fullPlacements]

/-- Attaching the unique expected candidate lands in the advertised next state.
Proof witnesses of `CanAttach` are irrelevant; equality is at the raw assembly. -/
theorem attach_expected_eq_advance
    (mode : BitMode) (stage : Stage) (hactive : stage ≠ .done)
    (hattach : (system mode).CanAttach (stateAt mode stage)
      (expectedPosition mode stage) (tile (expectedRole mode stage))) :
    (system mode).attachState (stateAt mode stage)
        (expectedPosition mode stage) (tile (expectedRole mode stage)) hattach =
      stateAt mode (advanceStage stage) := by
  have hposition : (nextPlacement mode stage).position =
      expectedPosition mode stage := by
    cases stage <;> rfl
  have htile : (nextPlacement mode stage).tile =
      tile (expectedRole mode stage) := by
    cases stage <;> rfl
  have hnext : (system mode).CanAttach (stateAt mode stage)
      (nextPlacement mode stage).position (nextPlacement mode stage).tile := by
    simpa only [hposition, htile] using hattach
  have first : (system mode).PlacementRun (system mode).seedState
      (prefixPlacements mode stage ++ [nextPlacement mode stage])
      ((system mode).attachState (stateAt mode stage)
        (nextPlacement mode stage).position (nextPlacement mode stage).tile hnext) :=
    (prefix_run mode stage).snoc (system mode) hnext rfl
  rw [prefix_append_next mode stage hactive] at first
  have hfinal := first.final_unique (system mode)
    (prefix_run mode (advanceStage stage))
  simpa only [hposition, htile] using hfinal

/-- Every one-step successor of a canonical stage is the canonical next stage. -/
theorem oneStep_from_stage
    (mode : BitMode) (stage : Stage) {after : (system mode).State}
    (hstep : (system mode).OneStep (stateAt mode stage) after) :
    ∃ next : Stage, after = stateAt mode next := by
  rcases ((system mode).oneStep_iff_exists_canAttach
      (stateAt mode stage) after).mp hstep with
    ⟨position, candidate, hattach, hafter⟩
  rcases canAttach_eq_expected mode stage hattach with
    ⟨hactive, hposition, hcandidate⟩
  subst position
  subst candidate
  refine ⟨advanceStage stage, ?_⟩
  rw [hafter]
  exact attach_expected_eq_advance mode stage hactive hattach

/-- **All finite interleavings collapse to the same ordered prefix chain.** -/
theorem finiteProduces_is_stage
    (mode : BitMode) {finish : (system mode).State}
    (hproduces : (system mode).FiniteProduces (system mode).seedState finish) :
    ∃ stage : Stage, finish = stateAt mode stage := by
  change Relation.ReflTransGen (system mode).OneStep
    (system mode).seedState finish at hproduces
  induction hproduces with
  | refl =>
      exact ⟨.beforeRise, (stateAt_beforeRise_eq_seedState mode).symm⟩
  | tail _ hstep ih =>
      rcases ih with ⟨stage, hstage⟩
      subst hstage
      exact oneStep_from_stage mode stage hstep

/-! ## Chronology invariant: blocker before reader, for every schedule -/

/-- Reader entrance has physically appeared. -/
def ReaderEntrancePresent (mode : BitMode) (state : (system mode).State) : Prop :=
  state.1 (entryPosition mode) = some (tile .entry)

/-- The geometric blocker physically occupies the bit-dependent blocked cell. -/
def BlockerPresent (mode : BitMode) (state : (system mode).State) : Prop :=
  state.1 (blockerPosition mode) = some (tile .blocker)

/-- Paper chronology obligation on one state. -/
def ChronologyInvariant (mode : BitMode) (state : (system mode).State) : Prop :=
  ReaderEntrancePresent mode state → BlockerPresent mode state

/-- Every canonical finite stage satisfies blocker-before-reader. -/
theorem chronology_stateAt (mode : BitMode) (stage : Stage) :
    ChronologyInvariant mode (stateAt mode stage) := by
  unfold ChronologyInvariant ReaderEntrancePresent BlockerPresent
  rw [stateAt_val_eq_rawAt]
  cases mode <;> cases stage <;> decide

/-- Therefore every finitely reachable state satisfies the chronology invariant. -/
theorem chronology_finite
    (mode : BitMode) {finish : (system mode).State}
    (hproduces : (system mode).FiniteProduces (system mode).seedState finish) :
    ChronologyInvariant mode finish := by
  rcases finiteProduces_is_stage mode hproduces with ⟨stage, hfinish⟩
  subst finish
  exact chronology_stateAt mode stage

/-- **One-step invariant form requested by the plan.**  Every single attachment
from every reachable prefix preserves blocker-before-reader. -/
theorem chronology_invariant_oneStep
    (mode : BitMode) {before after : (system mode).State}
    (hreach : (system mode).FiniteProduces (system mode).seedState before)
    (_hinvariant : ChronologyInvariant mode before)
    (hstep : (system mode).OneStep before after) :
    ChronologyInvariant mode after := by
  exact chronology_finite mode (hreach.tail hstep)

/-- The invariant-preservation hypotheses are concretely inhabited at the
load-bearing transition: writer complete, then reader entrance. -/
theorem chronology_invariant_oneStep_satisfiable (mode : BitMode) :
    ∃ before after : (system mode).State,
      (system mode).FiniteProduces (system mode).seedState before ∧
        ChronologyInvariant mode before ∧
          (system mode).OneStep before after ∧
            ReaderEntrancePresent mode after := by
  let before := s4 mode
  let after := s5 mode
  have hreach : (system mode).FiniteProduces (system mode).seedState before :=
    (writer_run mode).toFiniteProduces (system mode)
  have hinvariant : ChronologyInvariant mode before := by
    simpa [before, s4] using chronology_stateAt mode .beforeEntry
  have hstep : (system mode).OneStep before after := by
    dsimp [before, after, s4, s5]
    have hraw := (system mode).canAttach_oneStep (stateAt mode .beforeEntry)
      (entryPosition mode) (tile .entry) (entryAttach mode)
    have heq := attach_expected_eq_advance mode .beforeEntry (by decide)
      (entryAttach mode)
    simp only [expectedPosition, expectedRole, advanceStage] at heq
    rw [heq] at hraw
    exact hraw
  have hentry : ReaderEntrancePresent mode after := by
    have hmem : entryPlacement mode ∈
        prefixPlacements mode .beforeReturn := by
      simp [prefixPlacements, writerPlacements]
    have hpresent := (prefix_run mode .beforeReturn).final_value_of_mem
      (system mode) hmem
    simpa [after, s5, ReaderEntrancePresent, entryPlacement] using hpresent
  exact ⟨before, after, hreach, hinvariant, hstep, hentry⟩

/-- If a finite reachable prefix still has a vacant blocker cell, the reader
entrance is not enabled there.  This is the scheduler-facing gate theorem. -/
theorem reader_not_canAttach_while_blocker_vacant
    (mode : BitMode) {before : (system mode).State}
    (hreach : (system mode).FiniteProduces (system mode).seedState before)
    (hfree : Configuration.Vacant before.1 (blockerPosition mode)) :
    ¬(system mode).CanAttach before (entryPosition mode) (tile .entry) := by
  intro hattach
  let after := (system mode).attachState before
    (entryPosition mode) (tile .entry) hattach
  have hstep : (system mode).OneStep before after := by
    exact (system mode).canAttach_oneStep before
      (entryPosition mode) (tile .entry) hattach
  have hinvariantBefore := chronology_finite mode hreach
  have hinvariantAfter :=
    chronology_invariant_oneStep mode hreach hinvariantBefore hstep
  have hentryAfter : ReaderEntrancePresent mode after := by
    unfold ReaderEntrancePresent after
    rw [(system mode).attachState_val]
    exact Configuration.place_same _ _ _
  have hblockAfter := hinvariantAfter hentryAfter
  have hne : blockerPosition mode ≠ entryPosition mode := by
    cases mode <;> decide
  have hfreeAfter : Configuration.Vacant after.1 (blockerPosition mode) := by
    unfold after Configuration.Vacant
    rw [(system mode).attachState_val]
    exact (Configuration.place_of_ne before.1 (tile .entry) hne).trans hfree
  unfold BlockerPresent at hblockAfter
  unfold Configuration.Vacant at hfreeAfter
  rw [hblockAfter] at hfreeAfter
  contradiction

/-- The gate theorem has an inhabited pre-completion premise: the singleton
seed has a vacant blocker cell. -/
theorem reader_gate_satisfiable (mode : BitMode) :
    ∃ before : (system mode).State,
      (system mode).FiniteProduces (system mode).seedState before ∧
        Configuration.Vacant before.1 (blockerPosition mode) := by
  refine ⟨(system mode).seedState, Relation.ReflTransGen.refl, ?_⟩
  unfold Configuration.Vacant
  change (seed mode) (blockerPosition mode) = none
  cases mode <;> decide

/-- Direct finite-prefix regression: the entrance is disabled in every writer
prefix before the blocker write, and enabled immediately after completion. -/
theorem reader_gate_exact (mode : BitMode) :
    (¬(system mode).CanAttach (system mode).seedState
        (entryPosition mode) (tile .entry)) ∧
    (¬(system mode).CanAttach (s1 mode)
        (entryPosition mode) (tile .entry)) ∧
    (¬(system mode).CanAttach (s2 mode)
        (entryPosition mode) (tile .entry)) ∧
    (¬(system mode).CanAttach (s3 mode)
        (entryPosition mode) (tile .entry)) ∧
    (system mode).CanAttach (s4 mode)
        (entryPosition mode) (tile .entry) := by
  have hdisabled : ∀ stage : Stage, stage ≠ .done →
      entryPosition mode ≠ expectedPosition mode stage →
      ¬(system mode).CanAttach (stateAt mode stage)
        (entryPosition mode) (tile .entry) := by
    intro stage _hactive hne hattach
    exact hne (canAttach_eq_expected mode stage hattach).2.1
  constructor
  · rw [← stateAt_beforeRise_eq_seedState mode]
    apply hdisabled .beforeRise (by decide)
    cases mode <;> decide
  constructor
  · simpa [s1] using hdisabled .beforeTurn (by decide)
      (by cases mode <;> decide)
  constructor
  · simpa [s2] using hdisabled .beforePreBlock (by decide)
      (by cases mode <;> decide)
  constructor
  · simpa [s3] using hdisabled .beforeBlock (by decide)
      (by cases mode <;> decide)
  · exact entryAttach mode

/-- **Requested all-interleaving chronology theorem.**  In every finite or
omega result produced from the seed, the presence of the reader entrance
implies that the physical blocker is already present. -/
theorem blocker_before_reader_all_interleavings
    (mode : BitMode) {finish : (system mode).State}
    (hproduces : (system mode).Produces (system mode).seedState finish)
    (hreader : ReaderEntrancePresent mode finish) :
    BlockerPresent mode finish := by
  rcases hproduces with hfinite | homega
  · exact chronology_finite mode hfinite hreader
  · rcases homega with ⟨run, hfinish⟩
    subst finish
    change run.limitRaw (system mode) (entryPosition mode) =
      some (tile .entry) at hreader
    rcases (run.limitRaw_eq_some_iff (system mode)
        (entryPosition mode) (tile .entry)).mp hreader with ⟨n, hn⟩
    have hprefix : (system mode).FiniteProduces
        (system mode).seedState (run.state n) :=
      run.finiteProduces_state n
    have hreaderStage : ReaderEntrancePresent mode (run.state n) := by
      exact hn
    have hblockStage : BlockerPresent mode (run.state n) :=
      chronology_finite mode hprefix hreaderStage
    change run.limitRaw (system mode) (blockerPosition mode) =
      some (tile .blocker)
    exact (run.stage_le_limitRaw (system mode) n)
      (blockerPosition mode) (tile .blocker) hblockStage

/-- The broad chronology theorem is nonvacuous: an actually produced state has
its reader entrance present. -/
theorem blocker_before_reader_satisfiable (mode : BitMode) :
    ∃ finish : (system mode).State,
      (system mode).Produces (system mode).seedState finish ∧
        ReaderEntrancePresent mode finish := by
  have hrun := prefix_run mode .beforeReturn
  have hfinite := hrun.toFiniteProduces (system mode)
  have hproduces := hfinite.toProduces (system mode)
  have hentry : ReaderEntrancePresent mode (s5 mode) := by
    have hmem : entryPlacement mode ∈
        prefixPlacements mode .beforeReturn := by
      simp [prefixPlacements, writerPlacements]
    have hpresent := (prefix_run mode .beforeReturn).final_value_of_mem
      (system mode) hmem
    simpa [s5, ReaderEntrancePresent, entryPlacement] using hpresent
  exact ⟨s5 mode, hproduces, hentry⟩

/-! ## The two bit values: occupancy kills exactly the losing branch -/

/-- At the actual branch point the blocker is still physically present. -/
theorem blocker_present_before_output (mode : BitMode) :
    BlockerPresent mode (s7 mode) := by
  have hmem : blockerPlacement mode ∈
      prefixPlacements mode .beforeOutput := by
    simp [prefixPlacements, writerPlacements]
  have hpresent := (prefix_run mode .beforeOutput).final_value_of_mem
    (system mode) hmem
  simpa [s7, BlockerPresent, blockerPlacement] using hpresent

/-- **Occupancy blocking.**  The losing branch cannot attach because its target
is the blocker cell, hence fails the vacancy conjunct of `CanAttach`. -/
theorem blocked_branch_not_canAttach (mode : BitMode) :
    ¬(system mode).CanAttach (s7 mode)
      (blockerPosition mode) (tile (blockedRole mode)) := by
  intro hattach
  have hvacant := hattach.2.1
  unfold Configuration.Vacant at hvacant
  have hblock := blocker_present_before_output mode
  unfold BlockerPresent at hblock
  rw [hblock] at hvacant
  contradiction

/-- The surviving branch is genuinely enabled. -/
theorem surviving_branch_canAttach (mode : BitMode) :
    (system mode).CanAttach (s7 mode)
      (livePosition mode) (tile (liveRole mode)) :=
  liveAttach mode

/-- Stronger whole-inventory form: every semantic attachment at the read state
is exactly the surviving branch placement. -/
theorem only_surviving_attachment_before_output
    (mode : BitMode) {position : Position3}
    {candidate : TileType 3 (GluePort Glue)}
    (hattach : (system mode).CanAttach (s7 mode) position candidate) :
    position = livePosition mode ∧ candidate = tile (liveRole mode) := by
  have hshape := canAttach_eq_expected mode .beforeOutput hattach
  exact ⟨by simpa [stateAt, expectedPosition] using hshape.2.1,
    by simpa [stateAt, expectedRole] using hshape.2.2⟩

/-! ### Nonvacuous blocker-essentiality control -/

/--
Counterfactual reader root.  This is not the distinguished seed of `system`:
it is a legal singleton state over exactly the same physics, inventory, and
temperature, used to test what the fork does when no blocker was written.
-/
def blockerFreeRootRaw (mode : BitMode) :
    RawAssembly 3 (GluePort Glue) :=
  System.SingletonRoot.raw (entryPosition mode) (tile .entry)

theorem blockerFreeRoot_usesOnly (mode : BitMode) :
    UsesOnly (system mode).tileSet (blockerFreeRootRaw mode) := by
  intro position candidate hcandidate
  by_cases hposition : position = entryPosition mode
  · subst position
    have htile : tile .entry = candidate :=
      Configuration.value_unique
        (System.SingletonRoot.raw_root (entryPosition mode) (tile .entry))
        hcandidate
    subst candidate
    exact tile_mem_tileSet .entry
  · rw [blockerFreeRootRaw,
      System.SingletonRoot.raw_of_ne (tile .entry) hposition] at hcandidate
    contradiction

/-- The counterfactual singleton packaged as a legal state of the original
mode system.  Legality does not imply production from the distinguished seed. -/
def blockerFreeRootState (mode : BitMode) : (system mode).State :=
  ⟨blockerFreeRootRaw mode,
    blockerFreeRoot_usesOnly mode,
    System.SingletonRoot.raw_isAssembly (entryPosition mode) (tile .entry),
    stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected physics.interactionLaw
        (entryPosition mode) (tile .entry))⟩

@[simp]
theorem blockerFreeRootState_val (mode : BitMode) :
    (blockerFreeRootState mode).1 = blockerFreeRootRaw mode := rfl

theorem blockerFree_return_canAttach (mode : BitMode) :
    (system mode).CanAttach (blockerFreeRootState mode)
      returnPosition (tile (returnRole mode)) := by
  cases mode <;> decide

/-- Add the actual return tile to the blocker-free reader root. -/
def blockerFreeAfterReturn (mode : BitMode) : (system mode).State :=
  (system mode).attachState (blockerFreeRootState mode)
    returnPosition (tile (returnRole mode))
    (blockerFree_return_canAttach mode)

@[simp]
theorem blockerFreeAfterReturn_val (mode : BitMode) :
    (blockerFreeAfterReturn mode).1 =
      (blockerFreeRootState mode).1.place
        returnPosition (tile (returnRole mode)) := by
  exact (system mode).attachState_val (blockerFreeRootState mode)
    returnPosition (tile (returnRole mode))
    (blockerFree_return_canAttach mode)

theorem blockerFree_branch_canAttach (mode : BitMode) :
    (system mode).CanAttach (blockerFreeAfterReturn mode)
      branchPosition (tile (branchRole mode)) := by
  refine ⟨tile_mem_tileSet (branchRole mode), ?_⟩
  rw [blockerFreeAfterReturn_val, blockerFreeRootState_val]
  apply (System.rawEnabledAtB_eq_true_iff (system mode) _ _ _).mp
  cases mode <;> decide

/-- A stable, same-inventory reader-ready state with no blocker. -/
def blockerFreeReaderState (mode : BitMode) : (system mode).State :=
  (system mode).attachState (blockerFreeAfterReturn mode)
    branchPosition (tile (branchRole mode))
    (blockerFree_branch_canAttach mode)

@[simp]
theorem blockerFreeReaderState_val (mode : BitMode) :
    (blockerFreeReaderState mode).1 =
      (blockerFreeAfterReturn mode).1.place
        branchPosition (tile (branchRole mode)) := by
  exact (system mode).attachState_val (blockerFreeAfterReturn mode)
    branchPosition (tile (branchRole mode))
    (blockerFree_branch_canAttach mode)

/--
**Essentiality negative control.**  In a legal stable state with the real
entry, return, and fork but no blocker, both the intended and wrong branch
tiles are full `CanAttach` events.  Thus branch exclusion in the produced bit
state is caused by occupancy, not by a hidden glue mismatch.
-/
theorem blocker_free_reader_enables_both_branches (mode : BitMode) :
    (system mode).CanAttach (blockerFreeReaderState mode)
        (blockerPosition mode) (tile (blockedRole mode)) ∧
      (system mode).CanAttach (blockerFreeReaderState mode)
        (livePosition mode) (tile (liveRole mode)) := by
  constructor
  · refine ⟨tile_mem_tileSet (blockedRole mode), ?_⟩
    rw [blockerFreeReaderState_val, blockerFreeAfterReturn_val,
      blockerFreeRootState_val]
    apply (System.rawEnabledAtB_eq_true_iff (system mode) _ _ _).mp
    cases mode <;> decide
  · refine ⟨tile_mem_tileSet (liveRole mode), ?_⟩
    rw [blockerFreeReaderState_val, blockerFreeAfterReturn_val,
      blockerFreeRootState_val]
    apply (System.rawEnabledAtB_eq_true_iff (system mode) _ _ _).mp
    cases mode <;> decide

theorem blockerFreeReader_entry_present (mode : BitMode) :
    ReaderEntrancePresent mode (blockerFreeReaderState mode) := by
  unfold ReaderEntrancePresent
  rw [blockerFreeReaderState_val, blockerFreeAfterReturn_val,
    blockerFreeRootState_val]
  cases mode <;> decide

theorem blockerFreeReader_blocker_vacant (mode : BitMode) :
    Configuration.Vacant (blockerFreeReaderState mode).1
      (blockerPosition mode) := by
  unfold Configuration.Vacant
  rw [blockerFreeReaderState_val, blockerFreeAfterReturn_val,
    blockerFreeRootState_val]
  cases mode <;> decide

/-- Anti-circularity guard: the legal counterfactual is intentionally not a
production of the original singleton seed. -/
theorem blockerFreeReader_not_produced (mode : BitMode) :
    ¬(system mode).Produces (system mode).seedState
      (blockerFreeReaderState mode) := by
  intro hproduces
  have hblock := blocker_before_reader_all_interleavings mode hproduces
    (blockerFreeReader_entry_present mode)
  have hfree := blockerFreeReader_blocker_vacant mode
  unfold BlockerPresent at hblock
  unfold Configuration.Vacant at hfree
  rw [hblock] at hfree
  contradiction

/-- Exactly one complete placement is enabled at the read point. -/
theorem exactly_one_surviving_placement (mode : BitMode) :
    ∃! placement : (system mode).Placement,
      (system mode).CanAttach (s7 mode) placement.position placement.tile := by
  refine ⟨livePlacement mode, liveAttach mode, ?_⟩
  intro other hother
  rcases only_surviving_attachment_before_output mode hother with ⟨hp, ht⟩
  apply System.Placement.ext
  · simpa [livePlacement] using hp
  · simpa [livePlacement] using ht

/-- **Bit zero:** upper cell occupied, lower branch survives. -/
theorem bit_zero_read :
    (system .zero).CanAttach (s7 .zero) downPosition (tile .down0) ∧
      ¬(system .zero).CanAttach (s7 .zero) upPosition (tile .up0) := by
  constructor
  · simpa [livePosition, liveRole] using surviving_branch_canAttach .zero
  · simpa [blockerPosition, blockedRole] using blocked_branch_not_canAttach .zero

/-- **Bit one:** lower cell occupied, upper branch survives. -/
theorem bit_one_read :
    (system .one).CanAttach (s7 .one) upPosition (tile .up1) ∧
      ¬(system .one).CanAttach (s7 .one) downPosition (tile .down1) := by
  constructor
  · simpa [livePosition, liveRole] using surviving_branch_canAttach .one
  · simpa [blockerPosition, blockedRole] using blocked_branch_not_canAttach .one

/-- Both values are realized by the same fixed tile set and each has a genuine
completed reader run. -/
theorem both_bit_values_live :
    (system .zero).tileSet = (system .one).tileSet ∧
      (s8 .zero).1 downPosition = some (tile .down0) ∧
        (s8 .one).1 upPosition = some (tile .up1) := by
  exact ⟨same_fixed_tileSet,
    by simpa [livePosition, liveRole] using reader_places_live_output .zero,
    by simpa [livePosition, liveRole] using reader_places_live_output .one⟩

#print axioms finiteProduces_is_stage
#print axioms reader_not_canAttach_while_blocker_vacant
#print axioms blocker_before_reader_all_interleavings
#print axioms blocker_free_reader_enables_both_branches
#print axioms blockerFreeReader_not_produced
#print axioms bit_zero_read
#print axioms bit_one_read
#print axioms both_bit_values_live
#print axioms completed_stateAt_iff

end Tile.Construction.Seed.ReadWriteBit
