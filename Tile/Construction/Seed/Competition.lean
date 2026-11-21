/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun
import Tile.ATAM.Terminal
import Tile.Checker.ContactFrontier
import Tile.Checker.FiniteSeedCertificate
import Tile.Gadgets.Competition.SharedCenter
import Tile.Construction.Orientation
import Tile.Construction.Seed.LayerDiscipline
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Physical center competition boundary for the paper path

Meunier et al. §4.2.3 says that every ready probe approaches the same center
location in the competition layer `L0`; the first probe to occupy that cell
wins and occupancy of that exact cell blocks every losing approach.  §4.2.4
uses `L1` only after the victory, when the winning path must escape over probes
that may surround the center.

The source supplies no atomic tile table for this race.  The nine-cell support
fixture below is therefore a **certified reimplementation boundary**, not a
transcription and not a paper-prescribed scaffold.  It represents the strongest
local preclaim state: all four probes have already arrived one cell from the
same vacant center.  The fixture exists only to make that boundary a genuine
stable temperature-one `System`; the four tips and the center are the semantic
interface.

This file deliberately does **not** claim that the current counter modules
produce this seed.  At pushed HEAD `Paper.ProbeCounter` certifies only the
first physical decrement row through its end-of-word hub in the native
`CounterProbe` carrier; it does not yet provide the generic row-to-row
recurrence and zero-result suffix needed for a completed probe.  That carrier
is also not identified with Paper `L0`, and no common-carrier theorem maps a
completed probe tip to any `tipPosition` below.  Those are the first missing
physical implications after this file.

Within this boundary, however, nothing is semantic-only:

* a reflected finite-seed certificate builds the actual aTAM `System`;
* an independently computed whole-lattice contact frontier is exactly the four
  center claims;
* every side has a genuine center-claim run followed by one side-private
  placement into Paper `L1`;
* every finite run and every broad `Produces` result is the seed, one claimed
  intermediate state, or one terminal escaped-winner state, so there is no
  hidden scheduling branch;
* the generic `SharedCenter` physics gives schedule-universal winner uniqueness
  and irreversible blocking of every losing center claim;
* every occupied cell in every produced state lies in Paper `L0` or `L1`, and
  the only post-claim frontier is the winner-labelled `L1` escape.

No `Spec`, fairness assumption, final-simulation theorem, or postulated
candidate equation occurs in this file.  The only finite frontier equations are
kernel-evaluated facts about the literal system defined here.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Competition

open Tile.ATAM
open Tile.Geometry
open Tile.Checker.FiniteSeed

abbrev Side := Tile.Construction.Orientation.Side4
abbrev Position3 := Geometry.Position 3

/-! ## 1. Fixed local physical carrier -/

/-- Side-private identities for the four arrived approaches.  No constructor
carries a coordinate, route index, counter value, or simulated tile id. -/
inductive Glue where
  | arm (side : Side)
  | drop (side : Side)
  | claim (side : Side)
  | escape (side : Side)
  deriving DecidableEq, Fintype, Repr

/-- Finite roles of the checked boundary fixture. -/
inductive Role where
  | root
  | bridge (side : Side)
  | tip (side : Side)
  | centerClaim (side : Side)
  | escapeL1 (side : Side)
  deriving DecidableEq, Fintype, Repr

/-- Equality-based strength-one physics. -/
def physics : GluePhysics Glue where
  strength := fun _ => 1

abbrev PhysicalTile := TileType 3 (GluePort Glue)
abbrev PhysicalSeedCell := Tile.Checker.FiniteSeed.SeedCell 3 Glue

/-- One `z = 0` root, with one arm toward each side's bridge. -/
def rootTile : PhysicalTile := fun direction =>
  if direction = Tile.Construction.Orientation.Side4.towardBase .north then
    some (.arm .north)
  else if direction = Tile.Construction.Orientation.Side4.towardBase .east then
    some (.arm .east)
  else if direction = Tile.Construction.Orientation.Side4.towardBase .south then
    some (.arm .south)
  else if direction = Tile.Construction.Orientation.Side4.towardBase .west then
    some (.arm .west)
  else none

/-- A `z = 0` bridge joins the common support root to one arrived `z = 1` tip. -/
def bridgeTile (side : Side) : PhysicalTile := fun direction =>
  if direction = side.towardCenter then some (.arm side)
  else if direction = Tile.Construction.Orientation.Side4.layerUp then some (.drop side)
  else none

/-- An arrived probe tip.  Its support face points down to the bridge and its
only outward dynamic face points at the center. -/
def tipTile (side : Side) : PhysicalTile := fun direction =>
  if direction = Tile.Construction.Orientation.Side4.layerDown then some (.drop side)
  else if direction = side.towardCenter then some (.claim side)
  else none

/-- The center occupant records which input side won and publishes exactly one
side-private upward escape seam. -/
def claimTile (side : Side) : PhysicalTile := fun direction =>
  if direction = side.towardBase then some (.claim side)
  else if direction = Tile.Construction.Orientation.Side4.layerUp then some (.escape side)
  else none

/-- First winner-only cell in Paper `L1`.  It consumes the side-private escape
seam and deliberately publishes no continuation in this scoped boundary. -/
def escapeL1Tile (side : Side) : PhysicalTile := fun direction =>
  if direction = Tile.Construction.Orientation.Side4.layerDown then some (.escape side)
  else none

def roleTile : Role -> PhysicalTile
  | .root => rootTile
  | .bridge side => bridgeTile side
  | .tip side => tipTile side
  | .centerClaim side => claimTile side
  | .escapeL1 side => escapeL1Tile side

/-- Complete fixed inventory of the scoped boundary system. -/
def tileSet : Finset PhysicalTile := Finset.univ.image roleTile

@[simp]
theorem roleTile_mem_tileSet (role : Role) : roleTile role ∈ tileSet :=
  Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

/-- The side is physically readable from the center tile. -/
theorem claimTile_injective : Function.Injective claimTile := by
  decide

/-- The side is also physically readable from the first `L1` escape tile. -/
theorem escapeL1Tile_injective : Function.Injective escapeL1Tile := by
  decide

/-! ## 2. Two-plane `L0` geometry -/

/-- The one contested lattice cell, on the reach-over plane of `L0`.  Putting
the center at `z = 1` leaves its upward neighbor free in `L1` after victory. -/
def center : Position3 := ![0, 0, 1]

/-- The support root directly below the center, on the base plane of `L0`. -/
def rootPosition : Position3 := ![0, 0, 0]

/-- One arrived tip per side, exactly one horizontal step from the center. -/
def tipPosition (side : Side) : Position3 :=
  Position.translate side.towardBase.step center

/-- The bridge below a tip, in the other plane of `L0`. -/
def bridgePosition (side : Side) : Position3 :=
  Position.translate Tile.Construction.Orientation.Side4.layerDown.step (tipPosition side)

/-- The first fresh winner-only cell above the contested center. -/
def escapePosition : Position3 :=
  Position.translate Tile.Construction.Orientation.Side4.layerUp.step center

private theorem inL0_of_z_zero {p : Position3} (hz : p 2 = 0) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 p := by
  have hdepth : Tile.Construction.Seed.LayerDiscipline.Depth6 p := by
    unfold Tile.Construction.Seed.LayerDiscipline.Depth6
    rw [hz]
    omega
  exact ⟨hdepth,
    (Tile.Construction.Seed.LayerDiscipline.layerOf_L0_iff p hdepth).2 (Or.inl hz)⟩

private theorem inL0_of_z_one {p : Position3} (hz : p 2 = 1) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 p := by
  have hdepth : Tile.Construction.Seed.LayerDiscipline.Depth6 p := by
    unfold Tile.Construction.Seed.LayerDiscipline.Depth6
    rw [hz]
    omega
  exact ⟨hdepth,
    (Tile.Construction.Seed.LayerDiscipline.layerOf_L0_iff p hdepth).2 (Or.inr hz)⟩

private theorem inL1_of_z_two {p : Position3} (hz : p 2 = 2) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L1 p := by
  have hdepth : Tile.Construction.Seed.LayerDiscipline.Depth6 p := by
    unfold Tile.Construction.Seed.LayerDiscipline.Depth6
    rw [hz]
    omega
  exact ⟨hdepth,
    (Tile.Construction.Seed.LayerDiscipline.layerOf_L1_iff p hdepth).2 (Or.inl hz)⟩

theorem center_in_L0 : Tile.Construction.Seed.LayerDiscipline.InLayer .L0 center := by
  exact inL0_of_z_one (by decide)

theorem root_in_L0 : Tile.Construction.Seed.LayerDiscipline.InLayer .L0 rootPosition := by
  exact inL0_of_z_zero (by decide)

theorem tip_in_L0 (side : Side) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 (tipPosition side) := by
  exact inL0_of_z_one (by cases side <;> decide)

theorem bridge_in_L0 (side : Side) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 (bridgePosition side) := by
  exact inL0_of_z_zero (by cases side <;> decide)

theorem escapePosition_in_L1 :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L1 escapePosition := by
  exact inL1_of_z_two (by decide)

theorem tip_ne_center (side : Side) : tipPosition side ≠ center := by
  cases side <;> decide

theorem center_ne_escapePosition : center ≠ escapePosition := by
  decide

/-! ## 3. Checked finite seed -/

inductive SeedSite where
  | root
  | bridge (side : Side)
  | tip (side : Side)
  deriving DecidableEq, Fintype, Repr

def seedSites : List SeedSite :=
  [.root,
    .bridge .north, .bridge .east, .bridge .south, .bridge .west,
    .tip .north, .tip .east, .tip .south, .tip .west]

def sitePosition : SeedSite -> Position3
  | .root => rootPosition
  | .bridge side => bridgePosition side
  | .tip side => tipPosition side

def siteTile : SeedSite -> PhysicalTile
  | .root => rootTile
  | .bridge side => bridgeTile side
  | .tip side => tipTile side

def seedCell (site : SeedSite) : PhysicalSeedCell where
  position := sitePosition site
  tile := siteTile site

def seedManifest : Tile.Checker.FiniteSeed.Manifest 3 Glue :=
  seedSites.map seedCell

theorem seedSite_mem (site : SeedSite) : site ∈ seedSites := by
  cases site with
  | root => simp [seedSites]
  | bridge side => cases side <;> simp [seedSites]
  | tip side => cases side <;> simp [seedSites]

/-- The nine fixture coordinates are genuinely distinct. -/
theorem seed_position_nodup :
    (seedManifest.map Tile.Checker.FiniteSeed.SeedCell.position).Nodup := by
  decide

/-- A literal positive-bond spanning tree.  The first four children are the
bridges; the last four are their tips. -/
def seedTree : Tile.Checker.FiniteSeed.SpanningTreeCert 3 where
  order := seedSites.map sitePosition
  parents :=
    [⟨rootPosition, Tile.Construction.Orientation.Side4.towardBase .north⟩,
      ⟨rootPosition, Tile.Construction.Orientation.Side4.towardBase .east⟩,
      ⟨rootPosition, Tile.Construction.Orientation.Side4.towardBase .south⟩,
      ⟨rootPosition, Tile.Construction.Orientation.Side4.towardBase .west⟩,
      ⟨bridgePosition .north, Tile.Construction.Orientation.Side4.layerUp⟩,
      ⟨bridgePosition .east, Tile.Construction.Orientation.Side4.layerUp⟩,
      ⟨bridgePosition .south, Tile.Construction.Orientation.Side4.layerUp⟩,
      ⟨bridgePosition .west, Tile.Construction.Orientation.Side4.layerUp⟩]

/-- The physical manifest, inventory membership, rooted connectivity and every
parent bond are checked from the literal finite data. -/
theorem seedCheck :
    seedGraphCheckB physics tileSet seedManifest seedTree = true := by
  decide

/-- The actual temperature-one aTAM system used by every theorem below. -/
noncomputable def system : System 3 Glue :=
  systemOfCheckedSeed physics tileSet seedManifest seedTree seedCheck

@[simp] theorem system_temperature : system.temperature = 1 := rfl
@[simp] theorem system_seed : system.seed = seedManifest.raw := rfl
@[simp] theorem system_tileSet : system.tileSet = tileSet := rfl
@[simp] theorem system_glue : system.glue = physics := rfl

theorem sitePosition_in_L0 (site : SeedSite) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 (sitePosition site) := by
  cases site with
  | root => exact root_in_L0
  | bridge side => exact bridge_in_L0 side
  | tip side => exact tip_in_L0 side

theorem seed_position_L0 {position : Position3}
    (hposition : position ∈
      seedManifest.map Tile.Checker.FiniteSeed.SeedCell.position) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  rw [seedManifest, List.map_map] at hposition
  rcases List.mem_map.mp hposition with ⟨site, _hsite, heq⟩
  have hsite := sitePosition_in_L0 site
  have hpositionEq : sitePosition site = position := by
    simpa [seedCell, Function.comp_apply] using heq
  rwa [hpositionEq] at hsite

/-- Every occupied seed cell is in the two physical planes of `L0`. -/
theorem seed_support_L0 :
    ∀ position ∈ system.seedState.1.support,
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  intro position hposition
  change position ∈ system.seed.support at hposition
  rw [system_seed, Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  have hlist : position ∈
      seedManifest.map Tile.Checker.FiniteSeed.SeedCell.position := by
    simpa [Tile.Checker.FiniteSeed.Manifest.supportFinset] using hposition
  exact seed_position_L0 hlist

/-- The exact finite carrier needed by the whole-lattice contact scan. -/
theorem seed_support_confined :
    ∀ position ∈ system.seedState.1.support,
      position ∈ seedManifest.supportFinset := by
  intro position hposition
  change position ∈ system.seed.support at hposition
  rw [system_seed, Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  exact hposition

/-- Every side's physical tip is present in the actual checked seed. -/
theorem seed_tip_value (side : Side) :
    seedManifest.raw (tipPosition side) = some (tipTile side) := by
  have hmem : seedCell (.tip side) ∈ seedManifest := by
    rw [seedManifest]
    exact List.mem_map.mpr ⟨.tip side, seedSite_mem (.tip side), rfl⟩
  have hvalue :=
    Tile.Checker.FiniteSeed.Manifest.raw_apply_of_mem_of_position_nodup
      hmem seed_position_nodup
  simpa [seedCell, sitePosition, siteTile] using hvalue

/-! ## 4. Exact initial contested-center frontier -/

abbrev Candidate := Position3 × PhysicalTile

def claimMove (side : Side) : Candidate := (center, claimTile side)

def claimMoves : Finset Candidate :=
  (Finset.univ : Finset Side).image claimMove

/-- Independent finite contact enumeration: there are no enabled moves anywhere
except the four side-tagged tiles competing for the same center cell. -/
theorem seed_contactMoves_eq :
    Tile.Checker.ContactFrontier.contactMoves
      system system.seedState seedManifest.supportFinset = claimMoves := by
  decide

theorem mem_claimMoves_iff (position : Position3) (tile : PhysicalTile) :
    (position, tile) ∈ claimMoves ↔
      ∃ side : Side, position = center ∧ tile = claimTile side := by
  simp [claimMoves, claimMove, eq_comm]

/-- **Whole-lattice physical classifier.**  This is derived from the literal
contact scan of the checked seed, not assumed in a specification record. -/
theorem initial_canAttach_iff (position : Position3) (tile : PhysicalTile) :
    system.CanAttach system.seedState position tile ↔
      ∃ side : Side, position = center ∧ tile = claimTile side := by
  rw [← Tile.Checker.ContactFrontier.mem_contactMoves_iff_canAttach
      system system_temperature system.seedState seedManifest.supportFinset
      seed_support_confined position tile,
    seed_contactMoves_eq, mem_claimMoves_iff]

theorem claim_canAttach (side : Side) :
    system.CanAttach system.seedState center (claimTile side) :=
  (initial_canAttach_iff center (claimTile side)).2 ⟨side, rfl, rfl⟩

theorem seed_center_vacant : Configuration.Vacant system.seedState.1 center :=
  (claim_canAttach .north).2.1

/-! ## 5. One physical winning state per side -/

def centerCell (side : Side) : PhysicalSeedCell where
  position := center
  tile := claimTile side

def afterManifest (side : Side) : Tile.Checker.FiniteSeed.Manifest 3 Glue :=
  centerCell side :: seedManifest

/-- Reuse the exact seed tree and append the one winning tip-to-center bond. -/
def afterTree (side : Side) : Tile.Checker.FiniteSeed.SpanningTreeCert 3 where
  order := seedTree.order ++ [center]
  parents := seedTree.parents ++ [⟨tipPosition side, side.towardCenter⟩]

theorem afterCheck (side : Side) :
    seedGraphCheckB physics tileSet (afterManifest side) (afterTree side) = true := by
  cases side <;> decide

/-- The checked postclaim raw assembly packaged as a state of the **same**
system.  Producibility is proved below; it is not a field of this definition. -/
noncomputable def afterClaim (side : Side) : system.State :=
  let facts := seedGraphCheckB_sound (afterCheck side)
  ⟨(afterManifest side).raw,
    facts.usesOnly, facts.isAssembly, facts.stable⟩

@[simp]
theorem center_value_afterClaim (winner : Side) :
    (afterClaim winner).1 center = some (claimTile winner) := by
  change (seedManifest.raw.place center (claimTile winner)) center =
    some (claimTile winner)
  exact Configuration.place_same _ _ _

/-- Every arrived tip, including every losing one, remains physically present
after the center is claimed. -/
theorem afterClaim_tip_value (winner side : Side) :
    (afterClaim winner).1 (tipPosition side) = some (tipTile side) := by
  change (seedManifest.raw.place center (claimTile winner)) (tipPosition side) =
    some (tipTile side)
  rw [Configuration.place_of_ne _ _ (tip_ne_center side)]
  exact seed_tip_value side

theorem after_position_L0 (winner : Side) {position : Position3}
    (hposition : position ∈
      (afterManifest winner).map Tile.Checker.FiniteSeed.SeedCell.position) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  simp only [afterManifest, List.map_cons, List.mem_cons] at hposition
  rcases hposition with hcenter | hseed
  · have hp : center = position := hcenter.symm
    rw [← hp]
    exact center_in_L0
  · exact seed_position_L0 hseed

/-- The winner cell and all four arrived approaches are still entirely in
competition layer `L0`. -/
theorem after_support_L0 (winner : Side) :
    ∀ position ∈ (afterClaim winner).1.support,
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  intro position hposition
  change position ∈ (afterManifest winner).raw.support at hposition
  rw [Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  have hlist : position ∈
      (afterManifest winner).map Tile.Checker.FiniteSeed.SeedCell.position := by
    simpa [Tile.Checker.FiniteSeed.Manifest.supportFinset] using hposition
  exact after_position_L0 winner hlist

theorem after_support_confined (winner : Side) :
    ∀ position ∈ (afterClaim winner).1.support,
      position ∈ (afterManifest winner).supportFinset := by
  intro position hposition
  change position ∈ (afterManifest winner).raw.support at hposition
  rw [Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  exact hposition

/-- The unique post-claim move advertised by winner `side`. -/
def escapeMove (side : Side) : Candidate :=
  (escapePosition, escapeL1Tile side)

def escapeMoves (side : Side) : Finset Candidate :=
  {escapeMove side}

theorem mem_escapeMoves_iff (winner : Side)
    (position : Position3) (tile : PhysicalTile) :
    (position, tile) ∈ escapeMoves winner ↔
      position = escapePosition ∧ tile = escapeL1Tile winner := by
  simp [escapeMoves, escapeMove]

/-- **Whole-lattice post-claim classifier.**  Once `winner` occupies the
center, the only enabled placement anywhere in the lattice and anywhere in the
complete inventory is the winner-labelled first `L1` escape tile. -/
theorem afterClaim_contactMoves_eq_escape (winner : Side) :
    Tile.Checker.ContactFrontier.contactMoves
      system (afterClaim winner) (afterManifest winner).supportFinset =
        escapeMoves winner := by
  cases winner <;> decide

theorem afterClaim_canAttach_iff (winner : Side)
    (position : Position3) (tile : PhysicalTile) :
    system.CanAttach (afterClaim winner) position tile ↔
      position = escapePosition ∧ tile = escapeL1Tile winner := by
  rw [← Tile.Checker.ContactFrontier.mem_contactMoves_iff_canAttach
      system system_temperature (afterClaim winner)
      (afterManifest winner).supportFinset
      (after_support_confined winner) position tile,
    afterClaim_contactMoves_eq_escape winner,
    mem_escapeMoves_iff]

theorem escape_canAttach (winner : Side) :
    system.CanAttach (afterClaim winner)
      escapePosition (escapeL1Tile winner) :=
  (afterClaim_canAttach_iff winner escapePosition (escapeL1Tile winner)).2
    ⟨rfl, rfl⟩

/-- The claimed state is genuinely nonterminal: its unique outgoing event is
the winner-only escape into `L1`. -/
theorem afterClaim_not_terminal (winner : Side) :
    ¬ system.Terminal (afterClaim winner) := by
  intro hterminal
  exact hterminal
    (system.attachState (afterClaim winner)
      escapePosition (escapeL1Tile winner) (escape_canAttach winner))
    (system.canAttach_oneStep (afterClaim winner)
      escapePosition (escapeL1Tile winner) (escape_canAttach winner))

def escapeCell (side : Side) : PhysicalSeedCell where
  position := escapePosition
  tile := escapeL1Tile side

def afterEscapeManifest (side : Side) :
    Tile.Checker.FiniteSeed.Manifest 3 Glue :=
  escapeCell side :: afterManifest side

/-- Append the physical center-to-`L1` bond to the already checked claimed
state. -/
def afterEscapeTree (side : Side) :
    Tile.Checker.FiniteSeed.SpanningTreeCert 3 where
  order := (afterTree side).order ++ [escapePosition]
  parents := (afterTree side).parents ++
    [⟨center, Tile.Construction.Orientation.Side4.layerUp⟩]

theorem afterEscapeCheck (side : Side) :
    seedGraphCheckB physics tileSet
      (afterEscapeManifest side) (afterEscapeTree side) = true := by
  cases side <;> decide

/-- The first `L1` postvictory state, still a state of the exact same
`Competition.system`. -/
noncomputable def afterEscape (side : Side) : system.State :=
  let facts := seedGraphCheckB_sound (afterEscapeCheck side)
  ⟨(afterEscapeManifest side).raw,
    facts.usesOnly, facts.isAssembly, facts.stable⟩

@[simp]
theorem escape_value_afterEscape (winner : Side) :
    (afterEscape winner).1 escapePosition =
      some (escapeL1Tile winner) := by
  change ((afterManifest winner).raw.place
      escapePosition (escapeL1Tile winner)) escapePosition =
    some (escapeL1Tile winner)
  exact Configuration.place_same _ _ _

@[simp]
theorem center_value_afterEscape (winner : Side) :
    (afterEscape winner).1 center = some (claimTile winner) := by
  change ((afterManifest winner).raw.place
      escapePosition (escapeL1Tile winner)) center =
    some (claimTile winner)
  rw [Configuration.place_of_ne _ _ center_ne_escapePosition]
  change (seedManifest.raw.place center (claimTile winner)) center =
    some (claimTile winner)
  exact Configuration.place_same _ _ _

theorem afterEscape_position_layers (winner : Side)
    {position : Position3}
    (hposition : position ∈
      (afterEscapeManifest winner).map
        Tile.Checker.FiniteSeed.SeedCell.position) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position ∨
      Tile.Construction.Seed.LayerDiscipline.InLayer .L1 position := by
  simp only [afterEscapeManifest, escapeCell, List.map_cons,
    List.mem_cons] at hposition
  rcases hposition with hescape | hafter
  · have hp : escapePosition = position := hescape.symm
    rw [← hp]
    exact Or.inr escapePosition_in_L1
  · exact Or.inl (after_position_L0 winner hafter)

theorem afterEscape_support_layers (winner : Side) :
    ∀ position ∈ (afterEscape winner).1.support,
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position ∨
        Tile.Construction.Seed.LayerDiscipline.InLayer .L1 position := by
  intro position hposition
  change position ∈ (afterEscapeManifest winner).raw.support at hposition
  rw [Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  have hlist : position ∈
      (afterEscapeManifest winner).map
        Tile.Checker.FiniteSeed.SeedCell.position := by
    simpa [Tile.Checker.FiniteSeed.Manifest.supportFinset] using hposition
  exact afterEscape_position_layers winner hlist

theorem afterEscape_support_confined (winner : Side) :
    ∀ position ∈ (afterEscape winner).1.support,
      position ∈ (afterEscapeManifest winner).supportFinset := by
  intro position hposition
  change position ∈ (afterEscapeManifest winner).raw.support at hposition
  rw [Tile.Checker.FiniteSeed.Manifest.support_raw] at hposition
  exact hposition

/-- The scoped first-segment boundary stops immediately after entering `L1`.
This is a local reconstruction boundary, not a claim that the paper's full
winner-return route ends here. -/
theorem afterEscape_contactMoves_eq_empty (winner : Side) :
    Tile.Checker.ContactFrontier.contactMoves
      system (afterEscape winner)
        (afterEscapeManifest winner).supportFinset = ∅ := by
  cases winner <;> decide

theorem afterEscape_terminal (winner : Side) :
    system.Terminal (afterEscape winner) := by
  apply (system.terminal_iff_no_canAttach (afterEscape winner)).2
  intro position tile hattach
  have hmove :=
    (Tile.Checker.ContactFrontier.mem_contactMoves_iff_canAttach
      system system_temperature (afterEscape winner)
      (afterEscapeManifest winner).supportFinset
      (afterEscape_support_confined winner) position tile).2 hattach
  rw [afterEscape_contactMoves_eq_empty winner] at hmove
  simpa using hmove

/-- The semantic `attachState` made by the real center attachment is exactly
the independently checked postclaim state. -/
theorem attachState_eq_afterClaim (side : Side) :
    system.attachState system.seedState center (claimTile side)
      (claim_canAttach side) = afterClaim side := by
  apply Subtype.ext
  rw [system.attachState_val]
  rfl

/-- The real post-claim attachment is exactly the independently checked `L1`
escape state of the same system. -/
theorem attachState_eq_afterEscape (side : Side) :
    system.attachState (afterClaim side)
      escapePosition (escapeL1Tile side) (escape_canAttach side) =
        afterEscape side := by
  apply Subtype.ext
  rw [system.attachState_val]
  rfl

def claimPlacement (side : Side) : system.Placement :=
  ⟨center, claimTile side⟩

def escapePlacement (side : Side) : system.Placement :=
  ⟨escapePosition, escapeL1Tile side⟩

/-- Every side has a concrete one-event physical winning run. -/
theorem claim_placementRun (side : Side) :
    system.PlacementRun system.seedState [claimPlacement side]
      (afterClaim side) := by
  have hrun :
      system.PlacementRun system.seedState
        [⟨center, claimTile side⟩]
        (system.attachState system.seedState center (claimTile side)
          (claim_canAttach side)) :=
    System.PlacementRun.cons (claim_canAttach side)
      (System.PlacementRun.nil _)
  rw [attachState_eq_afterClaim side] at hrun
  simpa [claimPlacement] using hrun

/-- The same real run through the source-facing finite production relation. -/
theorem claim_finiteProduces (side : Side) :
    system.FiniteProduces system.seedState (afterClaim side) :=
  System.PlacementRun.toFiniteProduces system (claim_placementRun side)

/-- The winner has a concrete one-event continuation from the claimed center
into Paper `L1`. -/
theorem escape_placementRun (side : Side) :
    system.PlacementRun (afterClaim side) [escapePlacement side]
      (afterEscape side) := by
  have hrun :
      system.PlacementRun (afterClaim side)
        [⟨escapePosition, escapeL1Tile side⟩]
        (system.attachState (afterClaim side)
          escapePosition (escapeL1Tile side) (escape_canAttach side)) :=
    System.PlacementRun.cons (escape_canAttach side)
      (System.PlacementRun.nil _)
  rw [attachState_eq_afterEscape side] at hrun
  simpa [escapePlacement] using hrun

theorem escape_finiteProduces (side : Side) :
    system.FiniteProduces (afterClaim side) (afterEscape side) :=
  System.PlacementRun.toFiniteProduces system (escape_placementRun side)

/-- The complete scoped winner trace: one center claim followed by the unique
side-private placement into `L1`. -/
theorem winner_escape_placementRun (side : Side) :
    system.PlacementRun system.seedState
      [claimPlacement side, escapePlacement side] (afterEscape side) := by
  simpa using
    System.PlacementRun.append system
      (claim_placementRun side) (escape_placementRun side)

theorem winner_escape_finiteProduces (side : Side) :
    system.FiniteProduces system.seedState (afterEscape side) :=
  System.PlacementRun.toFiniteProduces system
    (winner_escape_placementRun side)

/-- Every advertised input side can physically win this boundary race and
take the winner-only first step into `L1`. -/
theorem side_can_win (side : Side) :
    ∃ finish : system.State,
      system.PlacementRun system.seedState
        [claimPlacement side, escapePlacement side] finish ∧
      system.FiniteProduces system.seedState finish ∧
      finish.1 center = some (claimTile side) ∧
      finish.1 escapePosition = some (escapeL1Tile side) ∧
      Tile.Construction.Seed.LayerDiscipline.InLayer .L1 escapePosition ∧
      system.Terminal finish :=
  ⟨afterEscape side, winner_escape_placementRun side,
    winner_escape_finiteProduces side, center_value_afterEscape side,
    escape_value_afterEscape side, escapePosition_in_L1,
    afterEscape_terminal side⟩

/-! ## 6. All schedules at the contested center -/

/-- Any one-step out of the real seed is one of the four center wins. -/
theorem oneStep_seed_eq_afterClaim {next : system.State}
    (hstep : system.OneStep system.seedState next) :
    ∃ winner : Side, next = afterClaim winner := by
  obtain ⟨position, tile, hattach, rfl⟩ :=
    (system.oneStep_iff_exists_canAttach system.seedState next).mp hstep
  rcases (initial_canAttach_iff position tile).1 hattach with
    ⟨winner, hposition, htile⟩
  subst position
  subst tile
  refine ⟨winner, ?_⟩
  apply Subtype.ext
  rw [system.attachState_val]
  rfl

/-- Any one-step out of a claimed state is exactly that winner's `L1` escape. -/
theorem oneStep_afterClaim_eq_afterEscape (winner : Side)
    {next : system.State}
    (hstep : system.OneStep (afterClaim winner) next) :
    next = afterEscape winner := by
  obtain ⟨position, tile, hattach, rfl⟩ :=
    (system.oneStep_iff_exists_canAttach (afterClaim winner) next).mp hstep
  rcases (afterClaim_canAttach_iff winner position tile).1 hattach with
    ⟨hposition, htile⟩
  subst position
  subst tile
  apply Subtype.ext
  rw [system.attachState_val]
  rfl

/-- **Complete finite schedule classification.** Every finite production from
the contested-center seed is either the unresolved seed, one of the four
claimed intermediate states, or that same winner's terminal `L1`-escaped
state.  There is no off-center scheduling branch. -/
theorem finiteProduces_finish_cases {finish : system.State}
    (hproduces : system.FiniteProduces system.seedState finish) :
    finish = system.seedState ∨
      ∃ winner : Side,
        finish = afterClaim winner ∨ finish = afterEscape winner := by
  change Relation.ReflTransGen system.OneStep system.seedState finish at hproduces
  induction hproduces with
  | refl => exact Or.inl rfl
  | @tail middle finish hprefix hstep ih =>
      rcases ih with hseed | hwinner
      · subst middle
        rcases oneStep_seed_eq_afterClaim hstep with ⟨winner, hwinner⟩
        exact Or.inr ⟨winner, Or.inl hwinner⟩
      · rcases hwinner with ⟨winner, hclaim | hescape⟩
        · rw [hclaim] at hstep
          exact Or.inr
            ⟨winner, Or.inr
              (oneStep_afterClaim_eq_afterEscape winner hstep)⟩
        · rw [hescape] at hstep
          exact ((afterEscape_terminal winner) finish hstep).elim

/-- The same classification for every explicit chronological `PlacementRun`. -/
theorem placementRun_finish_cases
    {placements : List system.Placement} {finish : system.State}
    (run : system.PlacementRun system.seedState placements finish) :
    finish = system.seedState ∨
      ∃ winner : Side,
        finish = afterClaim winner ∨ finish = afterEscape winner :=
  finiteProduces_finish_cases
    (System.PlacementRun.toFiniteProduces system run)

/-- There is no hidden strict-omega schedule either: every first step is a
claim, every second step is that winner's escape, and the escaped state is
terminal, so the required third omega edge is impossible. -/
theorem produces_finish_cases {finish : system.State}
    (hproduces : system.Produces system.seedState finish) :
    finish = system.seedState ∨
      ∃ winner : Side,
        finish = afterClaim winner ∨ finish = afterEscape winner := by
  rcases hproduces with hfinite | homega
  · exact finiteProduces_finish_cases hfinite
  · rcases homega with ⟨run, _hresult⟩
    have hfirst := run.step 0
    rw [run.start] at hfirst
    rcases oneStep_seed_eq_afterClaim hfirst with ⟨winner, hstateOne⟩
    have hsecond := run.step 1
    rw [hstateOne] at hsecond
    have hstateTwo := oneStep_afterClaim_eq_afterEscape winner hsecond
    have hthird := run.step 2
    rw [hstateTwo] at hthird
    exact ((afterEscape_terminal winner) _ hthird).elim

/-- The unresolved seed is genuinely nonterminal, so every terminal finite
descendant has a winner.  No fairness hypothesis is used. -/
theorem seed_not_terminal : ¬ system.Terminal system.seedState := by
  intro hterminal
  exact hterminal
    (system.attachState system.seedState center (claimTile .north)
      (claim_canAttach .north))
    (system.canAttach_oneStep system.seedState center (claimTile .north)
      (claim_canAttach .north))

theorem terminal_descendant_has_winner {finish : system.State}
    (hproduces : system.FiniteProduces system.seedState finish)
    (hterminal : system.Terminal finish) :
    ∃ winner : Side, finish = afterEscape winner := by
  rcases finiteProduces_finish_cases hproduces with hseed | hwinner
  · rw [hseed] at hterminal
    exact (seed_not_terminal hterminal).elim
  · rcases hwinner with ⟨winner, hclaim | hescape⟩
    · rw [hclaim] at hterminal
      exact (afterClaim_not_terminal winner hterminal).elim
    · exact ⟨winner, hescape⟩

/-! ## 7. Universal winner uniqueness and losing-side blocking -/

/-- Any two side-labelled center placements occurring in one genuine run name
the same side.  This is single-cell occupancy, not a mutex assumption. -/
theorem at_most_one_winner
    {start finish : system.State} {placements : List system.Placement}
    (run : system.PlacementRun start placements finish)
    {first second : Side}
    (hfirst : claimPlacement first ∈ placements)
    (hsecond : claimPlacement second ∈ placements) :
    first = second := by
  exact Tile.Gadgets.Competition.choice_eq_of_center_placements
    system run claimTile_injective
      (by simpa [claimPlacement] using hfirst)
      (by simpa [claimPlacement] using hsecond)

/-- A state cannot record two different winning sides at the shared center. -/
theorem center_records_unique_side
    {state : system.State} {first second : Side}
    (hfirst : state.1 center = some (claimTile first))
    (hsecond : state.1 center = some (claimTile second)) :
    first = second := by
  apply claimTile_injective
  exact Tile.Gadgets.Competition.occupant_unique system hfirst hsecond

/-- Immediately after a winner claims the center, every distinct losing side
is blocked at that **same physical cell** by occupancy. -/
theorem losing_approach_blocked (winner loser : Side)
    (_hne : loser ≠ winner) :
    ¬ system.CanAttach (afterClaim winner) center (claimTile loser) :=
  Tile.Gadgets.Competition.not_canAttach_of_occupied
    system (center_value_afterClaim winner)

/-- The exact local source statement available at this boundary: the losing
tip is physically still present in `L0`, while its attempted center placement
is disabled by the winner's occupant. -/
theorem losing_tip_blocked_and_L0 (winner loser : Side)
    (hne : loser ≠ winner) :
    (afterClaim winner).1 (tipPosition loser) = some (tipTile loser) ∧
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 (tipPosition loser) ∧
      ¬ system.CanAttach (afterClaim winner) center (claimTile loser) :=
  ⟨afterClaim_tip_value winner loser, tip_in_L0 loser,
    losing_approach_blocked winner loser hne⟩

/-- Same-cell exclusion persists through every finite-or-omega descendant. -/
theorem losing_approach_blocked_of_produces
    (winner loser : Side) {later : system.State}
    (hproduces : system.Produces (afterClaim winner) later) :
    ¬ system.CanAttach later center (claimTile loser) :=
  Tile.Gadgets.Competition.not_canAttach_of_produces_occupied
    system hproduces (center_value_afterClaim winner)

/-- Every finite descendant of a claimed state is either that claimed state
or the same winner's escaped state. -/
theorem finiteProduces_afterClaim_finish_cases (winner : Side)
    {finish : system.State}
    (hproduces : system.FiniteProduces (afterClaim winner) finish) :
    finish = afterClaim winner ∨ finish = afterEscape winner := by
  change Relation.ReflTransGen system.OneStep (afterClaim winner) finish
    at hproduces
  induction hproduces with
  | refl => exact Or.inl rfl
  | @tail middle finish hprefix hstep ih =>
      rcases ih with hclaim | hescape
      · rw [hclaim] at hstep
        exact Or.inr (oneStep_afterClaim_eq_afterEscape winner hstep)
      · rw [hescape] at hstep
        exact ((afterEscape_terminal winner) finish hstep).elim

/-- Broad finite/strict-omega post-claim classification.  A strict omega run
cannot start here because it would require a second edge after the unique
escape reaches a terminal state. -/
theorem produces_afterClaim_finish_cases (winner : Side)
    {finish : system.State}
    (hproduces : system.Produces (afterClaim winner) finish) :
    finish = afterClaim winner ∨ finish = afterEscape winner := by
  rcases hproduces with hfinite | homega
  · exact finiteProduces_afterClaim_finish_cases winner hfinite
  · rcases homega with ⟨run, _hresult⟩
    have hfirst := run.step 0
    rw [run.start] at hfirst
    have hstateOne := oneStep_afterClaim_eq_afterEscape winner hfirst
    have hsecond := run.step 1
    rw [hstateOne] at hsecond
    exact ((afterEscape_terminal winner) _ hsecond).elim

/-- A distinct losing side's escape tile is disabled **everywhere**, not only
at the intended escape coordinate.  The complete frontier forces the physical
tile itself to carry the winner's side-private escape identity. -/
theorem losing_escape_tile_blocked (winner loser : Side)
    (hne : loser ≠ winner) :
    ∀ position : Position3,
      ¬ system.CanAttach (afterClaim winner) position (escapeL1Tile loser) := by
  intro position hattach
  have hclassified :=
    (afterClaim_canAttach_iff winner position (escapeL1Tile loser)).1 hattach
  exact hne (escapeL1Tile_injective hclassified.2)

/-- The same loser exclusion holds in every finite-or-omega descendant of the
claimed state. -/
theorem losing_escape_tile_blocked_of_produces
    (winner loser : Side) (hne : loser ≠ winner)
    {later : system.State}
    (hproduces : system.Produces (afterClaim winner) later) :
    ∀ position : Position3,
      ¬ system.CanAttach later position (escapeL1Tile loser) := by
  rcases produces_afterClaim_finish_cases winner hproduces with
      hclaim | hescape
  · rw [hclaim]
    exact losing_escape_tile_blocked winner loser hne
  · rw [hescape]
    intro position
    exact (system.terminal_iff_no_canAttach (afterEscape winner)).1
      (afterEscape_terminal winner) position (escapeL1Tile loser)

/-- Every arrived tip persists in `L0`, and the occupied center continues to
block a fresh center claim, through every finite-or-omega post-claim
descendant. -/
theorem tip_persists_and_center_blocked_of_produces
    (winner side : Side) {later : system.State}
    (hproduces : system.Produces (afterClaim winner) later) :
    later.1 (tipPosition side) = some (tipTile side) ∧
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 (tipPosition side) ∧
      ¬ system.CanAttach later center (claimTile side) := by
  refine ⟨?_, tip_in_L0 side,
    losing_approach_blocked_of_produces winner side hproduces⟩
  exact Tile.Gadgets.Competition.occupied_of_produces
    system hproduces (afterClaim_tip_value winner side)

/-! ## 8. Produced support is confined to `L0 ∪ L1` -/

theorem finiteProduces_support_L0_or_L1 {finish : system.State}
    (hproduces : system.FiniteProduces system.seedState finish) :
    ∀ position ∈ finish.1.support,
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position ∨
        Tile.Construction.Seed.LayerDiscipline.InLayer .L1 position := by
  rcases finiteProduces_finish_cases hproduces with hseed | hwinner
  · rw [hseed]
    intro position hposition
    exact Or.inl (seed_support_L0 position hposition)
  · rcases hwinner with ⟨winner, hclaim | hescape⟩
    · rw [hclaim]
      intro position hposition
      exact Or.inl (after_support_L0 winner position hposition)
    · rw [hescape]
      exact afterEscape_support_layers winner

/-- Broad finite/omega confinement.  The only layer opened after competition
is `L1`; no state of this scoped system reaches `L2` or leaves the six-plane
paper slab. -/
theorem produces_support_L0_or_L1 {finish : system.State}
    (hproduces : system.Produces system.seedState finish) :
    ∀ position ∈ finish.1.support,
      Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position ∨
        Tile.Construction.Seed.LayerDiscipline.InLayer .L1 position := by
  rcases produces_finish_cases hproduces with hseed | hwinner
  · rw [hseed]
    intro position hposition
    exact Or.inl (seed_support_L0 position hposition)
  · rcases hwinner with ⟨winner, hclaim | hescape⟩
    · rw [hclaim]
      intro position hposition
      exact Or.inl (after_support_L0 winner position hposition)
    · rw [hescape]
      exact afterEscape_support_layers winner

#print axioms initial_canAttach_iff
#print axioms claim_placementRun
#print axioms afterClaim_canAttach_iff
#print axioms escape_placementRun
#print axioms winner_escape_placementRun
#print axioms side_can_win
#print axioms finiteProduces_finish_cases
#print axioms produces_finish_cases
#print axioms terminal_descendant_has_winner
#print axioms at_most_one_winner
#print axioms losing_tip_blocked_and_L0
#print axioms losing_escape_tile_blocked_of_produces
#print axioms produces_support_L0_or_L1

end Tile.Construction.Seed.Competition
