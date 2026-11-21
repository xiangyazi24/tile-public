/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReaderGeometry
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.WriterKey
import Tile.Gadgets.SerialTile

/-!
# Fresh phase-separated reader inventory

This module builds the legacy-free local reader physical component for the
final counter protocol.  It contains the complete reader-owned tile alphabet,
boundary overlay specification, internal forward-bond classifier, and the
frozen twelve-row arithmetic table.

No `CanAttach`, `OnlyMove`, frontier, reachability, schedule, or global
final-system theorem is stated here.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. Reader glue and role carriers -/

inductive ReaderGlue where
  | hubIn    (c : PassCtl)
  | door     (c : PassCtl) (b : Bool)
  | readOut  (c : PassCtl) (b : Bool)
  | writerIn (k : WriterKey)
  | eow      (c : PassCtl)
  deriving DecidableEq, Fintype, Repr

inductive ReaderRole where
  | hub   (c : PassCtl)
  | first (c : PassCtl) (b : Bool)
  | elbow (c : PassCtl) (b : Bool)
  deriving DecidableEq, Fintype, Repr

theorem card_readerGlue : Fintype.card ReaderGlue = 45 := by decide

theorem card_readerRole : Fintype.card ReaderRole = 30 := by decide

/-! ## 3. Face tables -/

def readerHubTile (c : PassCtl) : TileType 3 (GluePort ReaderGlue) :=
  fun d =>
    if d = finalWest then some (.hubIn c)
    else if d = finalUp then some (.door c false)
    else if d = finalDown then some (.door c true)
    else if d = finalOutward then some (.eow c)
    else none

def readerFirstTile (c : PassCtl) (b : Bool) :
    TileType 3 (GluePort ReaderGlue) :=
  fun d =>
    if d = finalBlockerDirection b then some (.door c b)
    else if d = finalEast then some (.readOut c b)
    else none

def readerElbowTile (c : PassCtl) (b : Bool) :
    TileType 3 (GluePort ReaderGlue) :=
  fun d =>
    if d = finalWest then some (.readOut c b)
    else if d = finalReaderDirection b then some (.writerIn (writerKey c b))
    else none

def readerTile : ReaderRole → TileType 3 (GluePort ReaderGlue)
  | .hub c     => readerHubTile c
  | .first c b => readerFirstTile c b
  | .elbow c b => readerElbowTile c b

/-! ## 4. Named face equations

Each proof unfolds `readerTile` and the concrete tile function, then uses
`split_ifs` to resolve the direction comparisons.  The `<;> decide` discharges
all direction-inequality subgoals. -/

-- Hub
@[simp] theorem readerTile_hub_west (c : PassCtl) :
    readerTile (.hub c) finalWest = some (.hubIn c) := by
  simp only [readerTile]; unfold readerHubTile; simp

@[simp] theorem readerTile_hub_up (c : PassCtl) :
    readerTile (.hub c) finalUp = some (.door c false) := by
  simp only [readerTile]; show readerHubTile c finalUp = _
  unfold readerHubTile
  have h1 : ¬(finalUp = finalWest) := by decide
  simp [h1]

@[simp] theorem readerTile_hub_dn (c : PassCtl) :
    readerTile (.hub c) finalDown = some (.door c true) := by
  simp only [readerTile]; show readerHubTile c finalDown = _
  unfold readerHubTile
  have h1 : ¬(finalDown = finalWest) := by decide
  have h2 : ¬(finalDown = finalUp) := by decide
  simp [h1, h2]

@[simp] theorem readerTile_hub_outw (c : PassCtl) :
    readerTile (.hub c) finalOutward = some (.eow c) := by
  simp only [readerTile]; show readerHubTile c finalOutward = _
  unfold readerHubTile
  have h1 : ¬(finalOutward = finalWest) := by decide
  have h2 : ¬(finalOutward = finalUp) := by decide
  have h3 : ¬(finalOutward = finalDown) := by decide
  simp [h1, h2, h3]

@[simp] theorem readerTile_hub_east_blank (c : PassCtl) :
    readerTile (.hub c) finalEast = none := by
  simp only [readerTile]; show readerHubTile c finalEast = _
  unfold readerHubTile
  have h1 : ¬(finalEast = finalWest) := by decide
  have h2 : ¬(finalEast = finalUp) := by decide
  have h3 : ¬(finalEast = finalDown) := by decide
  have h4 : ¬(finalEast = finalOutward) := by decide
  simp [h1, h2, h3, h4]

@[simp] theorem readerTile_hub_inw_blank (c : PassCtl) :
    readerTile (.hub c) finalInward = none := by
  simp only [readerTile]; show readerHubTile c finalInward = _
  unfold readerHubTile
  have h1 : ¬(finalInward = finalWest) := by decide
  have h2 : ¬(finalInward = finalUp) := by decide
  have h3 : ¬(finalInward = finalDown) := by decide
  have h4 : ¬(finalInward = finalOutward) := by decide
  simp [h1, h2, h3, h4]

-- First reader
@[simp] theorem readerTile_first_input (c : PassCtl) (b : Bool) :
    readerTile (.first c b) (finalBlockerDirection b) = some (.door c b) := by
  simp only [readerTile]; show readerFirstTile c b (finalBlockerDirection b) = _
  simp [readerFirstTile]

@[simp] theorem readerTile_first_east (c : PassCtl) (b : Bool) :
    readerTile (.first c b) finalEast = some (.readOut c b) := by
  simp only [readerTile]; show readerFirstTile c b finalEast = _
  unfold readerFirstTile
  cases b <;> simp [finalBlockerDirection, finalEast, finalDown, finalUp]

@[simp] theorem readerTile_first_west_blank (c : PassCtl) (b : Bool) :
    readerTile (.first c b) finalWest = none := by
  simp only [readerTile]; show readerFirstTile c b finalWest = _
  unfold readerFirstTile
  cases b <;> simp [finalBlockerDirection, finalWest, finalDown, finalUp, finalEast]

@[simp] theorem readerTile_first_reader_blank (c : PassCtl) (b : Bool) :
    readerTile (.first c b) (finalReaderDirection b) = none := by
  simp only [readerTile]; show readerFirstTile c b (finalReaderDirection b) = _
  unfold readerFirstTile
  cases b <;> simp [finalBlockerDirection, finalReaderDirection, finalUp, finalDown,
    finalEast]

@[simp] theorem readerTile_first_outw_blank (c : PassCtl) (b : Bool) :
    readerTile (.first c b) finalOutward = none := by
  simp only [readerTile]; show readerFirstTile c b finalOutward = _
  unfold readerFirstTile
  cases b <;> simp [finalBlockerDirection, finalOutward, finalDown, finalUp, finalEast]

@[simp] theorem readerTile_first_inw_blank (c : PassCtl) (b : Bool) :
    readerTile (.first c b) finalInward = none := by
  simp only [readerTile]; show readerFirstTile c b finalInward = _
  unfold readerFirstTile
  cases b <;> simp [finalBlockerDirection, finalInward, finalDown, finalUp, finalEast]

-- Elbow
@[simp] theorem readerTile_elbow_west (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) finalWest = some (.readOut c b) := by
  simp only [readerTile]; show readerElbowTile c b finalWest = _
  simp [readerElbowTile]

@[simp] theorem readerTile_elbow_writer (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) (finalReaderDirection b) =
      some (.writerIn (writerKey c b)) := by
  simp only [readerTile]; show readerElbowTile c b (finalReaderDirection b) = _
  unfold readerElbowTile
  cases b <;> simp [finalReaderDirection, finalWest, finalUp, finalDown]

@[simp] theorem readerTile_elbow_axis_blank (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) (finalBlockerDirection b) = none := by
  simp only [readerTile]; show readerElbowTile c b (finalBlockerDirection b) = _
  unfold readerElbowTile
  cases b <;> simp [finalBlockerDirection, finalReaderDirection, finalWest, finalUp,
    finalDown]

@[simp] theorem readerTile_elbow_east_blank (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) finalEast = none := by
  simp only [readerTile]; show readerElbowTile c b finalEast = _
  unfold readerElbowTile
  cases b <;> simp [finalReaderDirection, finalWest, finalEast, finalUp, finalDown]

@[simp] theorem readerTile_elbow_outw_blank (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) finalOutward = none := by
  simp only [readerTile]; show readerElbowTile c b finalOutward = _
  unfold readerElbowTile
  cases b <;> simp [finalReaderDirection, finalWest, finalOutward, finalUp, finalDown]

@[simp] theorem readerTile_elbow_inw_blank (c : PassCtl) (b : Bool) :
    readerTile (.elbow c b) finalInward = none := by
  simp only [readerTile]; show readerElbowTile c b finalInward = _
  unfold readerElbowTile
  cases b <;> simp [finalReaderDirection, finalWest, finalInward, finalUp, finalDown]

/-! ## 5. Tile set and role fiber -/

def readerTileSet : Finset (TileType 3 (GluePort ReaderGlue)) :=
  Finset.univ.image readerTile

@[simp] theorem mem_readerTileSet_iff
    (t : TileType 3 (GluePort ReaderGlue)) :
    t ∈ readerTileSet ↔ ∃ r : ReaderRole, readerTile r = t := by
  simp [readerTileSet]

def readerRoleFiber (t : TileType 3 (GluePort ReaderGlue)) :
    Finset ReaderRole :=
  Finset.univ.filter fun r => readerTile r = t

@[simp] theorem mem_readerRoleFiber_iff (r : ReaderRole)
    (t : TileType 3 (GluePort ReaderGlue)) :
    r ∈ readerRoleFiber t ↔ readerTile r = t := by
  simp [readerRoleFiber]

/-! ## 6. Reader-facing boundary overlay -/

inductive ReaderBoundaryRole where
  | seedLauncher
  | lowerLanding (k : ReturnKind)
  | upperLanding (k : ReturnKind)
  | writerEntry  (k : WriterKey)
  | writerExit   (k : WriterKey)
  | eowEntry     (c : PassCtl)
  | blocker      (b : Bool)
  | axisEndpoint
  | sentinel
  deriving DecidableEq, Fintype, Repr

def launchCtl : ReturnKind → PassCtl
  | .toScan => PassCtl.scanLaunch
  | .toDec  => PassCtl.decLaunch

def boundaryPort : ReaderBoundaryRole → Tile.Geometry.Direction 3 →
    GluePort ReaderGlue
  | .seedLauncher, d =>
      if d = finalEast then some (.hubIn PassCtl.scanLaunch) else none
  | .lowerLanding k, d =>
      if d = finalEast then some (.hubIn (launchCtl k)) else none
  | .writerEntry k, d =>
      if d = finalBlockerDirection k.1.input then some (.writerIn k) else none
  | .writerExit k, d =>
      if d = finalEast then some (.hubIn k.1.next) else none
  | .eowEntry c, d =>
      if d = finalInward then some (.eow c) else none
  | _, _ => none

@[simp] theorem boundaryPort_upperLanding_east (k : ReturnKind) :
    boundaryPort (.upperLanding k) finalEast = none := rfl

@[simp] theorem boundaryPort_blocker_blank (b : Bool) :
    boundaryPort (.blocker b) (finalReaderDirection b) = none := rfl

@[simp] theorem boundaryPort_axis_up_blank :
    boundaryPort .axisEndpoint finalUp = none := rfl

@[simp] theorem boundaryPort_axis_dn_blank :
    boundaryPort .axisEndpoint finalDown = none := rfl

@[simp] theorem boundaryPort_sentinel_inw_blank :
    boundaryPort .sentinel finalInward = none := rfl

/-! ## 7. Internal forward-bond classifier -/

def readerPhysics : GluePhysics ReaderGlue where
  strength := fun _ => 1

inductive ReaderForwardBond where
  | hub_first   (c : PassCtl) (b : Bool)
  | first_elbow (c : PassCtl) (b : Bool)
  deriving DecidableEq, Fintype, Repr

def ReaderForwardBond.source : ReaderForwardBond → ReaderRole
  | .hub_first c _   => .hub c
  | .first_elbow c b => .first c b

def ReaderForwardBond.target : ReaderForwardBond → ReaderRole
  | .hub_first c b   => .first c b
  | .first_elbow c b => .elbow c b

def ReaderForwardBond.direction : ReaderForwardBond → Tile.Geometry.Direction 3
  | .hub_first _ b   => finalReaderDirection b
  | .first_elbow _ _ => finalEast

def ReaderForwardBond.glue : ReaderForwardBond → ReaderGlue
  | .hub_first c b   => .door c b
  | .first_elbow c b => .readOut c b

theorem ReaderForwardBond.source_face (bond : ReaderForwardBond) :
    readerTile bond.source bond.direction = some bond.glue := by
  cases bond with
  | hub_first c b =>
    change readerTile (.hub c) (finalReaderDirection b) = some (.door c b)
    cases b <;> simp [finalReaderDirection]
  | first_elbow c b =>
    change readerTile (.first c b) finalEast = some (.readOut c b)
    simp

theorem ReaderForwardBond.target_face (bond : ReaderForwardBond) :
    readerTile bond.target bond.direction.opposite = some bond.glue := by
  cases bond with
  | hub_first c b =>
    simp only [target, direction]
    rw [finalReaderDirection_opposite]
    simp [glue]
  | first_elbow c b =>
    simp only [target, direction]
    have : finalEast.opposite = finalWest := by decide
    rw [this]; simp [glue]

theorem ReaderForwardBond.positive (bond : ReaderForwardBond) :
    0 < bondStrength readerPhysics.interactionLaw
      (readerTile bond.source) (readerTile bond.target) bond.direction := by
  rw [bondStrength]
  change 0 < readerPhysics.bond
    (readerTile bond.source bond.direction)
    (readerTile bond.target bond.direction.opposite)
  rw [bond.source_face, bond.target_face]
  simp [readerPhysics, GluePhysics.bond]

theorem hub_first_positive_bond (c : PassCtl) (b : Bool) :
    0 < bondStrength readerPhysics.interactionLaw
      (readerTile (.hub c)) (readerTile (.first c b))
      (finalReaderDirection b) :=
  ReaderForwardBond.positive (.hub_first c b)

theorem first_elbow_positive_bond (c : PassCtl) (b : Bool) :
    0 < bondStrength readerPhysics.interactionLaw
      (readerTile (.first c b)) (readerTile (.elbow c b)) finalEast :=
  ReaderForwardBond.positive (.first_elbow c b)

/-! ## 7b. Direction-sensitive consumer/source role fibers -/

private theorem readerRole_ext_hub {c c' : PassCtl}
    (h : ReaderGlue.hubIn c' = ReaderGlue.hubIn c) : c' = c := by
  injection h

private theorem readerRole_ext_door {c c' : PassCtl} {b b' : Bool}
    (h : ReaderGlue.door c' b' = ReaderGlue.door c b) : c' = c ∧ b' = b := by
  injection h with h1 h2; exact ⟨h1, h2⟩

private theorem readerRole_ext_readOut {c c' : PassCtl} {b b' : Bool}
    (h : ReaderGlue.readOut c' b' = ReaderGlue.readOut c b) : c' = c ∧ b' = b := by
  injection h with h1 h2; exact ⟨h1, h2⟩

private theorem readerRole_ext_eow {c c' : PassCtl}
    (h : ReaderGlue.eow c' = ReaderGlue.eow c) : c' = c := by
  injection h

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_hubIn_consumer (c : PassCtl) (r : ReaderRole) :
    readerTile r finalWest = some (.hubIn c) ↔ r = .hub c := by
  cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast] <;>
    tauto

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_door_consumer (c : PassCtl) (b : Bool) (r : ReaderRole) :
    readerTile r (finalBlockerDirection b) = some (.door c b) ↔
      r = .first c b := by
  cases b <;> cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast] <;>
    tauto

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_readOut_consumer (c : PassCtl) (b : Bool) (r : ReaderRole) :
    readerTile r finalWest = some (.readOut c b) ↔ r = .elbow c b := by
  cases b <;> cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast] <;>
    tauto

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_door_source (c : PassCtl) (b : Bool) (r : ReaderRole) :
    readerTile r (finalReaderDirection b) = some (.door c b) ↔ r = .hub c := by
  cases b <;> cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast] <;>
    tauto

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_readOut_source (c : PassCtl) (b : Bool) (r : ReaderRole) :
    readerTile r finalEast = some (.readOut c b) ↔ r = .first c b := by
  cases b <;> cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast] <;>
    tauto

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem readerTile_eow_source (c : PassCtl) (r : ReaderRole) :
    readerTile r finalOutward = some (.eow c) ↔ r = .hub c := by
  cases r <;> (try cases ‹Bool›) <;>
    simp [readerTile, readerHubTile, readerFirstTile, readerElbowTile,
      finalBlockerDirection, finalReaderDirection,
      finalDown, finalUp, finalWest, finalEast, finalOutward] <;>
    tauto

/-! ## 8. Twelve-row table check -/

def rowTableCheck : Bool :=
  decide (∀ c : PassCtl, ∀ b : Bool,
    (writerKey c b).1.input = b ∧
    (writerKey c b).1.output = writtenBit c b ∧
    (writerKey c b).1.next = nextCtl c b ∧
    finalReaderDirection b ≠ finalBlockerDirection b)

theorem rowTableCheck_eq_true : rowTableCheck = true := by decide

/-! ## 9. Glue relabeling for later global composition -/

def relabelReaderTile {G : Type*} [DecidableEq G]
    (ι : ReaderGlue ↪ G)
    (t : TileType 3 (GluePort ReaderGlue)) :
    TileType 3 (GluePort G) :=
  fun d => (t d).map ι

def relabeledReaderTileSet {G : Type*} [DecidableEq G]
    (ι : ReaderGlue ↪ G) :
    Finset (TileType 3 (GluePort G)) :=
  readerTileSet.image (relabelReaderTile ι)

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
