/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Locality
import Tile.Gadgets.Composition.Frame
import Tile.Construction.Seed.LayerDiscipline
import Tile.Construction.Seed.ReadWriteBit

/-!
# Spatial foundation for a serial read/write word

The paper places read/write gadgets in a line, but does not prescribe lattice
coordinates for that line.  This file records one chosen coordinate frame.  A
cell has stride eight in the x direction.  The local bit footprint occupies x
coordinates 1 and 2; its collar and escape ring enlarge the complete protected
scan only to `[-1, 4]`.  Consecutive scans are therefore separated by three
unused columns.

This is deliberately only the spatial foundation of File 4.  It proves that
translated local bodies remain in the competition layer and that distinct
protected scans and their complete attachment-view hulls are disjoint.  It
does not yet provide the production adapter that activates one cell from its
predecessor, a contextual transport of the local chronology theorem, a
stuttering logical projection, or word liveness.
In particular, taking a union of the singleton-root File 3 harnesses would be
incorrect: their roots and blocker completion glues are live interfaces, not
passive future fixtures.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ReadWriteWord

open Tile.Geometry
open Tile.Gadgets
open Tile.ATAM

abbrev Position3 := Position 3
abbrev Word := List Tile.Construction.Seed.ReadWriteBit.BitMode

/-- The bit selected by one valid index of a finite word. -/
def modeAt (word : Word) (index : Fin word.length) : Tile.Construction.Seed.ReadWriteBit.BitMode :=
  word.get index

/-- Chosen placement origin for one repeated bounded-capacity cell.  The
coordinate order is a formalization choice; logical order will later be the
proved predecessor/handoff order. -/
def cellOrigin (index : Nat) : Position3 :=
  Tile.Construction.Seed.ReadWriteBit.pt (8 * (index : Int)) 0 0

@[simp]
theorem cellOrigin_z (index : Nat) : cellOrigin index 2 = 0 := by
  rfl

@[simp]
theorem cellOrigin_x (index : Nat) :
    cellOrigin index 0 = 8 * (index : Int) := by
  rfl

/-- Rigid placement of one local protected footprint in the word frame. -/
def cellFootprint (word : Word) (index : Fin word.length) : Footprint 3 :=
  Composition.Footprint.translate (cellOrigin index.1)
    (Tile.Construction.Seed.ReadWriteBit.footprint (modeAt word index))

/-- Every raw-assembly cell that can affect an attachment test at a scanned
position.  This is the exact union of the existing aTAM attachment regions,
not a second informal neighbourhood notion. -/
def viewHull (footprint : Footprint 3) : Finset Position3 :=
  footprint.scanned.biUnion attachmentRegion

@[simp]
theorem mem_viewHull_iff (footprint : Footprint 3) (position : Position3) :
    position ∈ viewHull footprint ↔
      ∃ target ∈ footprint.scanned,
        position ∈ attachmentRegion target := by
  simp [viewHull]

/-- Equality on the view hull supplies the exact local premise needed to
transport every attachment calculation whose target is in the scan. -/
theorem sameAttachmentView_of_eq_on_viewHull
    {PortState : Type*} (footprint : Footprint 3)
    {small large : RawAssembly 3 PortState}
    (hagrees : ∀ position ∈ viewHull footprint,
      small position = large position)
    {target : Position3} (htarget : target ∈ footprint.scanned) :
    SameAttachmentView small large target := by
  intro position hposition
  exact hagrees position
    ((mem_viewHull_iff footprint position).2
      ⟨target, htarget, hposition⟩)

private theorem direction_step_x_bounds (direction : Direction 3) :
    -1 ≤ direction.step 0 ∧ direction.step 0 ≤ 1 := by
  rcases direction with ⟨axis, sign⟩
  by_cases haxis : (0 : Fin 3) = axis
  · subst axis
    cases sign <;> simp [Direction.step, AxisSign.coefficient]
  · simp [Direction.step, haxis]

/-- One exact aTAM attachment view expands an x interval by at most one cell
on each side. -/
theorem attachmentRegion_x_bounds {target position : Position3}
    (hposition : position ∈ attachmentRegion target) :
    target 0 - 1 ≤ position 0 ∧ position 0 ≤ target 0 + 1 := by
  rw [attachmentRegion, Finset.mem_insert] at hposition
  rcases hposition with rfl | hneighbor
  · omega
  · obtain ⟨direction, _, rfl⟩ := Finset.mem_image.mp hneighbor
    have hdirection := direction_step_x_bounds direction
    simp only [Position.translate_apply]
    omega

private theorem rim_x_bounds
    (body : Finset Position3) (lower upper : Int)
    (hbody : ∀ position ∈ body,
      lower ≤ position 0 ∧ position 0 ≤ upper)
    {position : Position3} (hposition : position ∈ rim body) :
    lower - 1 ≤ position 0 ∧ position 0 ≤ upper + 1 := by
  obtain ⟨⟨source, hsource, direction, hstep⟩, _⟩ :=
    (mem_rim_iff body position).mp hposition
  have hsourceBounds := hbody source hsource
  have hdirectionBounds := direction_step_x_bounds direction
  have hx := congrFun hstep 0
  simp only [Position.translate_apply] at hx
  omega

/-- Every local designed bit cell has x coordinate one or two. -/
theorem modePositions_x_bounds (mode : Tile.Construction.Seed.ReadWriteBit.BitMode)
    {position : Position3}
    (hposition : position ∈ Tile.Construction.Seed.ReadWriteBit.modePositions mode) :
    1 ≤ position 0 ∧ position 0 ≤ 2 := by
  rw [Tile.Construction.Seed.ReadWriteBit.modePositions] at hposition
  obtain ⟨slot, _, rfl⟩ := Finset.mem_image.mp hposition
  cases mode <;> cases slot <;>
    norm_num [Tile.Construction.Seed.ReadWriteBit.slotPosition,
        Tile.Construction.Seed.ReadWriteBit.rootPosition,
      Tile.Construction.Seed.ReadWriteBit.risePosition,
          Tile.Construction.Seed.ReadWriteBit.turnPosition,
      Tile.Construction.Seed.ReadWriteBit.preBlockPosition,
          Tile.Construction.Seed.ReadWriteBit.blockerPosition,
      Tile.Construction.Seed.ReadWriteBit.entryPosition,
          Tile.Construction.Seed.ReadWriteBit.returnPosition,
      Tile.Construction.Seed.ReadWriteBit.branchPosition,
          Tile.Construction.Seed.ReadWriteBit.livePosition,
      Tile.Construction.Seed.ReadWriteBit.upPosition,
          Tile.Construction.Seed.ReadWriteBit.downPosition, Tile.Construction.Seed.ReadWriteBit.pt]

private theorem footprint_owned_x_bounds
    (footprint : Footprint 3) (lower upper : Int)
    (hcoreBounds : ∀ position ∈ footprint.core,
      lower ≤ position 0 ∧ position 0 ≤ upper)
    {position : Position3} (hposition : position ∈ footprint.owned) :
    lower - 1 ≤ position 0 ∧ position 0 ≤ upper + 1 := by
  rw [footprint.mem_owned_iff] at hposition
  rcases hposition with hcoreMem | hcollar
  · have h := hcoreBounds position hcoreMem
    omega
  · exact rim_x_bounds footprint.core lower upper hcoreBounds hcollar

private theorem footprint_scanned_x_bounds
    (footprint : Footprint 3) (lower upper : Int)
    (hcore : ∀ position ∈ footprint.core,
      lower ≤ position 0 ∧ position 0 ≤ upper)
    {position : Position3} (hposition : position ∈ footprint.scanned) :
    lower - 2 ≤ position 0 ∧ position 0 ≤ upper + 2 := by
  rw [footprint.mem_scanned_iff] at hposition
  rcases hposition with howned | hescape
  · have h := footprint_owned_x_bounds footprint lower upper hcore howned
    omega
  · have h := rim_x_bounds footprint.owned (lower - 1) (upper + 1)
      (by
        intro ownedPosition hownedPosition
        exact footprint_owned_x_bounds footprint lower upper hcore
          hownedPosition)
      hescape
    constructor <;> omega

/-- Exact affine x bound for a point in any translated scan whose core lies in
the local x interval `[1,2]`. -/
theorem translated_scanned_x_bounds
    (footprint : Footprint 3)
    (hcore : ∀ position ∈ footprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    (index : Nat) {source : Position3}
    (hsource : source ∈ footprint.scanned) :
    8 * (index : Int) - 1 ≤
        Position.translate (cellOrigin index) source 0 ∧
      Position.translate (cellOrigin index) source 0 ≤
        8 * (index : Int) + 4 := by
  have hbounds := footprint_scanned_x_bounds footprint 1 2 hcore hsource
  simp only [Position.translate_apply, cellOrigin_x]
  omega

/-- Exact affine x bound for every cell that can influence attachment at a
translated scan target.  Relative to a local core in `[1,2]`, the collar,
escape ring, and attachment view give the interval `[-2,5]`. -/
theorem translated_viewHull_x_bounds
    (footprint : Footprint 3)
    (hcore : ∀ position ∈ footprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    (index : Nat) {position : Position3}
    (hposition : position ∈
      viewHull (Composition.Footprint.translate
        (cellOrigin index) footprint)) :
    8 * (index : Int) - 2 ≤ position 0 ∧
      position 0 ≤ 8 * (index : Int) + 5 := by
  rw [mem_viewHull_iff] at hposition
  obtain ⟨target, htarget, hview⟩ := hposition
  rw [Composition.Footprint.translate_scanned] at htarget
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp htarget
  have htargetBounds := translated_scanned_x_bounds footprint
    hcore index hsource
  have hpositionBounds := attachmentRegion_x_bounds hview
  constructor <;> omega

/-- Distinct word cells have disjoint complete scans.  This is stronger than
core non-overlap: later contextual attachment proofs may inspect both the
collar and the escape ring without reading another cell's private region. -/
theorem translated_scanned_disjoint
    (firstFootprint secondFootprint : Footprint 3)
    (hfirstCore : ∀ position ∈ firstFootprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    (hsecondCore : ∀ position ∈ secondFootprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    {first second : Nat} (hne : first ≠ second) :
    Disjoint
      (Composition.Footprint.translate
        (cellOrigin first) firstFootprint).scanned
      (Composition.Footprint.translate
        (cellOrigin second) secondFootprint).scanned := by
  rw [Composition.Footprint.translate_scanned,
    Composition.Footprint.translate_scanned, Finset.disjoint_left]
  intro position hfirst hsecond
  obtain ⟨firstSource, hfirstSource, rfl⟩ := Finset.mem_image.mp hfirst
  obtain ⟨secondSource, hsecondSource, heq⟩ := Finset.mem_image.mp hsecond
  have hfirstBounds := translated_scanned_x_bounds firstFootprint
    hfirstCore first hfirstSource
  have hsecondBounds := translated_scanned_x_bounds secondFootprint
    hsecondCore second hsecondSource
  have hx := congrFun heq 0
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> omega

/-- Distinct stride-eight cells have disjoint complete attachment-view hulls.
This is the finite locality boundary needed for later contextual chronology
transport; it does not assert that either cell is activated. -/
theorem translated_viewHull_disjoint
    (firstFootprint secondFootprint : Footprint 3)
    (hfirstCore : ∀ position ∈ firstFootprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    (hsecondCore : ∀ position ∈ secondFootprint.core,
      1 ≤ position 0 ∧ position 0 ≤ 2)
    {first second : Nat} (hne : first ≠ second) :
    Disjoint
      (viewHull (Composition.Footprint.translate
        (cellOrigin first) firstFootprint))
      (viewHull (Composition.Footprint.translate
        (cellOrigin second) secondFootprint)) := by
  rw [Finset.disjoint_left]
  intro position hfirst hsecond
  have hfirstBounds := translated_viewHull_x_bounds firstFootprint
    hfirstCore first hfirst
  have hsecondBounds := translated_viewHull_x_bounds secondFootprint
    hsecondCore second hsecond
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> omega

/-- Every local designed bit cell belongs to the competition layer `L0`. -/
theorem modePositions_in_L0 (mode : Tile.Construction.Seed.ReadWriteBit.BitMode)
    {position : Position3}
    (hposition : position ∈ Tile.Construction.Seed.ReadWriteBit.modePositions mode) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  rw [Tile.Construction.Seed.ReadWriteBit.modePositions] at hposition
  obtain ⟨slot, _, rfl⟩ := Finset.mem_image.mp hposition
  cases mode <;> cases slot <;>
    norm_num [Tile.Construction.Seed.LayerDiscipline.InLayer,
        Tile.Construction.Seed.LayerDiscipline.Depth6,
      Tile.Construction.Seed.LayerDiscipline.layerOf,
          Tile.Construction.Seed.ReadWriteBit.slotPosition,
      Tile.Construction.Seed.ReadWriteBit.rootPosition,
          Tile.Construction.Seed.ReadWriteBit.risePosition,
      Tile.Construction.Seed.ReadWriteBit.turnPosition,
          Tile.Construction.Seed.ReadWriteBit.preBlockPosition,
      Tile.Construction.Seed.ReadWriteBit.blockerPosition,
          Tile.Construction.Seed.ReadWriteBit.entryPosition,
      Tile.Construction.Seed.ReadWriteBit.returnPosition,
          Tile.Construction.Seed.ReadWriteBit.branchPosition,
      Tile.Construction.Seed.ReadWriteBit.livePosition,
          Tile.Construction.Seed.ReadWriteBit.upPosition,
      Tile.Construction.Seed.ReadWriteBit.downPosition, Tile.Construction.Seed.ReadWriteBit.pt,
          Matrix.cons_val_two]

/-- Translation along the word axis preserves the two physical planes of the
competition layer. -/
theorem cell_core_in_L0 (word : Word) (index : Fin word.length)
    {position : Position3}
    (hposition : position ∈ (cellFootprint word index).core) :
    Tile.Construction.Seed.LayerDiscipline.InLayer .L0 position := by
  rw [cellFootprint, Composition.Footprint.translate_core,
    Tile.Construction.Seed.ReadWriteBit.footprint_core] at hposition
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hposition
  have hlocal := modePositions_in_L0 (modeAt word index) hsource
  have hz : source 2 = 0 ∨ source 2 = 1 :=
    (Tile.Construction.Seed.LayerDiscipline.layerOf_L0_iff source hlocal.1).mp hlocal.2
  have hsourceDepth : 0 ≤ source 2 ∧ source 2 < 6 := by
    simpa only [Tile.Construction.Seed.LayerDiscipline.Depth6] using hlocal.1
  have hdepth : Tile.Construction.Seed.LayerDiscipline.Depth6
      (Position.translate (cellOrigin index.1) source) := by
    unfold Tile.Construction.Seed.LayerDiscipline.Depth6
    simpa only [Position.translate_apply, cellOrigin_z, zero_add] using hsourceDepth
  refine ⟨hdepth,
    (Tile.Construction.Seed.LayerDiscipline.layerOf_L0_iff _ hdepth).mpr ?_⟩
  simpa only [Position.translate_apply, cellOrigin_z, zero_add] using hz

#print axioms translated_scanned_disjoint
#print axioms sameAttachmentView_of_eq_on_viewHull
#print axioms translated_viewHull_disjoint
#print axioms cell_core_in_L0

end Tile.Construction.Seed.ReadWriteWord
