/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SeedInventory
public import Tile.Section4.U4.FamilySeedTdn12Runtime

@[expose] public section


/-! Odd macroseed frames turn in the opposite sense to the installed frame of the same
index: branch `k` turns by `qt k = rhoPow (sideIdx k)`.  After the seed odd-branch
repair (option a1) its runtime tag is `sideIdx k`, so its keys are the standard
frame-`sideIdx k` images of their sources (`runtime_tile_odd_corrected_frame`); no
half-turn and no catalog extension is needed.  This file does not add tiles to the
installed catalog. -/
set_option autoImplicit false
namespace Tile.Section4.U4.R5SeedOddRuntimeTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3 MacroSeedR5Valid MacroSeedR5Glue
open R5SeedInventory FamilyF0TaggedCore Tile.Checker.TreeStock

/-- The source face pulled back by an odd macroseed turn is the face pulled
back by the installed turn followed by a half-turn. This is only geometry. -/
theorem odd_inverse_direction (k : Fin 4) (hk : k = 1 ∨ k = 3)
    (d : Direction 3) :
    (qt k).inverse.rotateDirection d =
      QuarterTurn.two.inverse.rotateDirection
        ((QT.rhoPow k.val).inverse.rotateDirection d) := by
  rcases hk with rfl | rfl <;>
    rcases d with ⟨i, s⟩ <;> fin_cases i <;> cases s <;> rfl

/-- Corrected installed-frame equation: on every side, a runtime-only key of branch `k`
is the standard frame-`sideIdx k` image of its source (`R5SeedInventory.runtime_tile_frame`). -/
theorem runtime_tile_odd_corrected_frame
    (k : Fin 4) (_hk : k = 1 ∨ k = 3)
    (t : SeedColumns.PTile) (hr : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      GlueLift.liftTile render
        ((FrameAction.standard String).rotateTile (MacroSeedR5Lane.sideIdx k)
          (GlueLift.liftTile (FrameAction.tag0 String) (mapTile labelName t))) :=
  runtime_tile_frame k t hr

/-- The native fork family has an incoming west face. Its half-turn has no
west face, so even allowing every pass and parity cannot provide this role.
This is a source-owner obstruction, not whole-inventory nonmembership. -/
theorem half_turn_fork_not_forkFamily
    (j : TdnStructuralCore.Pass) (p : TdnStructuralCore.Parity) :
    rotateTile .two (TdnStructuralGuideFork.forkTile j p) ∉
      TdnStructuralGuideFork.forkFamily.stock := by
  intro h
  obtain ⟨⟨j', p'⟩, he⟩ := Family.mem_stock.mp h
  have hf := congrFun he xm
  change TdnStructuralGuideFork.forkTile j' p' xm =
    rotateTile .two (TdnStructuralGuideFork.forkTile j p) xm at hf
  rw [TdnStructuralGuideFork.forkTile_incoming] at hf
  simp [rotateTile, TdnStructuralGuideFork.forkTile,
    TdmStructuralNorth.tile3, QuarterTurn.inverse, QuarterTurn.rotateDirection,
    QuarterTurn.rotateAxis, QuarterTurn.rotateSign, AxisSign.opposite,
    xm, yp, zp] at hf

/-! The exact source role envelope is pass 12, even parity, both bit
stations, both seven-link station bridges, the 63 guide cells, the fork,
and every keyed sheared route role. Across first/last flags all route roles
occur. Connecting this source envelope to numeric branch entries still needs
a forward and reverse importer certificate; no generated-list equality is
used or asserted here. -/

/-- Compatibility name for the source-native station bound. -/
abbrev stationCount := FamilySeedTdn12Runtime.stationCount

/-- Compatibility name for the source-native role language. -/
abbrev SourceRole := FamilySeedTdn12Runtime.SourceRole

namespace SourceRole
export FamilySeedTdn12Runtime.SourceRole (station stationBridge guide fork route)
end SourceRole

/-- Compatibility interpretation of a source-native role. -/
abbrev sourceTile := FamilySeedTdn12Runtime.sourceTile

/-- Compatibility name for the exact source-native envelope. -/
abbrev sourceFamily := FamilySeedTdn12Runtime.sourceFamily

/-- Every source role remains supplied by its original TDN constructor. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ FamilyF0TdnStructural.componentFamily.stock :=
  FamilySeedTdn12Runtime.sourceTile_mem_component r

/-- Macroseed geometry and the served side's tag `sideIdx k` on a source tile. -/
def sourceImage (k : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile (fun l => render (l, MacroSeedR5Lane.sideIdx k)) (rotateTile (qt k) u)

/-- A candidate additive extension, defined from source constructors only.
It is not substituted into the catalog anywhere in this file. -/
def oddSourceExtension (old : Finset (PhysicalTile 3 String)) :
    Finset (PhysicalTile 3 String) :=
  old ∪ sourceFamily.stock.image (sourceImage 1) ∪
    sourceFamily.stock.image (sourceImage 3)

/-- The candidate is the least additive extension containing both required
odd source images. Minimality relative to numeric SideKey additionally needs
the unproved forward/reverse source importer. -/
theorem oddSourceExtension_least (old candidate : Finset (PhysicalTile 3 String)) :
    oddSourceExtension old ⊆ candidate ↔
      old ⊆ candidate ∧
      (∀ r : SourceRole, sourceImage 1 (sourceTile r) ∈ candidate) ∧
      (∀ r : SourceRole, sourceImage 3 (sourceTile r) ∈ candidate) := by
  simp only [oddSourceExtension, Finset.union_subset_iff]
  have image_iff (k : Fin 4) :
      sourceFamily.stock.image (sourceImage k) ⊆ candidate ↔
        ∀ r : SourceRole, sourceImage k (sourceTile r) ∈ candidate := by
    constructor
    · intro h r
      exact h (Finset.mem_image.mpr
        ⟨sourceTile r, Family.mem_stock.mpr ⟨r, rfl⟩, rfl⟩)
    · intro h t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨r, rfl⟩ := Family.mem_stock.mp hu
      exact h r
  rw [image_iff, image_iff]
  exact and_assoc

#print axioms sourceTile_mem_component
#print axioms oddSourceExtension_least
#print axioms runtime_tile_odd_corrected_frame
#print axioms half_turn_fork_not_forkFamily
end Tile.Section4.U4.R5SeedOddRuntimeTransport
