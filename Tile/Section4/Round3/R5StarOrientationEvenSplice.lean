/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationCone
import Tile.Section4.Round3.R5StarQ6ESealContact

/-!
# Orientation cone, even splice: Q6ESTITCH and the retained even seal

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`), in the form of
`R5StarOrientationOddCore`: the 297 Q6ESTITCH roles (even working reset, reset forks, even
periodic return, cap re-entry) and the retained even-seal roles of the structural Q6E source, in
every installed frame `turn`.

* `tileRaw`, `input` (the family input faces), rfl equation lemmas (use them with `rw`);
* `hin`: every input face is nonblank; `star_mem`, `tile_mem`: every source tile is a nonblank U*
  tile;
* `Case s`: the `ConeLaw` clause of one source with children in this block;
* `stitch_case`: every stitch source satisfies `Case` (its children are stitch roles and the
  first retained even-seal cap, input `zp`), from `R5StarQ6EStitchContact.positive_contact`;
* `seal_case`: every retained even-seal source satisfies `Case` or contacts the ORIGIN seal tile
  `FamilyOriginE.rotate turn seal0` on its `ym` face (head cell 5; that child belongs to the ORIGIN
  block), from `R5StarQ6ESealContact.positive_contact`;
* `seal_case_of_ne`: off that one head cell the seal sources satisfy `Case`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationEvenSplice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedFrame (turnJ turnJ_opp tile_face)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The even splice sources: framed Q6ESTITCH roles and framed retained even-seal roles. -/
inductive Src where
  | stitch (turn : Fin 4) (r : Q6StructuralStitch.StitchRole)
  | eseal (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .stitch turn r => R5StarQ6EStitchRoles.frameRole turn r
  | .eseal turn r => R5StarQ6ESealContact.frameSeal turn r

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .stitch turn r => turnJ turn (R5StarQ6EStitchContact.roleIn r)
  | .eseal turn r => turnJ turn (R5StarQ6ESealContact.sealIn r)

theorem tileRaw_stitch (turn : Fin 4) (r : Q6StructuralStitch.StitchRole) :
    tileRaw (.stitch turn r) = R5StarQ6EStitchRoles.frameRole turn r := rfl

theorem tileRaw_eseal (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole) :
    tileRaw (.eseal turn r) = R5StarQ6ESealContact.frameSeal turn r := rfl

theorem input_stitch (turn : Fin 4) (r : Q6StructuralStitch.StitchRole) :
    input (.stitch turn r) = turnJ turn (R5StarQ6EStitchContact.roleIn r) := rfl

theorem input_eseal (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole) :
    input (.eseal turn r) = turnJ turn (R5StarQ6ESealContact.sealIn r) := rfl

/-! ## Inputs are nonblank -/

theorem stitch_in (r : Q6StructuralStitch.StitchRole) :
    (Q6StructuralStitch.faces r (R5StarQ6EStitchContact.roleIn r)).isSome = true := by
  cases hc : R5StarQ6EvenWire.toChain r with
  | some c =>
    rw [R5StarQ6EvenWire.faces_eq r c hc]
    change ((P5TRouteChainTyped.TW c (R5StarQ6EStitchContact.roleIn r)).map
      R5StarQ6EvenWire.spellE).isSome = true
    have hin : R5StarQ6EStitchContact.roleIn r = P5TRouteChainTyped.inF c := by
      simp only [R5StarQ6EStitchContact.roleIn, hc]
    rw [hin, show P5TRouteChainTyped.TW c (P5TRouteChainTyped.inF c) =
      some (P5TRouteChainTyped.inW c) from P5TRouteChainTyped.ioT_in _ _ _]
    rfl
  | none =>
    cases r with
    | capReentry => decide +kernel
    | _ => cases hc

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .stitch turn r => by
      rw [tileRaw_stitch, input_stitch, R5StarQ6EStitchRoles.frameRole, tile_face]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (stitch_in r)
      rw [hl]; rfl
  | .eseal turn r => by
      rw [tileRaw_eseal, input_eseal, R5StarQ6ESealContact.frameSeal, tile_face]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (R5StarQ6ESealContact.input_face r)
      rw [hl]; rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .stitch turn r => by rw [tileRaw_stitch]; exact R5StarQ6EStitchRoles.frame_mem_star turn r
  | .eseal turn r => by rw [tileRaw_eseal]; exact R5StarQ6ESealContact.frame_mem_star turn r

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source, children in this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- The first retained even-seal cap takes the cap re-entry on `zp`. -/
theorem evenCap0_in : R5StarQ6ESealContact.sealIn R5StarQ6EStitchRoles.evenCap0 =
    Q6StructuralReturn.zp := by
  decide +kernel

/-- Q6ESTITCH: children are stitch roles and the first retained even-seal cap (input `zp`). -/
theorem stitch_case (turn : Fin 4) (r : Q6StructuralStitch.StitchRole) :
    Case (.stitch turn r) := by
  intro u e hu hpos
  rcases R5StarQ6EStitchContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.stitch turn r', ?_, ?_⟩
    · rw [tileRaw_stitch]; exact hx.symm
    · rw [input_stitch]; exact hd.symm
  · refine Or.inr ⟨.eseal turn R5StarQ6EStitchRoles.evenCap0, ?_, ?_⟩
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal, hd, evenCap0_in]

/-- Retained even seal: children are retained even-seal roles, or (head cell 5) the ORIGIN
seal tile on its `ym` face. -/
theorem seal_case (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.eseal turn r)) u e) :
    (e = input (.eseal turn r) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = FamilyOriginE.rotate turn FamilyOriginE.seal0 ∧
        e.opposite = turnJ turn Tile.Checker.TreeStock.ym) := by
  rw [tileRaw_eseal] at hpos
  rcases R5StarQ6ESealContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | h
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr ⟨.eseal turn r', ?_, ?_⟩)
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal]; exact hd.symm
  · exact Or.inr h

/-- Off the ORIGIN contact the seal sources satisfy `Case`. -/
theorem seal_case_of_ne (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole)
    (hne : ∀ u e, u ∈ starInventory.stock →
      0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.eseal turn r)) u e →
      u ≠ FamilyOriginE.rotate turn FamilyOriginE.seal0) :
    Case (.eseal turn r) := by
  intro u e hu hpos
  rcases seal_case turn r u e hu hpos with h | ⟨h, _⟩
  · exact h
  · exact absurd h (hne u e hu hpos)

end Tile.Section4.Round3.R5StarOrientationEvenSplice

#print axioms Tile.Section4.Round3.R5StarOrientationEvenSplice.hin
#print axioms Tile.Section4.Round3.R5StarOrientationEvenSplice.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationEvenSplice.evenCap0_in
#print axioms Tile.Section4.Round3.R5StarOrientationEvenSplice.stitch_case
#print axioms Tile.Section4.Round3.R5StarOrientationEvenSplice.seal_case
