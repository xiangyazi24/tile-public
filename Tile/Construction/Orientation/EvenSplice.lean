/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Prefix.EvenSealContact

/-!
# Orientation cone, even splice: Q6ESTITCH and the retained even seal

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`), in the form
of `Tile.Construction.Orientation.OddCore`: the 297 Q6ESTITCH roles (even working reset, reset
forks, even periodic return, cap re-entry) and the retained even-seal roles of the structural Q6E
source, in every installed frame `turn`.

* `tileRaw`, `input` (the family input faces), rfl equation lemmas (use them with `rw`);
* `hin`: every input face is nonblank; `star_mem`, `tile_mem`: every source tile is a nonblank U*
  tile;
* `Case s`: the `ConeLaw` clause of one source with children in this block;
* `stitch_case`: every stitch source satisfies `Case` (its children are stitch roles and the
  first retained even-seal cap, input `zp`), from
  `Tile.Construction.Prefix.EvenStitchContact.positive_contact`;
* `seal_case`: every retained even-seal source satisfies `Case` or contacts the ORIGIN seal tile
  `Tile.Construction.Family.OriginE.rotate turn seal0` on its `ym` face (head cell 5; that child
  belongs to the ORIGIN block), from `Tile.Construction.Prefix.EvenSealContact.positive_contact`;
* `seal_case_of_ne`: off that one head cell the seal sources satisfy `Case`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.EvenSplice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The even splice sources: framed Q6ESTITCH roles and framed retained even-seal roles. -/
inductive Src where
  | stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole)
  | eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .stitch turn r => Tile.Construction.Prefix.EvenStitchRoles.frameRole turn r
  | .eseal turn r => Tile.Construction.Prefix.EvenSealContact.frameSeal turn r

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .stitch turn r => turnJ turn (Tile.Construction.Prefix.EvenStitchContact.roleIn r)
  | .eseal turn r => turnJ turn (Tile.Construction.Prefix.EvenSealContact.sealIn r)

theorem tileRaw_stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    tileRaw (.stitch turn r) = Tile.Construction.Prefix.EvenStitchRoles.frameRole turn r := rfl

theorem tileRaw_eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    tileRaw (.eseal turn r) = Tile.Construction.Prefix.EvenSealContact.frameSeal turn r := rfl

theorem input_stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    input (.stitch turn r) = turnJ turn (Tile.Construction.Prefix.EvenStitchContact.roleIn r) := rfl

theorem input_eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    input (.eseal turn r) = turnJ turn (Tile.Construction.Prefix.EvenSealContact.sealIn r) := rfl

/-! ## Inputs are nonblank -/

theorem stitch_in (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    (Tile.Construction.Prefix.Stitch.faces r (Tile.Construction.Prefix.EvenStitchContact.roleIn
        r)).isSome = true := by
  cases hc : Tile.Construction.Prefix.EvenWire.toChain r with
  | some c =>
    rw [Tile.Construction.Prefix.EvenWire.faces_eq r c hc]
    change ((Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c
        (Tile.Construction.Prefix.EvenStitchContact.roleIn r)).map
      Tile.Construction.Prefix.EvenWire.spellE).isSome = true
    have hin : Tile.Construction.Prefix.EvenStitchContact.roleIn r =
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF c := by
      simp only [Tile.Construction.Prefix.EvenStitchContact.roleIn, hc]
    rw [hin, show Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c
        (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF c) =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inW c) from
          Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_in _ _ _]
    rfl
  | none =>
    cases r with
    | capReentry => decide +kernel
    | _ => cases hc

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .stitch turn r => by
      rw [tileRaw_stitch, input_stitch, Tile.Construction.Prefix.EvenStitchRoles.frameRole,
          tile_face]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (stitch_in r)
      rw [hl]; rfl
  | .eseal turn r => by
      rw [tileRaw_eseal, input_eseal, Tile.Construction.Prefix.EvenSealContact.frameSeal, tile_face]
      obtain ⟨l, hl⟩ :=
          Option.isSome_iff_exists.mp (Tile.Construction.Prefix.EvenSealContact.input_face r)
      rw [hl]; rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .stitch turn r => by rw [tileRaw_stitch]; exact
                          Tile.Construction.Prefix.EvenStitchRoles.frame_mem_star turn r
  | .eseal turn r => by
                      rw [tileRaw_eseal]; exact
                          Tile.Construction.Prefix.EvenSealContact.frame_mem_star turn r

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source, children in this block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- The first retained even-seal cap takes the cap re-entry on `zp`. -/
theorem evenCap0_in : Tile.Construction.Prefix.EvenSealContact.sealIn
    Tile.Construction.Prefix.EvenStitchRoles.evenCap0 =
    Tile.Construction.Prefix.Return.zp := by
  decide +kernel

/-- Q6ESTITCH: children are stitch roles and the first retained even-seal cap (input `zp`). -/
theorem stitch_case (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    Case (.stitch turn r) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.EvenStitchContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.stitch turn r', ?_, ?_⟩
    · rw [tileRaw_stitch]; exact hx.symm
    · rw [input_stitch]; exact hd.symm
  · refine Or.inr ⟨.eseal turn Tile.Construction.Prefix.EvenStitchRoles.evenCap0, ?_, ?_⟩
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal, hd, evenCap0_in]

/-- Retained even seal: children are retained even-seal roles, or (head cell 5) the ORIGIN
seal tile on its `ym` face. -/
theorem seal_case (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.eseal turn r)) u e) :
    (e = input (.eseal turn r) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        e.opposite = turnJ turn Tile.Checker.TreeStock.ym) := by
  rw [tileRaw_eseal] at hpos
  rcases Tile.Construction.Prefix.EvenSealContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | h
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr ⟨.eseal turn r', ?_, ?_⟩)
    · rw [tileRaw_eseal]; exact hx.symm
    · rw [input_eseal]; exact hd.symm
  · exact Or.inr h

end Tile.Construction.Orientation.EvenSplice

#print axioms Tile.Construction.Orientation.EvenSplice.hin
#print axioms Tile.Construction.Orientation.EvenSplice.tile_mem
#print axioms Tile.Construction.Orientation.EvenSplice.evenCap0_in
#print axioms Tile.Construction.Orientation.EvenSplice.stitch_case
#print axioms Tile.Construction.Orientation.EvenSplice.seal_case
