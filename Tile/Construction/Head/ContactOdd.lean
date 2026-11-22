/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Head.OwnershipOdd
import Tile.Construction.Head.NewExclusion
import Tile.Construction.Head.CoreLN
import Tile.Construction.Head.BaseExtras

/-!
# Exact odd HEAD output receiver and all-U* contact closure

The complete Z10B seed/drop/core base is covered,
all 21 old families are covered, P5 repairs are included, E is subtracted,
and every face of every new DELAY role is excluded.

The conclusion is an actual singleton fibre and an actual LN input-role
classification. It has no source-cover, ownership, route-exemption or fibre
assumption. It covers odd ordinary HEADs in every installed frame. It does
not claim the even-HEAD case or a complete orientation certificate.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.ContactOdd

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.StationRouteReceivers
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads
open Tile.Construction.Family.OwnedFrame

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Exact LN0 fibre of the actual complete frame-zero Z10B base. -/
theorem base_ln_fibre (s : Tile.Construction.Prefix.State.State) (b : Bool) :
    Tile.Construction.FrameZero.Z10BStructural.base.fibre xm (some (labelSpell (lnPort s))) =
      {physicalSpell (readerTile true s b .ln)} := by
  calc
    _ = Tile.Construction.FrameZero.Core.coreFamily.fibre xm (some (labelSpell (lnPort s))) := by
      simp only [Tile.Construction.FrameZero.Z10BStructural.base,
          Tile.Construction.Family.Family.fibre_union,
        Tile.Construction.Head.BaseExtras.seed_ln_fibre_empty s xm,
        Tile.Construction.Head.BaseExtras.drop_ln_fibre_empty s xm, Finset.empty_union]
    _ = _ := Tile.Construction.Head.CoreLN.core_ln_fibre s b

theorem base_ln_receiver_unique (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hf⟩
  rw [base_ln_fibre s b] at hm
  exact Finset.mem_singleton.mp hm

def receiverBase : PhysicalTile 3 String :=
  physicalSpell (readerTile true .head false .ln)

def receiver (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn receiverBase

def receiverPred (turn : Fin 4) : Direction 3 := turnJ turn xm

theorem receiverBase_input : receiverBase xm = some (outputLabel true) := rfl

theorem receiverBase_output :
    receiverBase xp = some (labelSpell (.north (.ln true .head 1))) := rfl

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite := turnJ_opp turn xp

theorem U5_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : t (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel true))) : t =
          receiver turn := by
  obtain ⟨y,hy,he,hinput⟩ := Tile.Construction.Head.OwnershipOdd.receiver_source turn t ht hf
  have hy' : y = receiverBase := base_ln_receiver_unique .head false y hy hinput
  exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) hy')

/-- Whole repaired-stock classification, including the added N summand. -/
theorem star_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : t (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel true))) : t =
          receiver turn := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp ht with
      ⟨hold,_⟩ | hnew
  · exact U5_receiver_unique turn t hold hf
  · exact False.elim (Tile.Construction.Head.NewExclusion.N_no_head true turn t hnew
      (output turn).opposite hf)

/-- Every positive contact from an odd ordinary HEAD either uses its
designated input, or meets the genuine LN input role on the opposite face.
The target quantifier ranges over the entire actual U* stock. -/
theorem positive_contact (turn : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3)
        (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (ordinaryHead true turn) t e) :
    e = zm ∨ (t = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨g,hu,hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hn : ordinaryHead true turn e ≠ none := by
    rw [hu]
    exact Option.some_ne_none g
  rcases support true turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hg : g = Tile.Construction.Frames.Frozen.label turn (outputLabel true) :=
      Option.some.inj (hu.symm.trans (output_face true turn))
    refine Or.inr ⟨star_receiver_unique turn t ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hg] using hv

end Tile.Construction.Head.ContactOdd

#check Tile.Construction.Head.ContactOdd.positive_contact
#print axioms Tile.Construction.Head.ContactOdd.positive_contact
