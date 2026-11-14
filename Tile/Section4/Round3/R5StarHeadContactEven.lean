/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarHeadEvenForeign
import Tile.Section4.Round3.R5StarHeadEvenFExclusion
import Tile.Section4.Round3.R5StarEvenHeadZ10B
import Tile.Section4.Round3.R5StarEvenHeadInstalled
import Tile.Section4.Round3.R5StarHeadNewExclusion

/-!
# Exact even HEAD output receiver and all-U* contact closure

Every old source family is included; actual
P5 repairs are covered, the unique receiver survives E, and all new DELAY
faces are excluded by their source constructors.

The actual direct-even Q6E reader is the sole receiver, not an assumed
numeric/structural stock identification. No family ownership, route,
closedness, or receiver-exhaustion premise is left to the caller.
The LN child's own outgoing contacts and global coverage remain separate.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic R5StarOrientationHeads
open R5StarEvenHeadInstalled

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N

/-- Complete installed F exclusion, including the actual runtime image and
any P5-replaced face. Source and query frames are independent. -/
theorem F_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5SeamRepair.r5InventorySeam.family (.f frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (FrozenFrames.label turn (outputLabel false)) :=
  R5StarHeadEvenForeign.installed_no_receiver (.f frame) turn
    (fun old hold face => R5StarHeadEvenFExclusion.f_stock_face_ne_evenHead
      frame turn old hold face) tile ht e

/-- Complete installed Z10B exclusion follows all seed, DROP and core source
summands before the seam transfer. No odd-parity restriction is postulated. -/
theorem Z10B_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5SeamRepair.r5InventorySeam.family (.z10b frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (FrozenFrames.label turn (outputLabel false)) :=
  R5StarHeadEvenForeign.installed_no_receiver (.z10b frame) turn
    (fun old hold face => R5StarEvenHeadZ10B.installed_face_ne
      frame turn old hold face) tile ht e

/-- Semantic source-family decomposition of the entire actual U5 stock.
Only the direct-even Q6E source owns the opposite fibre. -/
theorem U5_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ P5SeamRepair.r5InventorySeam.stock)
    (hf : tile (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel false))) :
    tile = receiver turn := by
  obtain ⟨family, hfamily⟩ := Inventory.mem_stock.mp ht
  by_cases hforeign : R5StarHeadEvenForeign.ForeignFamily family
  · exact False.elim (R5StarHeadEvenForeign.foreign_no_receiver
      family hforeign turn tile hfamily (output turn).opposite hf)
  · cases family <;> try exact False.elim (hforeign trivial)
    case f frame =>
      exact False.elim (F_no_receiver frame turn tile hfamily (output turn).opposite hf)
    case q6d frame =>
      exact False.elim (R5StarHeadEvenForeign.q6d_no_receiver turn frame tile hfamily hf)
    case q6e frame =>
      exact q6e_receiver_unique turn frame tile hfamily hf
    case z10b frame =>
      exact False.elim (Z10B_no_receiver frame turn tile hfamily (output turn).opposite hf)

/-- All-U* classification, including every newly inserted deposit tile. -/
theorem star_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : tile (output turn).opposite =
      some (FrozenFrames.label turn (outputLabel false))) :
    tile = receiver turn := by
  rcases (DelayDepositRepairStock.mem_star_iff tile).mp ht with ⟨hold, _⟩ | hnew
  · exact U5_receiver_unique turn tile hold hf
  · exact False.elim (R5StarHeadNewExclusion.N_no_head false turn tile hnew
      (output turn).opposite hf)

/-- Actual U* opposite fibre, with survival and membership discharged. -/
theorem star_head_output_fibre (turn : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (output turn).opposite
      (some (FrozenFrames.label turn (outputLabel false))) = {receiver turn} := by
  ext tile
  simp only [Inventory.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hf⟩
    exact star_receiver_unique turn tile ht hf
  · intro he
    subst tile
    refine ⟨receiver_member_star turn, ?_⟩
    rw [← receiverPred_eq_opposite]
    exact receiver_input turn

/-- Every actual physical receiver of an even HEAD is retained. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3) (ht : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (ordinaryHead false turn) tile e) :
    e = zm ∨ (tile = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨label, hsource, hother⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hn : ordinaryHead false turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support false turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = FrozenFrames.label turn (outputLabel false) :=
      Option.some.inj (hsource.symm.trans (output_face false turn))
    refine Or.inr ⟨star_receiver_unique turn tile ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hl] using hother

/-- Paper-facing contact form names the actual installed LN child and its
opposite designated predecessor, with no domain assumption on the producer. -/
theorem source_positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3) (ht : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw
      (ordinaryHead false turn) tile e) :
    (e = zm ∧ ∃ label : String, ordinaryHead false turn zm = some label ∧
      tile zm.opposite = some label) ∨
    (tile = (childRole turn).val ∧ e.opposite = childPred turn) := by
  rcases positive_contact turn tile e ht hpos with hi | ⟨htile, hpred⟩
  · obtain ⟨label, hsource, hother⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
    subst e
    exact Or.inl ⟨rfl, label, hsource, hother⟩
  · exact Or.inr ⟨htile, hpred.symm⟩

end Tile.Section4.Round3.R5StarHeadContactEven

#check Tile.Section4.Round3.R5StarHeadContactEven.U5_receiver_unique
#check Tile.Section4.Round3.R5StarHeadContactEven.star_head_output_fibre
#check Tile.Section4.Round3.R5StarHeadContactEven.source_positive_contact
#print axioms Tile.Section4.Round3.R5StarHeadContactEven.star_head_output_fibre
#print axioms Tile.Section4.Round3.R5StarHeadContactEven.source_positive_contact
