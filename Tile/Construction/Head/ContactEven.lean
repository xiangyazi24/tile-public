/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Head.EvenForeign
import Tile.Construction.Head.EvenFExclusion
import Tile.Construction.Head.EvenHeadFrameZero
import Tile.Construction.Head.EvenHeadInstalled
import Tile.Construction.Head.NewExclusion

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

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads
open Tile.Construction.Head.EvenHeadInstalled

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Complete installed F exclusion, including the actual runtime image and
any P5-replaced face. Source and query frames are independent. -/
theorem F_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.f frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) :=
  Tile.Construction.Head.EvenForeign.installed_no_receiver (.f frame) turn
    (fun old hold face => Tile.Construction.Head.EvenFExclusion.f_stock_face_ne_evenHead
      frame turn old hold face) tile ht e

/-- Complete installed Z10B exclusion follows all seed, DROP and core source
summands before the seam transfer. No odd-parity restriction is postulated. -/
theorem Z10B_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.z10b frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) :=
  Tile.Construction.Head.EvenForeign.installed_no_receiver (.z10b frame) turn
    (fun old hold face => Tile.Construction.Head.EvenHeadFrameZero.installed_face_ne
      frame turn old hold face) tile ht e

/-- Semantic source-family decomposition of the entire actual U5 stock.
Only the direct-even Q6E source owns the opposite fibre. -/
theorem U5_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    tile = receiver turn := by
  obtain ⟨family, hfamily⟩ := Tile.Construction.Family.Inventory.mem_stock.mp ht
  by_cases hforeign : Tile.Construction.Head.EvenForeign.ForeignFamily family
  · exact False.elim (Tile.Construction.Head.EvenForeign.foreign_no_receiver
      family hforeign turn tile hfamily (output turn).opposite hf)
  · cases family <;> try exact False.elim (hforeign trivial)
    case f frame =>
      exact False.elim (F_no_receiver frame turn tile hfamily (output turn).opposite hf)
    case q6d frame =>
      exact False.elim (Tile.Construction.Head.EvenForeign.q6d_no_receiver turn frame tile hfamily
          hf)
    case q6e frame =>
      exact q6e_receiver_unique turn frame tile hfamily hf
    case z10b frame =>
      exact False.elim (Z10B_no_receiver frame turn tile hfamily (output turn).opposite hf)

/-- All-U* classification, including every newly inserted deposit tile. -/
theorem star_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    tile = receiver turn := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff tile).mp ht with
      ⟨hold, _⟩ | hnew
  · exact U5_receiver_unique turn tile hold hf
  · exact False.elim (Tile.Construction.Head.NewExclusion.N_no_head false turn tile hnew
      (output turn).opposite hf)

/-- Every actual physical receiver of an even HEAD is retained. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3)
        (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (ordinaryHead false turn) tile e) :
    e = zm ∨ (tile = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨label, hsource, hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
      hpos
  have hn : ordinaryHead false turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support false turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = Tile.Construction.Frames.Frozen.label turn (outputLabel false) :=
      Option.some.inj (hsource.symm.trans (output_face false turn))
    refine Or.inr ⟨star_receiver_unique turn tile ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hl] using hother

end Tile.Construction.Head.ContactEven

#check Tile.Construction.Head.ContactEven.U5_receiver_unique
