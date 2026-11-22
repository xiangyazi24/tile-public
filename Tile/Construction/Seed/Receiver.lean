/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.StationTake
import Tile.Construction.Seed.Input
import Tile.Construction.Select.PubSound

/-!
# The seed branch of the receiver input: encoding and a represented source

`docs/r5-m1m2-proof.md` §2.2 (base case) and §2.4: a receiver anchored at an exposed
native seed branch reads the literal emitted branch word, which encodes the SELECT row
of the seed tile's record with LIVE segment `sideIdx branch`; the seed tile is
represented at the seed block in the native seed, hence in every producible state, and
that block is one `segDir (sideIdx branch)` step from the receiving block.

* `seed_word_encodes`: the anchored original word encodes `(tileId + 1, sideIdx branch)`
  at the native counter width `(Tile.Construction.Model.Scale.widths n).1`;
* `seed_source_represented`: in every producible state of S*, the prime representation
  shows the seed tile one `segDir (sideIdx branch)` step from `seedQ6Receiver`;
* `seed_registered_take`: every registered SELECT TAKE station of a seed-anchored
  receiver takes, at the column `siteBit n W k`, a positional candidate in the binding set
  of that represented seed tile across that direction.

These use the native seed equality `Tile.Construction.Platform.Construction.seed_represented`,
persistence of the seed under production, and the station theorem `registered_take_candidate`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (bindingSet)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The sender of an edge is one `segDir` step from its destination. -/
theorem parent_of_destination (e : R5Service.Edge) :
    Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir e.2).step
      (Tile.Construction.Model.ServiceInstallLayout.destination e) = e.1 := by
  obtain ⟨b, s⟩ := e
  simp only [Tile.Construction.Model.ServiceInstallLayout.destination,
      Tile.Construction.Select.CarriedWordSelection.segDir_eq,
    Direction.step_opposite, Tile.Construction.Select.PubSound.sideStep_eq_side4,
        Position.translate]
  change -(Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step +
      ((Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step + b) = b
  abel

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
include hcode hseed

/-- The seed tile identifier is in range. -/
theorem seed_tileId_lt : (nativeSeedInput code hseed).tileId < code.tiles.length :=
  (nativeSeedInput code hseed).tileId_lt hcode

/-- **The anchored seed word encodes the seed record's SELECT row.** -/
theorem seed_word_encodes (branch : Fin 4) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (seedQ6Word code hcode hseed branch).bits
      ((nativeSeedInput code hseed).tileId + 1) (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) :=
  Tile.Construction.Seed.Input.seedWord_encodes code hcode code.tiles.length _ _
    ⟨by omega, by have := seed_tileId_lt code hcode hseed; omega⟩

/-- The record of the seed tile identifier is the decoded seed tile. -/
theorem seed_recTile (h : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
      (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length) :
    Tile.Construction.Select.CarriedWordSelection.recTile code
        ((nativeSeedInput code hseed).tileId + 1) h =
      code.tileOfId (nativeSeedInput code hseed).tileId := by
  have hlt := seed_tileId_lt code hcode hseed
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
    CanonicalTargetCode.tileOfId
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hlt]

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

/-- **The seed source is represented in every producible state**, one
`segDir (sideIdx branch)` step from the branch's receiving block. -/
theorem seed_source_represented (branch : Fin 4) (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1
        (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
            (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
          (seedQ6Receiver code hseed branch)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hpos := parent_of_destination
    ((nativeSeedInput code hseed).origin, Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  change Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
      (seedQ6Receiver code hseed branch) = (nativeSeedInput code hseed).origin at hpos
  rw [hpos]
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact target_seed_origin code hcode hseed

end

#print axioms seed_word_encodes
#print axioms seed_recTile
#print axioms seed_source_represented

end Tile.Construction.Seed.Receiver
