/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarStationTake
import Tile.Section4.Round3.R5SeedInput
import Tile.Section4.Round3.R5SelectPubSound

/-!
# The seed branch of the receiver input: encoding and a represented source

`docs/r5-m1m2-proof.md` §2.2 (base case) and §2.4: a receiver anchored at an exposed
native seed branch reads the literal emitted branch word, which encodes the SELECT row
of the seed tile's record with LIVE segment `sideIdx branch`; the seed tile is
represented at the seed block in the native seed, hence in every producible state, and
that block is one `segDir (sideIdx branch)` step from the receiving block.

* `seed_word_encodes`: the anchored original word encodes `(tileId + 1, sideIdx branch)`
  at the native counter width `(ScaleR5.widths n).1`;
* `seed_source_represented`: in every producible state of S*, the prime representation
  shows the seed tile one `segDir (sideIdx branch)` step from `seedQ6Receiver`;
* `seed_registered_take`: every registered SELECT TAKE station of a seed-anchored
  receiver takes, at the column `siteBit n W k`, a positional candidate in the binding set
  of that represented seed tile across that direction.

These use the native seed equality `R5StarConstruction.seed_represented`, persistence of
the seed under production, and the station theorem `registered_take_candidate`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSeedReceiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Paper.SideEncoder (bindingSet)
open R5StarHistory R5StarSource R5StarReceiverInput

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- The sender of an edge is one `segDir` step from its destination. -/
theorem parent_of_destination (e : R5Service.Edge) :
    Position.translate (CarriedWordSelection.segDir e.2).step
      (R5ServiceInstallLayout.destination e) = e.1 := by
  obtain ⟨b, s⟩ := e
  simp only [R5ServiceInstallLayout.destination, CarriedWordSelection.segDir_eq,
    Direction.step_opposite, R5SelectPubSound.sideStep_eq_side4, Position.translate]
  change -(CarriedWordSelection.side4 s).dir.step + ((CarriedWordSelection.side4 s).dir.step + b) = b
  abel

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
include hcode hseed

/-- The seed tile identifier is in range. -/
theorem seed_tileId_lt : (nativeSeedInput code hseed).tileId < code.tiles.length :=
  (nativeSeedInput code hseed).tileId_lt hcode

/-- **The anchored seed word encodes the seed record's SELECT row.** -/
theorem seed_word_encodes (branch : Fin 4) :
    R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      (seedQ6Word code hcode hseed branch).bits
      ((nativeSeedInput code hseed).tileId + 1) (MacroSeedR5Lane.sideIdx branch) :=
  R5SeedInput.seedWord_encodes code hcode code.tiles.length _ _
    ⟨by omega, by have := seed_tileId_lt code hcode hseed; omega⟩

/-- The record of the seed tile identifier is the decoded seed tile. -/
theorem seed_recTile (h : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
      (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length) :
    CarriedWordSelection.recTile code ((nativeSeedInput code hseed).tileId + 1) h =
      code.tileOfId (nativeSeedInput code hseed).tileId := by
  have hlt := seed_tileId_lt code hcode hseed
  unfold CarriedWordSelection.recTile Tile.Section4.Paper.SideEncoder.tileAt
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
  simp [R5CodeBuilderSeedInput.Input.origin, R5CodeBuilderSeedInput.Input.tileId]

/-- **The seed source is represented in every producible state**, one
`segDir (sideIdx branch)` step from the branch's receiving block. -/
theorem seed_source_represented (branch : Fin 4) (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before) :
    (representation code hcode hseed).represented Paper.GridLayout.slice before.1
        (Position.translate (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)).step
          (seedQ6Receiver code hseed branch)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hpos := parent_of_destination
    ((nativeSeedInput code hseed).origin, MacroSeedR5Lane.sideIdx branch)
  change Position.translate (CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx branch)).step
      (seedQ6Receiver code hseed branch) = (nativeSeedInput code hseed).origin at hpos
  rw [hpos]
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Paper.GridLayout.slice hsub
  apply hmono
  have hseedrep := R5StarConstruction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Paper.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [R5StarOutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact target_seed_origin code hcode hseed

/-- **O3 for every registered TAKE station of a seed-anchored receiver**: the station's
column is the site bit of an in-range site whose positional candidate is in the binding
set of a tile represented, in every producible state, one step from the receiving block. -/
theorem seed_registered_take {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {child : history.NonseedOccurrence}
    {role : SelectStationRole} {choice : Option R5StarOutgoingSource.EntryRef}
    (hsrc : (ancestry.registration child).source = .selectStation role choice)
    (htake : role.IsTake) (d' : Fin 4) :
    ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      history.rank src < history.rank child ∧
      (ancestry.registration src).source = .receiver context (.cd index) ∧
      (SeedAnchored (hcode := hcode) (hseed := hseed) context →
        ∃ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
          (∀ before : (simulator code hcode hseed).State,
            (simulator code hcode hseed).Producible before →
            (representation code hcode hseed).represented Paper.GridLayout.slice before.1
              (Position.translate e.step context.receiver) = some u) ∧
          ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
            role.column.val = R5SelectSites.siteBit code.tiles.length
              (ScaleR5.widths code.tiles.length).1 k ∧
            ∃ t, R5SelectSites.cand code code.tiles.length d' k = some t ∧
              t ∈ bindingSet code hcode u e) := by
  obtain ⟨src, context, index, hr, hs, H⟩ :=
    R5StarStationTake.registered_take_candidate code hcode ancestry hsrc htake d'
  refine ⟨src, context, index, hr, hs, ?_⟩
  rintro ⟨anchor, hword, hrecv, -⟩
  have hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      context.original.bits ((nativeSeedInput code hseed).tileId + 1)
      (MacroSeedR5Lane.sideIdx anchor.branch) := by
    rw [hword]; exact seed_word_encodes code hcode hseed anchor.branch
  obtain ⟨k, hk, hcol, t, hcand, hmem⟩ := H _ _ _ hEnc
  refine ⟨CarriedWordSelection.segDir (MacroSeedR5Lane.sideIdx anchor.branch),
    code.tileOfId (nativeSeedInput code hseed).tileId, ?_, k, hk, hcol, t, hcand, ?_⟩
  · intro before hbefore
    rw [hrecv]
    exact seed_source_represented code hcode hseed anchor.branch before hbefore
  · rw [← seed_recTile code hcode hseed hEnc.1]
    exact hmem

end

#print axioms seed_word_encodes
#print axioms seed_recTile
#print axioms seed_source_represented
#print axioms seed_registered_take

end Tile.Section4.Round3.R5StarSeedReceiver
