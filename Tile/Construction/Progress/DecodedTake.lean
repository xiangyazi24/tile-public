/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Classification
import Tile.Construction.Select.Input

/-! # The actual TAKE behind a decoded nonseed block (exact-witness extraction)

`docs/r5-colored-one-step-proof.md` §4.2 step 1, corrected by cold review the source analysis §3.1:
`cert.roots : DecoderRootOwnership` does not construct a witness; it is universally
quantified over a supplied one. The route is:

1. `cert.decode_eq` and `alpha.1 x = some u` give the prime decode of `x`'s block;
2. `ExactDecoderWitness.nonempty_of_decode` gives an exact witness, and we branch on it;
3. in the Commit branch the TAKE cell is occupied in `G`; `final_seed_or_occurrence`
   gives a seed tile or an actual occurrence there;
4. the seed case is excluded: the TAKE tile is TakePrime and the native seed has none
   (`Tile.Construction.Take.Classification.seedNoTakePrime`);
5. `takeClassification` makes the occurrence an even SELECT station with `IsTake` on side
   `sideIdx side`;
6. `cert.roots` applied to this witness makes its owner `x`;
7. `Tile.Construction.Select.Input.select_station_input` gives the actual strictly earlier receiver
   CD occurrence whose context `c` fixes the station's word, side, parity and frame; the
   owner of the station is `c.selectWord.sender = c.receiver`, hence `c.receiver = x`,
   and the decoder side is `2 + c.side`.

Result: `decodedTake` — every decoded block is a native-seed decode (the seed branch with
its centre a native seed tile) or carries a `DecodedTake` record. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.DecodedTake
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The actual TAKE of a decoded nonseed block `x` with decoded value `u`, its
classification, its owner and the receiver context whose SELECT placed it. -/
structure DecodedTake {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (x : Position 2)
    (u : TileType 2 (GluePort code.Label)) where
  /-- Decoder side of the Commit branch. -/
  side : Fin 4
  /-- TAKE index of the Commit branch. -/
  index : Nat
  bound : index < Tile.Construction.Select.Sites.siteCount code.tiles.length
  /-- The decoded value is the positional candidate at the TAKE index. -/
  entry_eq : Tile.Construction.Select.Sites.cand code code.tiles.length side index = some u
  /-- The actual TAKE occurrence. -/
  take : cert.history.NonseedOccurrence
  take_position : (cert.history.placement take).position =
    Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed x)
      (Tile.Construction.Select.Sites.station code.tiles.length side index)
  take_prime : Tile.Construction.Take.Prime.TakePrime
      (Tile.Construction.Seed.MacroSeedLane.sideIdx side) index
    (cert.history.placement take).tile
  role : SelectStationRole
  choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  take_reg : (cert.ancestry.registration take).source = .selectStation role choice
  is_take : role.IsTake
  even : role.odd = false
  role_side : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx side
  owner_eq : (cert.ancestry.registration take).source.owner = x
  /-- The receiver CD occurrence whose `receiverSelect` edge entered this SELECT. -/
  cdSource : cert.history.NonseedOccurrence
  context : ReceiverContext code
  cdIndex : Fin (context.cdMoves hcode hseed).length
  cd_lt : cert.history.rank cdSource < cert.history.rank take
  cd_reg : (cert.ancestry.registration cdSource).source = .receiver context (.cd cdIndex)
  word_eq : role.word = context.selectWord
  frame_eq : role.frame = context.selectFrame hcode hseed
  receiver_eq : context.receiver = x
  side_eq : side = 2 + context.side

/-- The prime decode of `x`'s block from the certificate's `decode_eq`. -/
theorem layout_decode {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (hx : alpha.1 x = some u) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) G.1
        (Tile.Construction.Encoding.GridLayout.slice.embed x)) = some u := by
  rw [← hx, ← cert.decode_eq]
  rfl

/-- **Exact-witness extraction.** A decoded block `x` of an Adm₀ certificate either
decodes by the seed branch, with a native seed centre, or has an actual SELECT TAKE
recorded by `DecodedTake`. -/
theorem decodedTake {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (hx : alpha.1 x = some u) :
    (∃ centerTile : TileType 3 (GluePort String),
        (simulator code hcode hseed).seed
          (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
              (Tile.Construction.Encoding.GridLayout.slice.embed x)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length)) = some centerTile ∧
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf centerTile =
            some u) ∨
      Nonempty (DecodedTake cert x u) := by
  obtain ⟨w⟩ := ExactDecoderWitness.nonempty_of_decode (layout_decode cert hx)
  have hroot := cert.roots x u w
  cases w with
  | seed centerTile present seed_eq =>
    left
    have hnat := hroot.1
    simp only [ExactDecoderWitness.NativeSeed] at hnat
    rw [Tile.Construction.Invariant.RootOwnership.layout_center] at hnat
    exact ⟨centerTile, hnat, seed_eq⟩
  | commit centerTile present nonseed side index side_eq bound takeTile take_present
      take_class passTiles pass_present pass_class entry_eq =>
    right
    have hbound : index < Tile.Construction.Select.Sites.siteCount code.tiles.length := by
      rw [← Tile.Construction.Invariant.RootOwnership.layout_entryCount code hcode hseed
          side]; exact bound
    have hentry : Tile.Construction.Select.Sites.cand code code.tiles.length side index =
        some u := by
      rw [← entry_eq, Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
    have hprime : Tile.Construction.Take.Prime.TakePrime
        (Tile.Construction.Seed.MacroSeedLane.sideIdx side) index takeTile :=
      (Tile.Construction.Platform.Construction.take_iff code hcode hseed 0 [] side index
          takeTile).mp take_class
    have hst := Tile.Construction.Invariant.RootOwnership.layout_station code hcode hseed
    have hG : G.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed x)
            (Tile.Construction.Select.Sites.station code.tiles.length side index)) =
        some takeTile := by
      rw [← hst]; exact take_present
    rcases Tile.Construction.Invariant.RootOwnership.final_seed_or_occurrence cert.history hG with
        hs | ⟨o,hpos,htile⟩
    · exact absurd hprime (Tile.Construction.Take.Classification.seedNoTakePrime code hcode hseed _
        _ _ _ hs)
    have hprime' : Tile.Construction.Take.Prime.TakePrime
        (Tile.Construction.Seed.MacroSeedLane.sideIdx side) index
        (cert.history.placement o).tile := by rw [htile]; exact hprime
    obtain ⟨role, choice, hreg, hIsTake, hodd, hside⟩ :=
      Tile.Construction.Take.Classification.takeClassification code hcode hseed cert.ancestry o side
          index
        hprime'
    have hown : (cert.ancestry.registration o).source.owner = x := by
      apply hroot.2 o
      refine ⟨(Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side
          index, ?_, ?_⟩
      · simp only [ExactDecoderWitness.cells]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨index, Finset.mem_range.mpr (Nat.lt_succ_self index), rfl⟩)
      · rw [hpos, hst]
    obtain ⟨src, context, cdIndex, hlt, hsrc, hw, hs', -, hf⟩ :=
      Tile.Construction.Select.Input.select_station_input cert.ancestry o role choice hreg
    have hrecv : context.receiver = x := by
      rw [← hown, hreg]
      change context.receiver = role.word.sender
      rw [hw]; rfl
    have hd : side = 2 + context.side := by
      apply Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective
      rw [← hside, hs']; rfl
    exact ⟨⟨side, index, hbound, hentry, o, hpos, hprime', role, choice, hreg, hIsTake, hodd,
      hside, hown, src, context, cdIndex, hlt, hsrc, hw, hf, hrecv, hd⟩⟩

#print axioms DecodedTake
#print axioms layout_decode
#print axioms decodedTake

end
end Tile.Construction.Progress.DecodedTake
