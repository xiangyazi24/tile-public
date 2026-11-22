/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual raw-seed Q6 entry material from an earlier draft: checkpoint13, source pin6a53cdd60e.
Verified by the designated CHECK: EXIT0, errors0, sorry0,8.07s;
all four printed axiom lists contain only standard axioms.
Existing native residue cut/template facts and fullM_column preserve the
actual active seed anchor, original word, whole frame and literal full tile.
This covers every Q6 need in the actual raw-seed-parent branch only.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Seed.ResidueKeys
import Tile.Construction.Seed.ReceiptNative

set_option autoImplicit false

namespace Tile.Construction.Seed.EntryMaterial

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The seed's existing first Q6 frame is the literal moved residue frame,
with the source column coordinates rebased by the existing y = 17 shift. -/
theorem seed_frame_column (branch : Fin 4) (column : Nat)
    (entry : Tile.Construction.Seed.Columns.Entry) :
    (seedQ6FirstFrame code hseed branch).place
        (pos (32 * (column : Int) + entry.x) (entry.y - 17) entry.z) =
      Tile.Construction.Seed.MacroSeedGlue.move (Tile.Construction.Seed.MacroSeedValid.qt branch)
        (Tile.Construction.Seed.MacroSeedValid.vOff code.tiles.length
            (nativeSeedInput code hseed).origin)
        (Tile.Construction.Seed.Columns.cellPos (Tile.Construction.Seed.MacroSeedLane.resOrigin
            code.tiles.length) column entry) := by
  rw [Tile.Construction.Seed.MacroSeedValid.move_eq]
  unfold seedQ6FirstFrame Tile.Construction.Seed.MacroSeedDecode.placeR5
  simp only [Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place]
  funext d
  fin_cases branch <;> fin_cases d <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx,
      Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
          Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, pos,
      Tile.Construction.Seed.Columns.cellPos, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The exact source entry set, including the inherited stop, consists of
genuine entries of the existing native residue template. The four cut
families reuse cutOcc_template; the stop reuses markerEntry_mem. -/
theorem entry_template (context : ReceiverContext code) (point : Position 3)
    (member : point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C
        context.M context.fields) :
    ∃ column < context.fields.word.length,
      ∃ entry ∈ Tile.Construction.Seed.Columns.colTemplate
          Tile.Construction.Seed.MacroSeedBranch.branchTemplates
          context.fields.word column,
        point 0 = 32 * (column : Int) + entry.x ∧
        point 1 = entry.y - 17 ∧ point 2 = entry.z := by
  rw [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc_eq (C := context.C)
      (M := context.M)
    (I := context.fields)] at member
  rcases Finset.mem_union.mp member with cut | stop
  · have htail : context.fields.tailBits.length = context.C + 1 := by
      have hfull := context.fields.full_length
      change (true :: context.fields.tailBits).length = context.C + 2 at hfull
      simp only [List.length_cons] at hfull
      omega
    have hcut : point ∈
        ((Tile.Construction.Prefix.Q6serTable.oddTable.driver.offset
            (Tile.Construction.Prefix.ReaderRetFrame.qFrame context.C)).cutOccupied
          Tile.Construction.Prefix.Q6serGen.qInitial true context.fields.tailBits) := by
      unfold Tile.Construction.Prefix.Q6serTable.Table.driver
      rw [Tile.Construction.Prefix.Q6serTable.odd_localMoves,
          Tile.Construction.Prefix.Q6serTable.odd_luTile,
        Tile.Construction.Prefix.Q6serTable.odd_exitGuard]
      exact cut
    exact Tile.Construction.Seed.ResidueKeys.cutOcc_template htail hcut
  · have hp : point = Tile.Construction.Prefix.ReaderChainMaterial.drpStop :=
      Finset.mem_singleton.mp stop
    subst point
    refine ⟨0, ?_, Tile.Construction.Seed.ResidueKeys.markerEntry, ?_, ?_, ?_, ?_⟩
    · change 0 < (true :: context.fields.tailBits).length
      simp
    · exact Tile.Construction.Seed.ResidueKeys.markerEntry_mem _ _
    all_goals
      norm_num [Tile.Construction.Prefix.ReaderChainMaterial.drpStop,
          Tile.Construction.Seed.ResidueKeys.markerEntry, pos]

/-- Every indexed Q6 entry need of an actual Initial source has its full
literal seed tile. The retained Initial anchor supplies native activity,
and its word/frame equations transport the existing fullM lookup. -/
theorem seed_initial_need_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (initial : (AuthSource.receiver context (.q6 column index) :
      AuthSource code hcode hseed).Initial parent self)
    (need : Need) (member : need ∈ needs hcode hseed (.receiver context .q6)) :
    Nonempty (SourceCover prev (.receiver context .q6) need) := by
  classical
  obtain ⟨anchor, word, receiver, side, frame, gate, _, _, _, _⟩ := initial
  unfold needs receiverNeeds at member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp member
  obtain ⟨col, hcol, entry, hentry, hx, hy, hz⟩ :=
    entry_template context point (Finset.mem_toList.mp hpoint)
  have hword : context.fields.word = (nativeSeedInput code hseed).words hcode anchor.branch :=
    context.word_eq.symm.trans
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits word)
  rw [hword] at hcol hentry
  have hpoint_eq : point = pos (32 * (col : Int) + entry.x) (entry.y - 17) entry.z := by
    funext d
    fin_cases d
    · exact hx
    · exact hy
    · exact hz
  have hposition : context.place point =
      Tile.Construction.Seed.MacroSeedGlue.move (Tile.Construction.Seed.MacroSeedValid.qt
          anchor.branch)
        (Tile.Construction.Seed.MacroSeedValid.vOff code.tiles.length
            (nativeSeedInput code hseed).origin)
        (Tile.Construction.Seed.Columns.cellPos (Tile.Construction.Seed.MacroSeedLane.resOrigin
            code.tiles.length) col entry) := by
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame, hpoint_eq]
    exact seed_frame_column anchor.branch col entry
  have present : Tile.Construction.Prefix.DecoderWitness.FullAtomAt
      (simulator code hcode hseed).seed
      (context.place point) (Tile.Construction.Seed.ReceiptNative.framedEntry anchor.branch
          entry) := by
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt
    rw [Tile.Construction.Platform.Construction.simulator_seed_raw, hposition]
    exact Tile.Construction.Seed.ReceiptNative.fullM_column
      ((nativeSeedInput code hseed).words_length hcode) anchor.active hcol hentry
  refine ⟨{
    recipe := .seed context .q6 _ True.intro anchor word receiver side frame gate
      (Tile.Construction.Seed.ReceiptNative.framedEntry anchor.branch entry) present
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source hsource
    cases hsource
  · intro source hsource
    simp [Recipe.auxiliary] at hsource

/-- The all-index Q6 EntryRecipeCover seed branch, extracted from the
actual current EdgeData and actual raw seed-parent reference. No Initial,
seed-presence, seam or source-cover producer is assumed separately. -/
theorem seed_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (a : Position 3) (parent : (raw.parent c).atom.ref = .seed a)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have initial := edge.2.1 a parent
  rw [registered] at initial
  exact seed_initial_need_cover (prevOf T c hc) context column index _ _ initial _
    (List.get_mem _ _)

#check @entry_template
#check @seed_entry_cover
#print axioms entry_template
#print axioms seed_frame_column
#print axioms seed_initial_need_cover
#print axioms seed_entry_cover

end Tile.Construction.Seed.EntryMaterial
