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
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarBlockedOccupied
import Tile.Section4.Round3.R5SeedResidueKeys
import Tile.Section4.Round3.R5SeedReceiptNative

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSeedEntryMaterial

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos)
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The seed's existing first Q6 frame is the literal moved residue frame,
with the source column coordinates rebased by the existing y = 17 shift. -/
theorem seed_frame_column (branch : Fin 4) (column : Nat) (entry : SeedColumns.Entry) :
    (seedQ6FirstFrame code hseed branch).place
        (pos (32 * (column : Int) + entry.x) (entry.y - 17) entry.z) =
      MacroSeedR5Glue.move (MacroSeedR5Valid.qt branch)
        (MacroSeedR5Valid.vOff code.tiles.length (nativeSeedInput code hseed).origin)
        (SeedColumns.cellPos (MacroSeedR5Lane.resOrigin code.tiles.length) column entry) := by
  rw [MacroSeedR5Valid.move_eq]
  unfold seedQ6FirstFrame MacroSeedR5Decode.placeR5
  simp only [R5StarOutgoingSource.NativeFrame.place]
  funext d
  fin_cases branch <;> fin_cases d <;>
    simp [Position.translate, MacroSeedR5Census.rho, MacroSeedR5Lane.sideIdx,
      QT.rhoPow, QT.rho, QT.comp, QuarterTurn.rotatePosition, pos,
      SeedColumns.cellPos, SeedColumns.pos, MacroSeedR5Census.pos,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The exact source entry set, including the inherited stop, consists of
genuine entries of the existing native residue template. The four cut
families reuse cutOcc_template; the stop reuses markerEntry_mem. -/
theorem entry_template (context : ReceiverContext code) (point : Position 3)
    (member : point ∈ Tdn12Q6serJoin.entryOcc context.C context.M context.fields) :
    ∃ column < context.fields.word.length,
      ∃ entry ∈ SeedColumns.colTemplate MacroSeedR5Branch.branchTemplates
          context.fields.word column,
        point 0 = 32 * (column : Int) + entry.x ∧
        point 1 = entry.y - 17 ∧ point 2 = entry.z := by
  rw [Tdn12Q6serJoin.entryOcc_eq (C := context.C) (M := context.M)
    (I := context.fields)] at member
  rcases Finset.mem_union.mp member with cut | stop
  · have htail : context.fields.tailBits.length = context.C + 1 := by
      have hfull := context.fields.full_length
      change (true :: context.fields.tailBits).length = context.C + 2 at hfull
      simp only [List.length_cons] at hfull
      omega
    have hcut : point ∈
        ((PassDriverQ6serTable.oddTable.driver.offset (Q6serRetFrame.qFrame context.C)).cutOccupied
          Q6serGen.qInitial true context.fields.tailBits) := by
      unfold PassDriverQ6serTable.Table.driver
      rw [PassDriverQ6serTable.odd_localMoves, PassDriverQ6serTable.odd_luTile,
        PassDriverQ6serTable.odd_exitGuard]
      exact cut
    exact R5SeedResidueKeys.cutOcc_template htail hcut
  · have hp : point = Q6serChainMaterial.drpStop := Finset.mem_singleton.mp stop
    subst point
    refine ⟨0, ?_, R5SeedResidueKeys.markerEntry, ?_, ?_, ?_, ?_⟩
    · change 0 < (true :: context.fields.tailBits).length
      simp
    · exact R5SeedResidueKeys.markerEntry_mem _ _
    all_goals
      norm_num [Q6serChainMaterial.drpStop, R5SeedResidueKeys.markerEntry, pos]

/-- Every indexed Q6 entry need of an actual Initial source has its full
literal seed tile. The retained Initial anchor supplies native activity,
and its word/frame equations transport the existing fullM lookup. -/
theorem seed_initial_need_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : R5StarOutgoingSource.EntryRef)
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
    context.word_eq.symm.trans (congrArg R5StarOutgoingSource.WordVersion.bits word)
  rw [hword] at hcol hentry
  have hpoint_eq : point = pos (32 * (col : Int) + entry.x) (entry.y - 17) entry.z := by
    funext d
    fin_cases d
    · exact hx
    · exact hy
    · exact hz
  have hposition : context.place point =
      MacroSeedR5Glue.move (MacroSeedR5Valid.qt anchor.branch)
        (MacroSeedR5Valid.vOff code.tiles.length (nativeSeedInput code hseed).origin)
        (SeedColumns.cellPos (MacroSeedR5Lane.resOrigin code.tiles.length) col entry) := by
    rw [← R5StarPredSeams.firstFrame_place, frame, hpoint_eq]
    exact seed_frame_column anchor.branch col entry
  have present : R5StarDecoderWitness.FullAtomAt (simulator code hcode hseed).seed
      (context.place point) (R5SeedReceiptNative.framedEntry anchor.branch entry) := by
    unfold R5StarDecoderWitness.FullAtomAt
    rw [R5StarConstruction.simulator_seed_raw, hposition]
    exact R5SeedReceiptNative.fullM_column
      ((nativeSeedInput code hseed).words_length hcode) anchor.active hcol hentry
  refine ⟨{
    recipe := .seed context .q6 _ True.intro anchor word receiver side frame gate
      (R5SeedReceiptNative.framedEntry anchor.branch entry) present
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

end Tile.Section4.Round3.R5StarSeedEntryMaterial
