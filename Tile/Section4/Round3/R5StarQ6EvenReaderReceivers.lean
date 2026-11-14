/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenReaderContact
import Tile.Section4.Round3.R5StarQ6EvenStoreReceivers
import Tile.Section4.Round3.R5StarEvenHeadInstalled

/-!
# Whole-star receivers of the original even Q6 reader

Native acceptance remains the controller's responsibility.

Covers all eight original reader ordinals, the branchLow-to-STORE seam,
both actual EN outputs, and the even HEAD LN0 hand-off at reader index 1.
The controller approved index 1 and output-bit-indexed EN on 2026-10-19.
No original source, semantic state, physical tile, or source carrier is changed.
The source-ready HEAD witness does not itself insert row 25 into the cone sum.
-/

set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarQ6EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (reader spellTile evenSpell)
open Q6StructuralReaderSchedule (Edge sourceRole targetRole ordinal out)
open Q6StructuralEvenRoute Q6StructuralEvenReaderRoute Q6StructuralEvenReaderGeometry
open Q6StructuralEvenStoreStart (saKey startPort startPort_key startPort_spell
  branchLow_output family_start_unique store_cell branchLow_cell branchLow_outDir
  branchLow_Support)
open Q6StructuralSpelling (northPortSpell)
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

theorem branchLow_spelled_output (s : State) (b : Bool) :
    spellTile (reader s b .branchLow) xm = some (evenSpell (startPort s b)) :=
  (spell_face_iff _ _ _).mpr (branchLow_output s b)

theorem startPort_evenNs (s : State) (b : Bool) :
    EvenNs (evenSpell (startPort s b)) := by
  rcases R5StarQ6EvenStationHeads.station_label _
    (reader_mem s b .branchLow) xm _ (branchLow_spelled_output s b)
    with ⟨n, he⟩ | hns
  · have typed : startPort s b = .north (.lo false .head n) :=
      evenSpell_injective he
    have hk := congrArg saKey typed
    rw [startPort_key] at hk
    cases hk
  · exact hns

/-- Only a literal-prefix certificate is decided. No dynamic String is simplified. -/
theorem startPort_prefix (s : State) (b : Bool) :
    (∃ suffix, evenSpell (startPort s b) = "c43-r1-north[" ++ suffix) ∨
    (∃ suffix, evenSpell (startPort s b) = "z9-down[z9-down[" ++ suffix) := by
  rw [startPort_spell]
  unfold startPort
  split_ifs
  · exact Or.inr ⟨northPortSpell (.sa false s b) ++ "]]", String.append_assoc⟩
  · exact Or.inl (R5StarQ6EvenStoreReceivers.north_prefix (.sa false s b))

theorem startPort_not_done (s : State) (b : Bool) :
    ¬ HeadIn [doneE] (evenSpell (startPort s b)) := by
  rcases startPort_prefix s b with ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- The ordinary HEAD candidate has the correct xp face but the wrong label.
An SA key survives the actual tail wrapper; LN0 has no SA key. -/
theorem startPort_not_head (s : State) (b : Bool) :
    evenSpell (startPort s b) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : startPort s b = .north (.ln false .head 0) :=
    evenSpell_injective he
  have hk := congrArg saKey typed
  rw [startPort_key] at hk
  cases hk

/-- Whole-star receiver of the original branchLow SA face. -/
theorem branchLow_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xm).opposite =
      some (FrozenFrames.label turn (evenSpell (startPort s b)))) :
    u = FrozenFrames.tile turn (cell s b 8).2 := by
  have hf' : u (turnJ turn xm.opposite) =
      some (FrozenFrames.label turn (evenSpell (startPort s b))) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _
    (reader_mem s b .branchLow) xm _ (branchLow_spelled_output s b)
    (startPort_evenNs s b) xp u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hm, hyf⟩ := Family.mem_fibre.mp hy
    rw [store_cell]
    exact he.trans (congrArg (FrozenFrames.tile turn)
      (family_start_unique s b y hm hyf))
  · exact (startPort_not_done s b hdone).elim
  · exact (startPort_not_head s b hhead).elim

/-- Actual-source-output form, requiring no caller-side namespace or source-state facts. -/
theorem branchLow_occurrence_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b 7)).opposite =
      ((cell s b 7).2 (outDir s b 7)).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b 8).2 := by
  apply branchLow_output_receiver turn s b u hu
  simpa only [branchLow_outDir, branchLow_cell, branchLow_spelled_output,
    Option.map_some] using hf

/-- Every positive whole-star contact of occurrence 7 is its original input
or its exact original STORE successor, on that successor's original input. -/
theorem branchLow_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b 7).2) u e) :
    e = turnJ turn (inDir s b 7) ∨
    (u = FrozenFrames.tile turn (cell s b 8).2 ∧
      e.opposite = turnJ turn (inDir s b 8)) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have face : (cell s b 7).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases branchLow_Support s b d face with hi | ho | ⟨hbad, _⟩
  · exact Or.inl (congrArg (turnJ turn) hi)
  · rw [branchLow_outDir] at ho
    subst d
    have source : FrozenFrames.tile turn (cell s b 7).2 (turnJ turn xm) =
        some (FrozenFrames.label turn (evenSpell (startPort s b))) := by
      rw [tile_face, branchLow_cell]
      change (spellTile (reader s b .branchLow) xm).map (FrozenFrames.label turn) = _
      exact congrArg (Option.map (FrozenFrames.label turn))
        (branchLow_spelled_output s b)
    have labelEq := Option.some.inj (hs.symm.trans source)
    refine Or.inr ⟨branchLow_output_receiver turn s b u hu
      (hf.trans (congrArg some labelEq)), ?_⟩
    change (turnJ turn xm).opposite = turnJ turn (outDir s b 7).opposite
    rw [branchLow_outDir, turnJ_opp]
  · omega


/-- The reader is the unchanged eight-cell prefix of the original source. -/
theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, List.length_map, readerRoles,
    List.length_cons, List.length_nil]

theorem reader_start_index (s : State) (b : Bool) :
    segStart s b .reader = 0 := rfl

private theorem internal_edge_of_ordinal (i : Nat) (hi : i < 7) :
    ∃ k : Edge, ordinal k = i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with h | h | h | h | h | h | h
  · exact ⟨.lu, h.symm⟩
  · exact ⟨.ln, h.symm⟩
  · exact ⟨.pb, h.symm⟩
  · exact ⟨.bl, h.symm⟩
  · exact ⟨.en, h.symm⟩
  · exact ⟨.branch, h.symm⟩
  · exact ⟨.back, h.symm⟩

/-- Every reader successor remains inside the original station, including
the first STORE cell after branchLow. -/
theorem reader_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length) :
    segStart s b .reader + i + 1 < (route s b).length := by
  have hstore := segStart_le s b .store 0
    (Q6StructuralEvenStoreStart.store_nonempty s b)
  rw [Q6StructuralEvenStoreStart.store_start_index, Nat.add_zero] at hstore
  rw [reader_length] at hi
  rw [reader_start_index, Nat.zero_add]
  omega

/-- The whole-star receiver at every original reader ordinal's chronological
output. Ordinal 7 uses the original branchLow-to-STORE seam. -/
theorem reader_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .reader + i))).opposite =
      ((cell s b (segStart s b .reader + i)).2
        (outDir s b (segStart s b .reader + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .reader + i + 1)).2 := by
  rw [reader_length] at hi
  simp only [reader_start_index, Nat.zero_add] at hf ⊢
  by_cases hinternal : i < 7
  · obtain ⟨k, hk⟩ := internal_edge_of_ordinal i hinternal
    rw [← hk] at hf ⊢
    have hf' : u (turnJ turn (out b k)).opposite =
        some (FrozenFrames.label turn (evenSpell (readerQuery s b k))) := by
      simpa only [reader_current, reader_outDir, reader_output, Option.map_some] using hf
    rw [reader_next]
    exact R5StarQ6EvenReaderContact.output_receiver turn s b k u hu hf'
  · have he : i = 7 := by omega
    subst i
    have hf' : u (turnJ turn xm).opposite =
        some (FrozenFrames.label turn (evenSpell (Q6StructuralEvenStoreStart.startPort s b))) := by
      simpa only [Q6StructuralEvenStoreStart.branchLow_outDir,
        Q6StructuralEvenStoreStart.branchLow_cell, spellTile_face,
        Q6StructuralEvenStoreStart.branchLow_output, Option.map_some] using hf
    exact branchLow_output_receiver turn s b u hu hf'

/-- EN is the same original full tile for either read-bit alias. -/
theorem en_bit_independent (s : State) (b c : Bool) :
    reader s b .en = reader s c .en := by
  cases b <;> cases c <;> rfl

/-- Both actual EN outputs, indexed by the output's bit, on either source alias. -/
theorem en_output_face (turn : Fin 4) (s : State) (sourceBit outputBit : Bool) :
    FrozenFrames.tile turn (cell s sourceBit 4).2
        (turnJ turn (out outputBit .en)) =
      some (FrozenFrames.label turn (evenSpell (readerQuery s outputBit .en))) := by
  change FrozenFrames.tile turn (cell s sourceBit (ordinal .en)).2
      (turnJ turn (out outputBit .en)) = _
  rw [reader_current]
  change FrozenFrames.tile turn (spellTile (reader s sourceBit .en))
      (turnJ turn (out outputBit .en)) = _
  rw [en_bit_independent s sourceBit outputBit, tile_face]
  have hout : spellTile (reader s outputBit .en) (out outputBit .en) =
      some (evenSpell (readerQuery s outputBit .en)) := by
    simpa only [sourceRole] using reader_output s outputBit .en
  exact congrArg (Option.map (FrozenFrames.label turn)) hout

/-- The extra EN output is not dropped: its full receiver is the branch cell
of its own output bit, regardless of the source's read-bit alias. -/
theorem en_output_receiver (turn : Fin 4) (s : State) (sourceBit outputBit : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (out outputBit .en)).opposite =
      FrozenFrames.tile turn (cell s sourceBit 4).2
        (turnJ turn (out outputBit .en))) :
    u = FrozenFrames.tile turn (cell s outputBit 5).2 := by
  rw [en_output_face] at hf
  change u = FrozenFrames.tile turn (cell s outputBit (ordinal .en + 1)).2
  rw [reader_next]
  exact R5StarQ6EvenReaderContact.output_receiver turn s outputBit .en u hu hf

/-- Full positive-contact classification, retaining EN's other output bit.
The source and both possible receivers are the original full physical tiles. -/
theorem reader_positive_contact_cases
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    (u = FrozenFrames.tile turn (cell s b (segStart s b .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .reader + i + 1))) ∨
    (i = 4 ∧
      u = FrozenFrames.tile turn (cell s (!b) (segStart s (!b) .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s (!b) (segStart s (!b) .reader + i + 1))) := by
  rw [reader_length] at hi
  simp only [reader_start_index, Nat.zero_add] at hp ⊢
  by_cases hinternal : i < 7
  · obtain ⟨k, hk⟩ := internal_edge_of_ordinal i hinternal
    rw [← hk] at hp ⊢
    rw [reader_current] at hp
    have hp' : 0 < bondStrength R5Platform.glue.interactionLaw
        (R5StarQ6EvenReaderContact.frameReader turn s b (sourceRole k)) u e := hp
    rcases R5StarQ6EvenReaderContact.positive_contact turn s b k u e hu hp' with
      hin | hnext | ⟨hken, halt⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl hnext)
    · subst k
      exact Or.inr (Or.inr ⟨rfl, halt⟩)
  · have he : i = 7 := by omega
    subst i
    rcases branchLow_positive_contact turn s b u e hu hp with hin | hnext
    · exact Or.inl hin
    · exact Or.inr (Or.inl hnext)

/-- STORE-shaped input-or-exact-child contract with the actual output bit
recorded explicitly. A different bit is possible only at original EN index 4. -/
theorem reader_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    ∃ outputBit : Bool, (outputBit = b ∨ i = 4) ∧
      u = FrozenFrames.tile turn
        (cell s outputBit (segStart s outputBit .reader + i + 1)).2 ∧
      e.opposite = turnJ turn
        (inDir s outputBit (segStart s outputBit .reader + i + 1)) := by
  rcases reader_positive_contact_cases turn s b i hi u e hu hp with
    hin | hnext | ⟨hen, halt⟩
  · exact Or.inl hin
  · exact Or.inr ⟨b, Or.inl rfl, hnext⟩
  · exact Or.inr ⟨!b, Or.inr hen, halt⟩

/-- Explicit end-of-reader identity for the original STORE source. -/
theorem reader_last_next_cell (s : State) (b : Bool) :
    cell s b (segStart s b .reader + (seg s b .reader).length) =
      ((Q6StructuralEvenStoreStart.startCell s b).1,
        spellTile (Q6StructuralEvenStoreStart.startCell s b).2) := by
  rw [reader_start_index, reader_length, Nat.zero_add]
  exact Q6StructuralEvenStoreStart.store_cell s b

/-- One uniform receiver statement covers every actual reader output.
At EN the caller chooses the output bit; at all other ordinals that choice
has no effect. The original source occurrence still uses its original bit. -/
theorem reader_output_receiver_by_output_bit
    (turn : Fin 4) (s : State) (b outputBit : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s (if i = 4 then outputBit else b) i)).opposite =
      ((cell s b i).2 (outDir s (if i = 4 then outputBit else b) i)).map
        (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s (if i = 4 then outputBit else b) (i + 1)).2 := by
  by_cases hen : i = 4
  · subst i
    change u (turnJ turn (outDir s outputBit 4)).opposite =
      ((cell s b 4).2 (outDir s outputBit 4)).map (FrozenFrames.label turn) at hf
    change u = FrozenFrames.tile turn (cell s outputBit 5).2
    have ho : outDir s outputBit 4 = out outputBit .en :=
      reader_outDir s outputBit .en
    rw [ho] at hf
    apply en_output_receiver turn s b outputBit u hu
    rw [tile_face]
    exact hf
  · rw [if_neg hen] at hf ⊢
    have h := reader_output_receiver turn s b i hi u hu
    simp only [reader_start_index, Nat.zero_add] at h
    exact h hf

/-- Every source occurrence used here is retained in the actual repaired U*.
The proof uses closed-label E exclusion; no physical stock is enumerated. -/
theorem station_cell_member_star (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (route s b).length) :
    FrozenFrames.tile turn (cell s b i).2 ∈
      DelayDepositRepairStock.starInventory.stock := by
  have hm := cell_mem s b i hi
  refine DelayDepositRepairStock.old_mem_star _
    (R5StarQ6EvenStationOwnership.station_mem_U5 turn _ hm) ?_
  apply R5StarOrientationRetention.frozen_closed_not_E
  intro d label hf
  exact (Q6ESourceLabels.station_shaped _ hm d label hf).2

theorem reader_source_member_star (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .reader).length) :
    FrozenFrames.tile turn (cell s b (segStart s b .reader + i)).2 ∈
      DelayDepositRepairStock.starInventory.stock :=
  station_cell_member_star turn s b _ (segStart_le s b .reader i hi)

theorem reader_next_member_star (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .reader).length) :
    FrozenFrames.tile turn (cell s b (segStart s b .reader + i + 1)).2 ∈
      DelayDepositRepairStock.starInventory.stock :=
  station_cell_member_star turn s b _ (reader_next_bound s b i hi)

/-- Both full EN children really occur in U*, independently of either alias. -/
theorem en_child_member_star (turn : Fin 4) (s : State) (outputBit : Bool) :
    FrozenFrames.tile turn (cell s outputBit 5).2 ∈
      DelayDepositRepairStock.starInventory.stock := by
  have hi : 4 < (seg s outputBit .reader).length := by rw [reader_length]; decide
  exact reader_next_member_star turn s outputBit 4 hi

/-- Route occurrence zero is the original LU, including its restored input. -/
theorem head_reader_zero (b : Bool) :
    cell .head b 0 =
      (readerPos b .lu,
        Q6StructuralEvenStation.spellTile
          (Q6StructuralEvenStation.reader .head b .lu)) :=
  reader_current .head b .lu

/-- Route occurrence one is the original LN, with the entire physical tile. -/
theorem head_reader_one (b : Bool) :
    cell .head b 1 =
      (readerPos b .ln,
        Q6StructuralEvenStation.spellTile
          (Q6StructuralEvenStation.reader .head b .ln)) :=
  reader_next .head b .lu

/-- Correct index: HEAD's LN0 receiver is occurrence 1, independently of the bit. -/
theorem head_ln_receiver_eq_reader_one (turn : Fin 4) (b : Bool) :
    R5StarEvenHeadInstalled.receiver turn =
      FrozenFrames.tile turn (cell .head b 1).2 := by
  rw [head_reader_one]
  exact congrArg (FrozenFrames.tile turn)
    (R5StarEvenHeadStation.receiver_bit_independent b).symm

/-- The receiver predecessor is exactly occurrence 1's chronological input. -/
theorem head_ln_receiverPred_eq_input_one (turn : Fin 4) (b : Bool) :
    R5StarEvenHeadInstalled.receiverPred turn =
      turnJ turn (inDir .head b 1) := by
  have hi : inDir .head b 1 = xm := reader_inDir .head b .ln
  rw [hi]
  rfl

/-- The corresponding full original cell belongs to the actual source family. -/
theorem head_reader_one_member_station (b : Bool) :
    (cell .head b 1).2 ∈ Q6StructuralEvenStation.family.stock := by
  rw [head_reader_one]
  rw [R5StarEvenHeadStation.receiver_bit_independent]
  exact R5StarEvenHeadStation.receiver_member

/-- The same source cell belongs to the real structural Q6E source base. -/
theorem head_reader_one_member_sourceBase (b : Bool) :
    (cell .head b 1).2 ∈ R5Q6Lo3Q6EStructural.sourceBase.stock := by
  rw [head_reader_one]
  rw [R5StarEvenHeadStation.receiver_bit_independent]
  exact R5StarEvenHeadInstalled.receiverBase_member

/-- The framed full tile occurs in its actual installed Q6E family. -/
theorem head_reader_one_member_q6e_U5 (turn : Fin 4) (b : Bool) :
    FrozenFrames.tile turn (cell .head b 1).2 ∈
      (P5SeamRepair.r5InventorySeam.family (R5Inventory.Fam.q6e turn)).stock := by
  rw [← head_ln_receiver_eq_reader_one turn b]
  exact R5StarEvenHeadInstalled.receiver_member_q6e_U5 turn

/-- E subtraction retains the same full framed tile in the Q6E row. -/
theorem head_reader_one_member_retained (turn : Fin 4) (b : Bool) :
    FrozenFrames.tile turn (cell .head b 1).2 ∈
      (DelayDepositRepairStock.retainedFamily (R5Inventory.Fam.q6e turn)).stock := by
  rw [← head_ln_receiver_eq_reader_one turn b]
  exact R5StarEvenHeadInstalled.receiver_member_retained turn

/-- Consequently the corrected receiver is a member of the actual repaired U*. -/
theorem head_reader_one_member_star (turn : Fin 4) (b : Bool) :
    FrozenFrames.tile turn (cell .head b 1).2 ∈
      DelayDepositRepairStock.starInventory.stock := by
  rw [← head_ln_receiver_eq_reader_one turn b]
  exact R5StarEvenHeadInstalled.receiver_member_star turn

/-- Source-ready bridge using a bounded actual reader occurrence, with no new carrier. -/
theorem head_ln_receiver_reader_witness (turn : Fin 4) (b : Bool) :
    ∃ i : Fin 8, i.val = 1 ∧
      R5StarEvenHeadInstalled.receiver turn =
        FrozenFrames.tile turn (cell .head b i.val).2 ∧
      R5StarEvenHeadInstalled.receiverPred turn =
        turnJ turn (inDir .head b i.val) ∧
      FrozenFrames.tile turn (cell .head b i.val).2 ∈
        DelayDepositRepairStock.starInventory.stock :=
  ⟨1, rfl, head_ln_receiver_eq_reader_one turn b,
    head_ln_receiverPred_eq_input_one turn b,
    head_reader_one_member_star turn b⟩

/-- LN has no face on the framed downward direction; LU does. -/
theorem head_ln_receiver_blank_zm (turn : Fin 4) :
    R5StarEvenHeadInstalled.receiver turn (turnJ turn zm) = none := by
  change FrozenFrames.tile turn R5StarEvenHeadInstalled.receiverBase
    (turnJ turn zm) = none
  rw [tile_face]
  rfl

/-- The requested index-zero full-tile equality is false in every frame. -/
theorem head_ln_receiver_ne_reader_zero (turn : Fin 4) (b : Bool) :
    R5StarEvenHeadInstalled.receiver turn ≠
      FrozenFrames.tile turn (cell .head b 0).2 := by
  intro he
  have blank :
      FrozenFrames.tile turn (cell .head b 0).2 (turnJ turn zm) = none := by
    rw [← he]
    exact head_ln_receiver_blank_zm turn
  rw [tile_face] at blank
  have nonblank : ((cell .head b 0).2 zm).map (FrozenFrames.label turn) ≠ none :=
    (DelayDepositRepairStock.map_ne_none (FrozenFrames.label turn) _).mpr
      (reader_lu_input .head b)
  exact nonblank blank

/-- Its designated-input counterpart is also false at index zero. -/
theorem head_ln_receiverPred_ne_input_zero (turn : Fin 4) (b : Bool) :
    R5StarEvenHeadInstalled.receiverPred turn ≠
      turnJ turn (inDir .head b 0) := by
  intro he
  change turnJ turn xm = turnJ turn zm at he
  have bad : (xm : Direction 3) = zm := (turnJ turn).injective he
  exact (by decide : (xm : Direction 3) ≠ zm) bad

/-- Concrete full-tile counterexample: state HEAD, read bit false, frame zero. -/
theorem head_ln_index_zero_counterexample :
    R5StarEvenHeadInstalled.receiver 0 ≠
      FrozenFrames.tile 0 (cell .head false 0).2 ∧
    R5StarEvenHeadInstalled.receiverPred 0 ≠
      turnJ 0 (inDir .head false 0) :=
  ⟨head_ln_receiver_ne_reader_zero 0 false,
    head_ln_receiverPred_ne_input_zero 0 false⟩


/-- The HEAD LN0 child lies in the bounded original READER source occurrences.
This is the row-25 hand-off fact, without creating or modifying a cone carrier. -/
theorem head_ln0_reader_source (turn : Fin 4) (b : Bool) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      R5StarEvenHeadInstalled.receiver turn =
        FrozenFrames.tile turn (cell .head b (segStart .head b .reader + i)).2 ∧
      R5StarEvenHeadInstalled.receiverPred turn =
        turnJ turn (inDir .head b (segStart .head b .reader + i)) ∧
      FrozenFrames.tile turn (cell .head b (segStart .head b .reader + i)).2 ∈
        DelayDepositRepairStock.starInventory.stock := by
  refine ⟨1, ?_, ?_⟩
  · rw [reader_length]
    decide
  · simp only [reader_start_index, Nat.zero_add]
    exact ⟨head_ln_receiver_eq_reader_one turn b,
      head_ln_receiverPred_eq_input_one turn b,
      head_reader_one_member_star turn b⟩

/-- Consume the existing even-HEAD LN0 child alternative directly as an original
reader occurrence with its exact back-pointing designated input. -/
theorem head_ln0_child_is_reader_source (turn : Fin 4) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (h : u = R5StarEvenHeadInstalled.receiver turn ∧
      e.opposite = R5StarEvenHeadInstalled.receiverPred turn) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      u = FrozenFrames.tile turn (cell .head b (segStart .head b .reader + i)).2 ∧
      e.opposite = turnJ turn (inDir .head b (segStart .head b .reader + i)) := by
  obtain ⟨i, hi, ht, hd, _⟩ := head_ln0_reader_source turn b
  exact ⟨i, hi, h.1.trans ht, h.2.trans hd⟩

end Tile.Section4.Round3.R5StarQ6EvenReaderReceivers
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.branchLow_spelled_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.startPort_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.startPort_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.startPort_not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.startPort_not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.branchLow_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.branchLow_occurrence_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.branchLow_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_start_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.en_bit_independent
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.en_output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.en_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_positive_contact_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_last_next_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_output_receiver_by_output_bit
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.station_cell_member_star
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_source_member_star
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.reader_next_member_star
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.en_child_member_star
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiver_eq_reader_one
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiverPred_eq_input_one
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one_member_station
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one_member_sourceBase
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one_member_q6e_U5
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one_member_retained
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_reader_one_member_star
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiver_reader_witness
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiver_blank_zm
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiver_ne_reader_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_receiverPred_ne_input_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln_index_zero_counterexample
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln0_reader_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderReceivers.head_ln0_child_is_reader_source
