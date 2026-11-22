/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenReaderContact
import Tile.Construction.Prefix.EvenStoreReceivers
import Tile.Construction.Head.EvenHeadInstalled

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
namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)
open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)
open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenReaderRoute
open Tile.Construction.Prefix.EvenReaderGeometry
open Tile.Construction.Prefix.EvenStoreStart (saKey startPort startPort_key startPort_spell
  branchLow_output family_start_unique store_cell branchLow_cell branchLow_outDir
  branchLow_Support)
open Tile.Construction.Prefix.Spelling (northPortSpell)
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem branchLow_spelled_output (s : State) (b : Bool) :
    spellTile (reader s b .branchLow) xm = some (evenSpell (startPort s b)) :=
  (spell_face_iff _ _ _).mpr (branchLow_output s b)

theorem startPort_evenNs (s : State) (b : Bool) :
    EvenNs (evenSpell (startPort s b)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label _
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
  · exact Or.inl (Tile.Construction.Prefix.EvenStoreReceivers.north_prefix (.sa false s b))

theorem startPort_not_done (s : State) (b : Bool) :
    ¬ HeadIn [doneE] (evenSpell (startPort s b)) := by
  rcases startPort_prefix s b with ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- The ordinary HEAD candidate has the correct xp face but the wrong label.
An SA key survives the actual tail wrapper; LN0 has no SA key. -/
theorem startPort_not_head (s : State) (b : Bool) :
    evenSpell (startPort s b) ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  intro he
  have typed : startPort s b = .north (.ln false .head 0) :=
    evenSpell_injective he
  have hk := congrArg saKey typed
  rw [startPort_key] at hk
  cases hk

/-- Whole-star receiver of the original branchLow SA face. -/
theorem branchLow_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xm).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b)))) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b 8).2 := by
  have hf' : u (turnJ turn xm.opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _
    (reader_mem s b .branchLow) xm _ (branchLow_spelled_output s b)
    (startPort_evenNs s b) xp u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hm, hyf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    rw [store_cell]
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn)
      (family_start_unique s b y hm hyf))
  · exact (startPort_not_done s b hdone).elim
  · exact (startPort_not_head s b hhead).elim

/-- Every positive whole-star contact of occurrence 7 is its original input
or its exact original STORE successor, on that successor's original input. -/
theorem branchLow_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b 7).2) u e) :
    e = turnJ turn (inDir s b 7) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (cell s b 8).2 ∧
      e.opposite = turnJ turn (inDir s b 8)) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have face : (cell s b 7).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases branchLow_Support s b d face with hi | ho | ⟨hbad, _⟩
  · exact Or.inl (congrArg (turnJ turn) hi)
  · rw [branchLow_outDir] at ho
    subst d
    have source : Tile.Construction.Frames.Frozen.tile turn (cell s b 7).2 (turnJ turn xm) =
        some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b))) := by
      rw [tile_face, branchLow_cell]
      change (spellTile (reader s b .branchLow) xm).map (Tile.Construction.Frames.Frozen.label
          turn) = _
      exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label turn))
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
    segStart s b .reader = 0 := by
  simp only [segStart, before, List.length_nil]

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
    (Tile.Construction.Prefix.EvenStoreStart.store_nonempty s b)
  rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index, Nat.add_zero] at hstore
  rw [reader_length] at hi
  rw [reader_start_index, Nat.zero_add]
  omega

/-- Full positive-contact classification, retaining EN's other output bit.
The source and both possible receivers are the original full physical tiles. -/
theorem reader_positive_contact_cases
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .reader + i + 1))) ∨
    (i = 4 ∧
      u = Tile.Construction.Frames.Frozen.tile turn (cell s (!b)
          (segStart s (!b) .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s (!b) (segStart s (!b) .reader + i + 1))) := by
  rw [reader_length] at hi
  simp only [reader_start_index, Nat.zero_add] at hp ⊢
  by_cases hinternal : i < 7
  · obtain ⟨k, hk⟩ := internal_edge_of_ordinal i hinternal
    rw [← hk] at hp ⊢
    rw [reader_current] at hp
    have hp' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (Tile.Construction.Prefix.EvenReaderContact.frameReader turn s b (sourceRole k)) u e := hp
    rcases Tile.Construction.Prefix.EvenReaderContact.positive_contact turn s b k u e hu hp' with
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
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    ∃ outputBit : Bool, (outputBit = b ∨ i = 4) ∧
      u = Tile.Construction.Frames.Frozen.tile turn
        (cell s outputBit (segStart s outputBit .reader + i + 1)).2 ∧
      e.opposite = turnJ turn
        (inDir s outputBit (segStart s outputBit .reader + i + 1)) := by
  rcases reader_positive_contact_cases turn s b i hi u e hu hp with
    hin | hnext | ⟨hen, halt⟩
  · exact Or.inl hin
  · exact Or.inr ⟨b, Or.inl rfl, hnext⟩
  · exact Or.inr ⟨!b, Or.inr hen, halt⟩

/-- Every source occurrence used here is retained in the actual repaired U*.
The proof uses closed-label E exclusion; no physical stock is enumerated. -/
theorem station_cell_member_star (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (route s b).length) :
    Tile.Construction.Frames.Frozen.tile turn (cell s b i).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm := cell_mem s b i hi
  refine Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _
    (Tile.Construction.Prefix.EvenStationOwnership.station_mem_U5 turn _ hm) ?_
  apply Tile.Construction.Orientation.Retention.frozen_closed_not_E
  intro d label hf
  exact (Tile.Construction.Prefix.EvenSourceLabels.station_shaped _ hm d label hf).2

/-- Route occurrence one is the original LN, with the entire physical tile. -/
theorem head_reader_one (b : Bool) :
    cell .head b 1 =
      (readerPos b .ln,
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader .head b .ln)) :=
  reader_next .head b .lu

/-- Correct index: HEAD's LN0 receiver is occurrence 1, independently of the bit. -/
theorem head_ln_receiver_eq_reader_one (turn : Fin 4) (b : Bool) :
    Tile.Construction.Head.EvenHeadInstalled.receiver turn =
      Tile.Construction.Frames.Frozen.tile turn (cell .head b 1).2 := by
  rw [head_reader_one]
  exact congrArg (Tile.Construction.Frames.Frozen.tile turn)
    (Tile.Construction.Head.EvenHeadStation.receiver_bit_independent b).symm

/-- The receiver predecessor is exactly occurrence 1's chronological input. -/
theorem head_ln_receiverPred_eq_input_one (turn : Fin 4) (b : Bool) :
    Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
      turnJ turn (inDir .head b 1) := by
  have hi : inDir .head b 1 = xm := reader_inDir .head b .ln
  rw [hi]
  rfl

/-- Consequently the corrected receiver is a member of the actual repaired U*. -/
theorem head_reader_one_member_star (turn : Fin 4) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile turn (cell .head b 1).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [← head_ln_receiver_eq_reader_one turn b]
  exact Tile.Construction.Head.EvenHeadInstalled.receiver_member_star turn

/-- The HEAD LN0 child lies in the bounded original READER source occurrences.
This is the row-25 hand-off fact, without creating or modifying a cone carrier. -/
theorem head_ln0_reader_source (turn : Fin 4) (b : Bool) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      Tile.Construction.Head.EvenHeadInstalled.receiver turn =
        Tile.Construction.Frames.Frozen.tile turn (cell .head b (segStart .head b .reader + i)).2 ∧
      Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
        turnJ turn (inDir .head b (segStart .head b .reader + i)) ∧
      Tile.Construction.Frames.Frozen.tile turn (cell .head b (segStart .head b .reader + i)).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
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
    (h : u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
      e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      u = Tile.Construction.Frames.Frozen.tile turn (cell .head b
          (segStart .head b .reader + i)).2 ∧
      e.opposite = turnJ turn (inDir .head b (segStart .head b .reader + i)) := by
  obtain ⟨i, hi, ht, hd, _⟩ := head_ln0_reader_source turn b
  exact ⟨i, hi, h.1.trans ht, h.2.trans hd⟩

end Tile.Construction.Prefix.EvenReaderReceivers
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.branchLow_spelled_output
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.startPort_evenNs
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.startPort_prefix
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.startPort_not_done
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.startPort_not_head
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.branchLow_output_receiver
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.branchLow_positive_contact
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.reader_length
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.reader_start_index
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.reader_next_bound
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact_cases
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.station_cell_member_star
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_reader_one
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_ln_receiver_eq_reader_one
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_ln_receiverPred_eq_input_one
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_reader_one_member_star
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_ln0_reader_source
#print axioms Tile.Construction.Prefix.EvenReaderReceivers.head_ln0_child_is_reader_source
