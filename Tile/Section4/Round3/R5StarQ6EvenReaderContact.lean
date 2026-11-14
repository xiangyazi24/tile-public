/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.Q6StructuralEvenReaderRoute
import Tile.Section4.Round3.Q6StructuralEvenReaderGeometry
import Tile.Section4.Round3.R5StarQ6EvenStationOwnership
import Tile.Section4.Round3.R5StarOrientationProjection

/-! # Whole-U* contacts of the seven internal even reader sources

The source is the actual original even reader, including the restored HEAD LU.
Every positive contact is its chronological input, its exact next reader tile
on that reader's input, or EN's exact alternate-bit branch child on its input.
All stock receivers are quantified over the actual repaired U*. This covers
only the seven internal reader sources, not the eighth reader's store junction
or the remaining even-station segments.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarQ6EvenReaderContact
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (reader spellTile evenSpell)
open Q6StructuralReaderSchedule (Edge sourceRole targetRole ordinal out)
open Q6StructuralEvenReaderRoute
open Q6StructuralEvenReaderGeometry
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

/-- The actual original reader source in its installed frame. -/
def frameReader (turn : Fin 4) (s : State) (b : Bool) (r : Role) : PhysicalTile 3 String :=
  FrozenFrames.tile turn (spellTile (reader s b r))

/-- Every internal reader query is in the even station namespace. -/
theorem query_evenNs (s : State) (b : Bool) (k : Edge) :
    EvenNs (evenSpell (readerQuery s b k)) := by
  rcases R5StarQ6EvenStationHeads.station_label _ (reader_mem s b (sourceRole k))
    (out b k) _ (reader_output s b k) with ⟨n, h⟩ | h
  · have typed : readerQuery s b k = .north (.lo false .head n) :=
      Q6StructuralEvenRoute.evenSpell_injective h
    cases tail : hasTail s <;> cases k <;>
      simp [readerQuery, readerPort, tail] at typed
  · exact h

/-- No internal reader output is the terminal fork's reset namespace. -/
theorem query_not_done (s : State) (b : Bool) (k : Edge) :
    ¬ HeadIn [doneE] (evenSpell (readerQuery s b k)) := by
  rcases readerQuery_prefix s b k with ⟨suffix, h⟩ | ⟨suffix, h⟩
  · rw [h]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)
  · rw [h]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- The ordinary HEAD's LN0 alternative cannot receive an internal reader output
on the queried opposite face. The only geometric candidate emits Q, not LN0. -/
theorem query_not_head (s : State) (b : Bool) (k : Edge)
    (hd : (out b k).opposite = xp)
    (hl : evenSpell (readerQuery s b k) = R5StarOrientationHeads.outputLabel false) :
    False := by
  have hk : k = .branch := by
    cases k <;> cases b <;> first
      | rfl
      | exact absurd hd (by decide)
  subst k
  have typed : readerQuery s b .branch = .north (.ln false .head 0) :=
    Q6StructuralEvenRoute.evenSpell_injective hl
  cases tail : hasTail s <;> simp [readerQuery, readerPort, tail] at typed

/-- The whole repaired stock has exactly the actual next reader as the receiver
of an internal reader output, in the same installed frame. -/
theorem output_receiver (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (out b k)).opposite =
      some (FrozenFrames.label turn (evenSpell (readerQuery s b k)))) :
    u = frameReader turn s b (targetRole k) := by
  have hf' : u (turnJ turn (out b k).opposite) =
      some (FrozenFrames.label turn (evenSpell (readerQuery s b k))) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _
    (reader_mem s b (sourceRole k)) (out b k) _ (reader_output s b k)
    (query_evenNs s b k) (out b k).opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, hd, hl⟩
  · rw [reader_query_fibre, Finset.mem_singleton] at hy
    exact he.trans (congrArg (FrozenFrames.tile turn) hy)
  · exact (query_not_done s b k hdone).elim
  · have hd' : (out b k).opposite = xp := (turnJ turn).injective hd
    exact (query_not_head s b k hd' hl).elim

private theorem output_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u (turnJ turn (out b k))) :
    u = frameReader turn s b (targetRole k) := by
  obtain ⟨l, hs, hf⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have source : frameReader turn s b (sourceRole k) (turnJ turn (out b k)) =
      some (FrozenFrames.label turn (evenSpell (readerQuery s b k))) := by
    rw [frameReader, tile_face, reader_output]
    rfl
  have eq := Option.some.inj (hs.symm.trans source)
  apply output_receiver turn s b k u hu
  exact hf.trans (congrArg some eq)

/-- EN's complete original tile is independent of the selected read bit. -/
theorem en_bit_independent (s : State) (b : Bool) :
    reader s b .en = reader s (!b) .en := by
  funext d
  simp [Q6StructuralEvenStation.reader, readerTile, rawTile]

private theorem child_input (s : State) (b : Bool) (k : Edge) :
    Q6StructuralEvenRoute.inDir s b (ordinal k + 1) = (out b k).opposite := by
  change (Q6StructuralEvenRoute.outDir s b (ordinal k)).opposite = _
  rw [reader_outDir]

/-- Actual whole-U* outgoing contact of each original internal even reader.
The two children retain the exact original chronological input, and the
alternate-bit child is permitted only at EN. No receiver premise is carried. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u e) :
    e = turnJ turn (Q6StructuralEvenRoute.inDir s b (ordinal k)) ∨
    (u = FrozenFrames.tile turn (Q6StructuralEvenRoute.cell s b (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Q6StructuralEvenRoute.inDir s b (ordinal k + 1))) ∨
    (k = .en ∧
      u = FrozenFrames.tile turn (Q6StructuralEvenRoute.cell s (!b) (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Q6StructuralEvenRoute.inDir s (!b) (ordinal k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, _⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have raw : spellTile (reader s b (sourceRole k)) d ≠ none := by
    intro hn
    rw [frameReader, tile_face, hn] at hs
    cases hs
  have face : (Q6StructuralEvenRoute.cell s b (ordinal k)).2 d ≠ none := by
    rw [reader_current]
    exact raw
  rcases reader_support s b k d face with hi | ho | ⟨hk, hd⟩
  · exact Or.inl (congrArg (turnJ turn) hi)
  · rw [reader_outDir] at ho
    subst d
    right; left
    constructor
    · rw [reader_next]
      exact output_contact turn s b k u hu hp
    · rw [child_input, turnJ_opp]
  · have ke : k = .en := by cases k <;> simp_all [ordinal]
    subst k
    have alternate : d = out (!b) .en := by cases b <;> exact hd
    rw [alternate] at hp ⊢
    have same : frameReader turn s b (sourceRole .en) =
        frameReader turn s (!b) (sourceRole .en) :=
      congrArg (fun t => FrozenFrames.tile turn (spellTile t)) (en_bit_independent s b)
    rw [same] at hp
    right; right
    refine ⟨rfl, ?_, ?_⟩
    · rw [reader_next]
      exact output_contact turn s (!b) .en u hu hp
    · rw [child_input, turnJ_opp]

end Tile.Section4.Round3.R5StarQ6EvenReaderContact

#check @Tile.Section4.Round3.R5StarQ6EvenReaderContact.output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderContact.output_receiver
#check @Tile.Section4.Round3.R5StarQ6EvenReaderContact.en_bit_independent
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderContact.en_bit_independent
#check @Tile.Section4.Round3.R5StarQ6EvenReaderContact.positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenReaderContact.positive_contact
