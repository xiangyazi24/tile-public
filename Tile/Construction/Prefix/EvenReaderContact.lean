/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenReaderRoute
import Tile.Construction.Prefix.EvenReaderGeometry
import Tile.Construction.Prefix.EvenStationOwnership
import Tile.Construction.Orientation.Projection

/-! # Whole-U* contacts of the seven internal even reader sources

The source is the actual original even reader, including the restored HEAD LU.
Every positive contact is its chronological input, its exact next reader tile
on that reader's input, or EN's exact alternate-bit branch child on its input.
All stock receivers are quantified over the actual repaired U*. This covers
only the seven internal reader sources, not the eighth reader's store junction
or the remaining even-station segments.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.EvenReaderContact
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)
open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)
open Tile.Construction.Prefix.EvenReaderRoute
open Tile.Construction.Prefix.EvenReaderGeometry
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The actual original reader source in its installed frame. -/
def frameReader (turn : Fin 4) (s : State) (b : Bool) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (spellTile (reader s b r))

/-- Every internal reader query is in the even station namespace. -/
theorem query_evenNs (s : State) (b : Bool) (k : Edge) :
    EvenNs (evenSpell (readerQuery s b k)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label _ (reader_mem s b (sourceRole k))
    (out b k) _ (reader_output s b k) with ⟨n, h⟩ | h
  · have typed : readerQuery s b k = .north (.lo false .head n) :=
      Tile.Construction.Prefix.EvenRoute.evenSpell_injective h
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
    (hl : evenSpell (readerQuery s b k) = Tile.Construction.Orientation.Heads.outputLabel false) :
    False := by
  have hk : k = .branch := by
    cases k <;> cases b <;> first
      | rfl
      | exact absurd hd (by decide)
  subst k
  have typed : readerQuery s b .branch = .north (.ln false .head 0) :=
    Tile.Construction.Prefix.EvenRoute.evenSpell_injective hl
  cases tail : hasTail s <;> simp [readerQuery, readerPort, tail] at typed

/-- The whole repaired stock has exactly the actual next reader as the receiver
of an internal reader output, in the same installed frame. -/
theorem output_receiver (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (out b k)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k)))) :
    u = frameReader turn s b (targetRole k) := by
  have hf' : u (turnJ turn (out b k).opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _
    (reader_mem s b (sourceRole k)) (out b k) _ (reader_output s b k)
    (query_evenNs s b k) (out b k).opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, hd, hl⟩
  · rw [reader_query_fibre, Finset.mem_singleton] at hy
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) hy)
  · exact (query_not_done s b k hdone).elim
  · have hd' : (out b k).opposite = xp := (turnJ turn).injective hd
    exact (query_not_head s b k hd' hl).elim

private theorem output_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u (turnJ turn (out b k))) :
    u = frameReader turn s b (targetRole k) := by
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have source : frameReader turn s b (sourceRole k) (turnJ turn (out b k)) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k))) := by
    rw [frameReader, tile_face, reader_output]
    rfl
  have eq := Option.some.inj (hs.symm.trans source)
  apply output_receiver turn s b k u hu
  exact hf.trans (congrArg some eq)

/-- EN's complete original tile is independent of the selected read bit. -/
theorem en_bit_independent (s : State) (b : Bool) :
    reader s b .en = reader s (!b) .en := by
  funext d
  simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile]

private theorem child_input (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k + 1) = (out b k).opposite := by
  change (Tile.Construction.Prefix.EvenRoute.outDir s b (ordinal k)).opposite = _
  rw [reader_outDir]

/-- Actual whole-U* outgoing contact of each original internal even reader.
The two children retain the exact original chronological input, and the
alternate-bit child is permitted only at EN. No receiver premise is carried. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u e) :
    e = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.EvenRoute.cell s b
        (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k + 1))) ∨
    (k = .en ∧
      u = Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.EvenRoute.cell s (!b)
          (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s (!b)
          (ordinal k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, _⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have raw : spellTile (reader s b (sourceRole k)) d ≠ none := by
    intro hn
    rw [frameReader, tile_face, hn] at hs
    cases hs
  have face : (Tile.Construction.Prefix.EvenRoute.cell s b (ordinal k)).2 d ≠ none := by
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
      congrArg (fun t => Tile.Construction.Frames.Frozen.tile turn (spellTile t))
          (en_bit_independent s b)
    rw [same] at hp
    right; right
    refine ⟨rfl, ?_, ?_⟩
    · rw [reader_next]
      exact output_contact turn s (!b) .en u hu hp
    · rw [child_input, turnJ_opp]

end Tile.Construction.Prefix.EvenReaderContact

#check @Tile.Construction.Prefix.EvenReaderContact.output_receiver
#print axioms Tile.Construction.Prefix.EvenReaderContact.output_receiver
#check @Tile.Construction.Prefix.EvenReaderContact.en_bit_independent
#print axioms Tile.Construction.Prefix.EvenReaderContact.en_bit_independent
#check @Tile.Construction.Prefix.EvenReaderContact.positive_contact
#print axioms Tile.Construction.Prefix.EvenReaderContact.positive_contact
