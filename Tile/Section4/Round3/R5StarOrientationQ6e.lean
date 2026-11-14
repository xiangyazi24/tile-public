/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenReaderReceivers
import Tile.Section4.Round3.R5StarQ6EvenStoreReceivers
import Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers
import Tile.Section4.Round3.R5StarQ6EvenTailReceivers
import Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers
import Tile.Section4.Round3.R5StarOrientationCertificate

/-!
# The unconditional even Q6 station orientation block

Source candidate on master 33287d6ed36b13b11bf3377d50e418361c0bb91c.
Every occurrence of every even station is included, with its unchanged framed
physical tile and chronological input. The nine committed segment laws supply
all contacts. EN's other bit and FORK's next-state LU remain in this block.
The sole direct external alternative is the committed even-splice block.

Native CHECK is owned by the controller. Compile this text as Q6eProbe before
acceptance; this source packet makes no claim of a completed kernel check.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationQ6e

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenRoute
open Q6StructuralEvenStation (spellTile evenSpell)
open OwnedFrame (turnJ tile_face)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

-- Prevent declaration elaboration from evaluating the station's entire source list.
-- `route` is an abbreviation of stationPiece; its target must also be guarded.
-- Explicit source equations and named rewrites below retain their original meaning.
attribute [local irreducible] Q6StructuralEvenStation.stationPiece
  Q6StructuralEvenRoute.cell Q6StructuralEvenRoute.seg Q6StructuralEvenRoute.segStart

/-- All actual original source occurrences; no contact certificate is stored. -/
structure Src where
  turn : Fin 4
  state : State
  bit : Bool
  index : Fin (route state bit).length

/-- The full original physical tile at the occurrence, in its installed frame. -/
def tileRaw (s : Src) : PhysicalTile 3 String :=
  FrozenFrames.tile s.turn (cell s.state s.bit s.index.val).2

/-- The original chronological input, with the same frame. -/
noncomputable def input (s : Src) : Direction 3 :=
  turnJ s.turn (inDir s.state s.bit s.index.val)

/-- Embed a segment ordinal using the checked original route boundary. -/
def ofSegment (turn : Fin 4) (s : State) (b : Bool) (X : Seg)
    (i : Nat) (hi : i < (seg s b X).length) : Src :=
  ⟨turn, s, b, ⟨segStart s b X + i, segStart_le s b X i hi⟩⟩

/-- Every in-range occurrence belongs to one of the nine original segments.
This is an arithmetic partition of concatenated list lengths. -/
theorem segment_of_index (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) :
    ∃ X : Seg, ∃ i : Nat, i < (seg s b X).length ∧ k = segStart s b X + i := by
  have hlen := congrArg List.length (route_eq s b)
  simp only [List.length_append] at hlen
  by_cases h0 : k < segStart s b .reader + (seg s b .reader).length
  · refine ⟨.reader, k - segStart s b .reader, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h1 : k < segStart s b .store + (seg s b .store).length
  · refine ⟨.store, k - segStart s b .store, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h2 : k < segStart s b .double + (seg s b .double).length
  · refine ⟨.double, k - segStart s b .double, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h3 : k < segStart s b .ret + (seg s b .ret).length
  · refine ⟨.ret, k - segStart s b .ret, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h4 : k < segStart s b .lo + (seg s b .lo).length
  · refine ⟨.lo, k - segStart s b .lo, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h5 : k < segStart s b .marker + (seg s b .marker).length
  · refine ⟨.marker, k - segStart s b .marker, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h6 : k < segStart s b .detour + (seg s b .detour).length
  · refine ⟨.detour, k - segStart s b .detour, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h7 : k < segStart s b .guide + (seg s b .guide).length
  · refine ⟨.guide, k - segStart s b .guide, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  refine ⟨.fork, k - segStart s b .fork, ?_, ?_⟩ <;>
    simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega

/-- Every source is a member of the actual repaired star inventory. -/
theorem star_mem (s : Src) : tileRaw s ∈ starInventory.stock :=
  R5StarQ6EvenReaderReceivers.station_cell_member_star
    s.turn s.state s.bit s.index.val s.index.isLt

private theorem spelled_nonblank {t : PhysicalTile 3 Label} {d : Direction 3}
    {l : Label} (hf : t d = some l) : spellTile t d ≠ none := by
  rw [spellTile_face, hf]
  exact Option.some_ne_none _

section Reader
open Q6StructuralReaderSchedule (Edge ordinal out targetRole)
open Q6StructuralEvenReaderGeometry Q6StructuralEvenReaderRoute
open R5StarQ6EvenReaderReceivers

private theorem reader_receiver_input (s : State) (b : Bool) (k : Edge) :
    spellTile (Q6StructuralEvenStation.reader s b (targetRole k))
      (out b k).opposite ≠ none := by
  have hm : spellTile (Q6StructuralEvenStation.reader s b (targetRole k)) ∈
      Q6StructuralEvenStation.family.fibre (out b k).opposite
        (some (evenSpell (readerQuery s b k))) := by
    rw [reader_query_fibre]
    exact Finset.mem_singleton_self _
  rw [(Family.mem_fibre.mp hm).2]
  exact Option.some_ne_none _

private theorem reader_input_nonblank (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length) :
    (cell s b (segStart s b .reader + i)).2
      (inDir s b (segStart s b .reader + i)) ≠ none := by
  rw [reader_length] at hi
  rw [reader_start_index, Nat.zero_add]
  cases i with
  | zero => exact reader_lu_input s b
  | succ j =>
    have hj : j < 7 := by omega
    have he : ∃ k : Edge, ordinal k = j := by
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hs with h | h | h | h | h | h | h
      · exact ⟨.lu, h.symm⟩
      · exact ⟨.ln, h.symm⟩
      · exact ⟨.pb, h.symm⟩
      · exact ⟨.bl, h.symm⟩
      · exact ⟨.en, h.symm⟩
      · exact ⟨.branch, h.symm⟩
      · exact ⟨.back, h.symm⟩
    obtain ⟨k, hk⟩ := he
    rw [← hk]
    change (cell s b (ordinal k + 1)).2 (outDir s b (ordinal k)).opposite ≠ none
    rw [reader_next, reader_outDir]
    exact reader_receiver_input s b k
end Reader

section Return
open R5StarQ6EvenStoreReceivers.NativeGeometry (returnFirst returnFirst_position returnFirst_faces)
open R5StarQ6EvenDoubleReturnReceivers

private theorem return_first_input_nonblank (s : State) (b : Bool) :
    (cell s b (segStart s b .ret)).2 (inDir s b (segStart s b .ret)) ≠ none := by
  rw [return_first_cell, ReturnDirections.first_inDir]
  change spellTile (returnFirst s b).2 (if hasTail s then zm else xm) ≠ none
  apply (spellTile_blank _ _).not.mpr
  cases ht : hasTail s with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [returnFirst_faces s b ht]
    exact Option.some_ne_none _
  | true =>
    simp only [if_true]
    have hsite : (returnFirst s b).1 = Q6StructuralStation.returnSite s b := by
      rw [returnFirst_position]
      rfl
    have hf : (returnFirst s b).2 zm = some (.doubleOut false s b) := by
      change Q6StructuralStation.nativeReturnTile false s b (returnFirst s b).1 _ zm = _
      simp [Q6StructuralStation.nativeReturnTile, ht, hsite, xm, zm]
    rw [hf]
    exact Option.some_ne_none _

private theorem return_input_nonblank (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .ret).length) :
    (cell s b (segStart s b .ret + i)).2
      (inDir s b (segStart s b .ret + i)) ≠ none := by
  cases i with
  | zero =>
    simpa only [Nat.add_zero] using return_first_input_nonblank s b
  | succ j =>
    obtain ⟨edge, _, hnext, hout, _⟩ :=
      ReturnDirections.ordinal_edge s b j (by omega)
    rw [show segStart s b .ret + (j + 1) = (segStart s b .ret + j) + 1 by omega]
    change (cell s b ((segStart s b .ret + j) + 1)).2
      (outDir s b (segStart s b .ret + j)).opposite ≠ none
    rw [hnext, hout]
    exact spelled_nonblank (ReturnEdges.edge_input s b edge)
end Return

/-- Original chronological input is nonblank for every authentic segment ordinal. -/
theorem segment_input_nonblank (s : State) (b : Bool) (X : Seg) (i : Nat)
    (hi : i < (seg s b X).length) :
    (cell s b (segStart s b X + i)).2
      (inDir s b (segStart s b X + i)) ≠ none := by
  cases X with
  | reader => exact reader_input_nonblank s b i hi
  | store =>
    obtain ⟨r, _, _, hc, hd, _⟩ :=
      R5StarQ6EvenStoreReceivers.store_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (R5StarQ6EvenStoreReceivers.NativeGeometry.input_face s b r)
  | double =>
    have ht := R5StarQ6EvenDoubleReturnReceivers.double_hasTail s b i hi
    have hb : i < 28 := by
      simpa only [R5StarQ6EvenDoubleReturnReceivers.double_segment_length s b ht] using hi
    let j : Fin 28 := ⟨i, hb⟩
    change (cell s b (segStart s b .double + j.val)).2
      (inDir s b (segStart s b .double + j.val)) ≠ none
    rw [R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_spec s b ht j,
      R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_inDir s b ht j]
    exact spelled_nonblank (R5StarQ6EvenDoubleReturnReceivers.NativeDouble.input_face s b j)
  | ret => exact return_input_nonblank s b i hi
  | lo =>
    obtain ⟨r, _, hc, hd, _, _⟩ := R5StarQ6EvenLoMarkerReceivers.lo_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_input_face s b r)
  | marker =>
    obtain ⟨j, _, hc, hd, _, _⟩ := R5StarQ6EvenLoMarkerReceivers.marker_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_input_face s b j)
  | detour =>
    obtain ⟨j, _, hc, hd, _, hf, _⟩ := R5StarQ6EvenTailReceivers.detour_source_spec s b i hi
    rw [hc, hd]
    change Q6StructuralEvenStation.detourTile j
      (R5StarQ6EvenTailReceivers.NativeGeometry.Detour.incoming j) ≠ none
    rw [hf]
    exact Option.some_ne_none _
  | guide =>
    obtain ⟨j, _, hc, hd, _⟩ := R5StarQ6EvenTailReceivers.guide_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (R5StarQ6EvenTailReceivers.NativeGeometry.Guide.input_face s b j)
  | fork =>
    obtain ⟨_, hc, hd, hf, _, _⟩ := R5StarQ6EvenTailReceivers.fork_source_spec s b i hi
    rw [hd, hf]
    exact Option.some_ne_none _

/-- Every source has its authentic, nonblank designated input. -/
theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hn : (cell s.state s.bit s.index.val).2
      (inDir s.state s.bit s.index.val) ≠ none := by
    rw [hk]
    exact segment_input_nonblank s.state s.bit X i hi
  rw [tileRaw, input, tile_face]
  cases hv : (cell s.state s.bit s.index.val).2 (inDir s.state s.bit s.index.val) with
  | none => exact (hn hv).elim
  | some l => rfl

/-- A nonblank source is retained in the cone's physical stock. -/
theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- The seed port is an odd HEAD LO3 label. Compare literal characters only. -/
theorem seed_port_chars : DRPString.portLabel.toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'] := by
  kernel_rfl

theorem seed_port_closed : Q6ESourceLabels.Closed DRPString.portLabel := by
  unfold Q6ESourceLabels.Closed
  rw [seed_port_chars]
  decide

/-- None of the finitely many grammar stems starts the odd seed port.
The decision is over fixed character lists, never over tiles or a stock. -/
theorem seed_port_not_stemmed : ¬ Q6ESourceLabels.Stemmed DRPString.portLabel := by
  unfold Q6ESourceLabels.Stemmed
  rw [seed_port_chars]
  decide

/-- A closed even-source label remains separate from every framed seed port. -/
theorem shaped_not_port (turn : Fin 4) (l : String) (h : Q6ESourceLabels.Shaped l) :
    ¬ R5SeedRootedNative.portP (FrozenFrames.label turn l) := by
  rintro ⟨k, hk⟩
  rw [R5StarOrientationResidueGate.port_eq] at hk
  have he := (P5TOwnStrings.label_eq_of_closed h.2 seed_port_closed hk).2
  exact seed_port_not_stemmed (he ▸ h.1)

/-- Every actual even-station face label is separate from the seed port. -/
theorem station_face_not_port (turn : Fin 4) (s : State) (b : Bool)
    (k : Nat) (hk : k < (route s b).length) (d : Direction 3) (l : String)
    (hf : FrozenFrames.tile turn (cell s b k).2 (turnJ turn d) = some l) :
    ¬ R5SeedRootedNative.portP l := by
  rw [tile_face] at hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact shaped_not_port turn g
    (Q6ESourceLabels.station_shaped _ (cell_mem s b k hk) d g hg)

theorem hinOK (s : Src) : ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz] at hl
  exact station_face_not_port s.turn s.state s.bit s.index.val s.index.isLt
    (inDir s.state s.bit s.index.val) l hl hport

/-- The only direct out-of-core receiver alternative in the nine segment laws.
It includes Q6ESTITCH and the retained even seal through their existing source type. -/
def ExternalChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s : R5StarOrientationEvenSplice.Src,
    R5StarOrientationEvenSplice.tileRaw s = u ∧
      e.opposite = R5StarOrientationEvenSplice.input s

/-- Input, another original even-core source, or the exact existing even-splice block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        ExternalChild u e

/-- Every station contains its first reader occurrence. -/
theorem zero_bound (s : State) (b : Bool) : 0 < (route s b).length := by
  have hi : 0 < (seg s b .reader).length := by
    rw [R5StarQ6EvenReaderReceivers.reader_length]
    decide
  simpa only [R5StarQ6EvenReaderReceivers.reader_start_index, Nat.add_zero]
    using segStart_le s b .reader 0 hi

/-- The FORK launch is the actual next-state, false-bit LU occurrence. -/
theorem fork_launch_cell (s : State) (b : Bool) :
    (cell (step s b).2 false 0).2 = R5StarQ6EvenTailReceivers.Fork.nextTile s b := by
  have h := Q6StructuralEvenReaderGeometry.reader_current (step s b).2 false
    Q6StructuralReaderSchedule.Edge.lu
  exact congrArg Prod.snd h

/-- The nine checked receivers supply a closed clause at every segment ordinal. -/
theorem segment_case (turn : Fin 4) (s : State) (b : Bool) (X : Seg)
    (i : Nat) (hi : i < (seg s b X).length) : Case (ofSegment turn s b X i hi) := by
  intro u e hu hp
  cases X with
  | reader =>
      rcases R5StarQ6EvenReaderReceivers.reader_positive_contact
        turn s b i hi u e hu hp with hin | ⟨c, _, ht, hd⟩
      · exact Or.inl hin
      · have hic : i < (seg s c .reader).length := by
          simpa only [R5StarQ6EvenReaderReceivers.reader_length] using hi
        exact Or.inr (Or.inl
          ⟨⟨turn, s, c, ⟨segStart s c .reader + i + 1,
            R5StarQ6EvenReaderReceivers.reader_next_bound s c i hic⟩⟩, ht.symm, hd⟩)
  | store =>
      rcases R5StarQ6EvenStoreReceivers.store_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .store + i + 1,
            R5StarQ6EvenStoreReceivers.store_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | double =>
      rcases R5StarQ6EvenDoubleReturnReceivers.double_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .double + i + 1,
            R5StarQ6EvenDoubleReturnReceivers.double_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | ret =>
      rcases R5StarQ6EvenDoubleReturnReceivers.return_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .ret + i + 1,
            R5StarQ6EvenDoubleReturnReceivers.return_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | lo =>
      rcases R5StarQ6EvenLoMarkerReceivers.lo_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .lo + i + 1,
            R5StarQ6EvenLoMarkerReceivers.lo_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | marker =>
      rcases R5StarQ6EvenLoMarkerReceivers.marker_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .marker + i + 1,
            R5StarQ6EvenLoMarkerReceivers.marker_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | detour =>
      rcases R5StarQ6EvenTailReceivers.detour_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .detour + i + 1,
            R5StarQ6EvenTailReceivers.detour_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | guide =>
      rcases R5StarQ6EvenTailReceivers.guide_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .guide + i + 1,
            R5StarQ6EvenTailReceivers.guide_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | fork =>
      rcases R5StarQ6EvenTailReceivers.fork_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩ | ⟨_, hs⟩
      · exact Or.inl hin
      · refine Or.inr (Or.inl
          ⟨⟨turn, (step s b).2, false, ⟨0, zero_bound (step s b).2 false⟩⟩, ?_, hd⟩)
        change FrozenFrames.tile turn (cell (step s b).2 false 0).2 = u
        rw [fork_launch_cell]
        exact ht.symm
      · exact Or.inr (Or.inr hs)

/-- Unconditional full-block contact law. No caller-supplied segment laws. -/
theorem case (s : Src) : Case s := by
  intro u e hu hp
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hp' : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile s.turn (cell s.state s.bit (segStart s.state s.bit X + i)).2)
      u e := by
    simpa only [tileRaw, hk] using hp
  change e = turnJ s.turn (inDir s.state s.bit s.index.val) ∨
    (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ ExternalChild u e
  rw [hk]
  exact segment_case s.turn s.state s.bit X i hi u e hu hp'

/-- The existing even-HEAD LN0 child is an original reader source at index 1. -/
theorem ln0_src (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (h : u = R5StarEvenHeadInstalled.receiver turn ∧
      e.opposite = R5StarEvenHeadInstalled.receiverPred turn) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨i, hi, ht, hd⟩ :=
    R5StarQ6EvenReaderReceivers.head_ln0_child_is_reader_source turn false u e h
  exact ⟨ofSegment turn .head false .reader i hi, ht.symm, hd⟩

end Tile.Section4.Round3.R5StarOrientationQ6e

#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.segment_of_index
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.star_mem
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.segment_input_nonblank
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.hin
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.tile_val
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.seed_port_chars
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.seed_port_closed
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.seed_port_not_stemmed
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.shaped_not_port
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.station_face_not_port
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.zero_bound
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.fork_launch_cell
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.segment_case
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.case
#print axioms Tile.Section4.Round3.R5StarOrientationQ6e.ln0_src

#check @Tile.Section4.Round3.R5StarOrientationQ6e.Src
#check @Tile.Section4.Round3.R5StarOrientationQ6e.tileRaw
#check @Tile.Section4.Round3.R5StarOrientationQ6e.input
#check @Tile.Section4.Round3.R5StarOrientationQ6e.hin
#check @Tile.Section4.Round3.R5StarOrientationQ6e.hinOK
#check @Tile.Section4.Round3.R5StarOrientationQ6e.tile_mem
#check @Tile.Section4.Round3.R5StarOrientationQ6e.case
#check @Tile.Section4.Round3.R5StarOrientationQ6e.ln0_src
