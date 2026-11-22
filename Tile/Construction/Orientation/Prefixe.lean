/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenReaderReceivers
import Tile.Construction.Prefix.EvenStoreReceivers
import Tile.Construction.Prefix.EvenLoMarkerReceivers
import Tile.Construction.Prefix.EvenTailReceivers
import Tile.Construction.Prefix.EvenDoubleReturnReceivers
import Tile.Construction.Orientation.OrientationCertificate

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

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.EvenRoute
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)
open Tile.Construction.Family.OwnedFrame (turnJ tile_face)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

-- Prevent declaration elaboration from evaluating the station's entire source list.
-- `route` is an abbreviation of stationPiece; its target must also be guarded.
-- Explicit source equations and named rewrites below retain their original meaning.
attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

/-- All actual original source occurrences; no contact certificate is stored. -/
structure Src where
  turn : Fin 4
  state : State
  bit : Bool
  index : Fin (route state bit).length

/-- The full original physical tile at the occurrence, in its installed frame. -/
def tileRaw (s : Src) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile s.turn (cell s.state s.bit s.index.val).2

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
  Tile.Construction.Prefix.EvenReaderReceivers.station_cell_member_star
    s.turn s.state s.bit s.index.val s.index.isLt

private theorem spelled_nonblank {t : PhysicalTile 3 Label} {d : Direction 3}
    {l : Label} (hf : t d = some l) : spellTile t d ≠ none := by
  rw [spellTile_face, hf]
  exact Option.some_ne_none _

section Reader
open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)
open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute
open Tile.Construction.Prefix.EvenReaderReceivers

private theorem reader_receiver_input (s : State) (b : Bool) (k : Edge) :
    spellTile (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))
      (out b k).opposite ≠ none := by
  have hm : spellTile (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k)) ∈
      Tile.Construction.Prefix.EvenStation.family.fibre (out b k).opposite
        (some (evenSpell (readerQuery s b k))) := by
    rw [reader_query_fibre]
    exact Finset.mem_singleton_self _
  rw [(Tile.Construction.Family.Family.mem_fibre.mp hm).2]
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
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry
    (returnFirst returnFirst_position returnFirst_faces)
open Tile.Construction.Prefix.EvenDoubleReturnReceivers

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
    have hsite : (returnFirst s b).1 = Tile.Construction.Prefix.Station.returnSite s b := by
      rw [returnFirst_position]
      rfl
    have hf : (returnFirst s b).2 zm = some (.doubleOut false s b) := by
      change Tile.Construction.Prefix.Station.nativeReturnTile false s b (returnFirst s b).1 _ zm =
          _
      simp [Tile.Construction.Prefix.Station.nativeReturnTile, ht, hsite, xm, zm]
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
      Tile.Construction.Prefix.EvenStoreReceivers.store_source_spec s b i hi
    rw [hc, hd]
    exact spelled_nonblank (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.input_face s
        b r)
  | double =>
    have ht := Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_hasTail s b i hi
    have hb : i < 28 := by
      simpa only [Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_segment_length s b ht]
          using hi
    let j : Fin 28 := ⟨i, hb⟩
    change (cell s b (segStart s b .double + j.val)).2
      (inDir s b (segStart s b .double + j.val)) ≠ none
    rw [Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.source_spec s b ht j,
      Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.source_inDir s b ht j]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble.input_face s b j)
  | ret => exact return_input_nonblank s b i hi
  | lo =>
    obtain ⟨r, _, hc, hd, _, _⟩ := Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_source_spec s b
        i hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry.lo_input_face s b r)
  | marker =>
    obtain ⟨j, _, hc, hd, _, _⟩ := Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_source_spec
        s b i hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry.marker_input_face s b j)
  | detour =>
    obtain ⟨j, _, hc, hd, _, hf, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.detour_source_spec
        s b i hi
    rw [hc, hd]
    change Tile.Construction.Prefix.EvenStation.detourTile j
      (Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour.incoming j) ≠ none
    rw [hf]
    exact Option.some_ne_none _
  | guide =>
    obtain ⟨j, _, hc, hd, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.guide_source_spec s b i
        hi
    rw [hc, hd]
    exact spelled_nonblank
        (Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.input_face s b j)
  | fork =>
    obtain ⟨_, hc, hd, hf, _, _⟩ := Tile.Construction.Prefix.EvenTailReceivers.fork_source_spec s b
        i hi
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
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The seed port is an odd HEAD LO3 label. Compare literal characters only. -/
theorem seed_port_chars : Tile.Construction.Labels.DRPString.portLabel.toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'] := by
  kernel_rfl

theorem seed_port_closed : Tile.Construction.Prefix.EvenSourceLabels.Closed
    Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Prefix.EvenSourceLabels.Closed
  rw [seed_port_chars]
  decide

/-- None of the finitely many grammar stems starts the odd seed port.
The decision is over fixed character lists, never over tiles or a stock. -/
theorem seed_port_not_stemmed : ¬ Tile.Construction.Prefix.EvenSourceLabels.Stemmed
    Tile.Construction.Labels.DRPString.portLabel := by
  unfold Tile.Construction.Prefix.EvenSourceLabels.Stemmed
  rw [seed_port_chars]
  decide

/-- A closed even-source label remains separate from every framed seed port. -/
theorem shaped_not_port (turn : Fin 4) (l : String)
    (h : Tile.Construction.Prefix.EvenSourceLabels.Shaped l) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label turn l) := by
  rintro ⟨k, hk⟩
  rw [Tile.Construction.Orientation.ResidueGate.port_eq] at hk
  have he := (Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed h.2 seed_port_closed
      hk).2
  exact seed_port_not_stemmed (he ▸ h.1)

/-- Every actual even-station face label is separate from the seed port. -/
theorem station_face_not_port (turn : Fin 4) (s : State) (b : Bool)
    (k : Nat) (hk : k < (route s b).length) (d : Direction 3) (l : String)
    (hf : Tile.Construction.Frames.Frozen.tile turn (cell s b k).2 (turnJ turn d) = some l) :
    ¬ Tile.Construction.Seed.RootedNative.portP l := by
  rw [tile_face] at hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact shaped_not_port turn g
    (Tile.Construction.Prefix.EvenSourceLabels.station_shaped _ (cell_mem s b k hk) d g hg)

theorem hinOK (s : Src) : ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz] at hl
  exact station_face_not_port s.turn s.state s.bit s.index.val s.index.isLt
    (inDir s.state s.bit s.index.val) l hl hport

/-- The only direct out-of-core receiver alternative in the nine segment laws.
It includes Q6ESTITCH and the retained even seal through their existing source type. -/
def ExternalChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s : Tile.Construction.Orientation.EvenSplice.Src,
    Tile.Construction.Orientation.EvenSplice.tileRaw s = u ∧
      e.opposite = Tile.Construction.Orientation.EvenSplice.input s

/-- Input, another original even-core source, or the exact existing even-splice block. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        ExternalChild u e

/-- Every station contains its first reader occurrence. -/
theorem zero_bound (s : State) (b : Bool) : 0 < (route s b).length := by
  have hi : 0 < (seg s b .reader).length := by
    rw [Tile.Construction.Prefix.EvenReaderReceivers.reader_length]
    omega
  simpa only [Tile.Construction.Prefix.EvenReaderReceivers.reader_start_index, Nat.add_zero]
    using segStart_le s b .reader 0 hi

/-- The FORK launch is the actual next-state, false-bit LU occurrence. -/
theorem fork_launch_cell (s : State) (b : Bool) :
    (cell (step s b).2 false 0).2 = Tile.Construction.Prefix.EvenTailReceivers.Fork.nextTile s
        b := by
  have h := Tile.Construction.Prefix.EvenReaderGeometry.reader_current (step s b).2 false
    Tile.Construction.Prefix.ReaderSchedule.Edge.lu
  exact congrArg Prod.snd h

/-- The nine checked receivers supply a closed clause at every segment ordinal. -/
theorem segment_case (turn : Fin 4) (s : State) (b : Bool) (X : Seg)
    (i : Nat) (hi : i < (seg s b X).length) : Case (ofSegment turn s b X i hi) := by
  intro u e hu hp
  cases X with
  | reader =>
      rcases Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact
        turn s b i hi u e hu hp with hin | ⟨c, _, ht, hd⟩
      · exact Or.inl hin
      · have hic : i < (seg s c .reader).length := by
          simpa only [Tile.Construction.Prefix.EvenReaderReceivers.reader_length] using hi
        exact Or.inr (Or.inl
          ⟨⟨turn, s, c, ⟨segStart s c .reader + i + 1,
            Tile.Construction.Prefix.EvenReaderReceivers.reader_next_bound s c i hic⟩⟩, ht.symm,
                hd⟩)
  | store =>
      rcases Tile.Construction.Prefix.EvenStoreReceivers.store_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .store + i + 1,
            Tile.Construction.Prefix.EvenStoreReceivers.store_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | double =>
      rcases Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .double + i + 1,
            Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_next_bound s b i hi⟩⟩,
                ht.symm, hd⟩)
  | ret =>
      rcases Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .ret + i + 1,
            Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_next_bound s b i hi⟩⟩,
                ht.symm, hd⟩)
  | lo =>
      rcases Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .lo + i + 1,
            Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | marker =>
      rcases Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .marker + i + 1,
            Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_next_bound s b i hi⟩⟩, ht.symm,
                hd⟩)
  | detour =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.detour_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .detour + i + 1,
            Tile.Construction.Prefix.EvenTailReceivers.detour_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | guide =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.guide_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .guide + i + 1,
            Tile.Construction.Prefix.EvenTailReceivers.guide_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | fork =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.fork_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩ | ⟨_, hs⟩
      · exact Or.inl hin
      · refine Or.inr (Or.inl
          ⟨⟨turn, (step s b).2, false, ⟨0, zero_bound (step s b).2 false⟩⟩, ?_, hd⟩)
        change Tile.Construction.Frames.Frozen.tile turn (cell (step s b).2 false 0).2 = u
        rw [fork_launch_cell]
        exact ht.symm
      · exact Or.inr (Or.inr hs)

/-- Unconditional full-block contact law. No caller-supplied segment laws. -/
theorem case (s : Src) : Case s := by
  intro u e hu hp
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hp' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile s.turn (cell s.state s.bit
          (segStart s.state s.bit X + i)).2)
      u e := by
    simpa only [tileRaw, hk] using hp
  change e = turnJ s.turn (inDir s.state s.bit s.index.val) ∨
    (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ ExternalChild u e
  rw [hk]
  exact segment_case s.turn s.state s.bit X i hi u e hu hp'

/-- The existing even-HEAD LN0 child is an original reader source at index 1. -/
theorem ln0_src (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (h : u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
      e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨i, hi, ht, hd⟩ :=
    Tile.Construction.Prefix.EvenReaderReceivers.head_ln0_child_is_reader_source turn false u e h
  exact ⟨ofSegment turn .head false .reader i hi, ht.symm, hd⟩

end Tile.Construction.Orientation.Prefixe

#print axioms Tile.Construction.Orientation.Prefixe.segment_of_index
#print axioms Tile.Construction.Orientation.Prefixe.star_mem
#print axioms Tile.Construction.Orientation.Prefixe.segment_input_nonblank
#print axioms Tile.Construction.Orientation.Prefixe.hin
#print axioms Tile.Construction.Orientation.Prefixe.tile_mem
#print axioms Tile.Construction.Orientation.Prefixe.seed_port_chars
#print axioms Tile.Construction.Orientation.Prefixe.seed_port_closed
#print axioms Tile.Construction.Orientation.Prefixe.seed_port_not_stemmed
#print axioms Tile.Construction.Orientation.Prefixe.shaped_not_port
#print axioms Tile.Construction.Orientation.Prefixe.station_face_not_port
#print axioms Tile.Construction.Orientation.Prefixe.hinOK
#print axioms Tile.Construction.Orientation.Prefixe.zero_bound
#print axioms Tile.Construction.Orientation.Prefixe.fork_launch_cell
#print axioms Tile.Construction.Orientation.Prefixe.segment_case
#print axioms Tile.Construction.Orientation.Prefixe.case
#print axioms Tile.Construction.Orientation.Prefixe.ln0_src

#check @Tile.Construction.Orientation.Prefixe.Src
#check @Tile.Construction.Orientation.Prefixe.tileRaw
#check @Tile.Construction.Orientation.Prefixe.input
#check @Tile.Construction.Orientation.Prefixe.hin
#check @Tile.Construction.Orientation.Prefixe.hinOK
#check @Tile.Construction.Orientation.Prefixe.tile_mem
#check @Tile.Construction.Orientation.Prefixe.case
#check @Tile.Construction.Orientation.Prefixe.ln0_src
