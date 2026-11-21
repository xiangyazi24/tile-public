/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseExclusion

@[expose] public section


/-! The station stock never carries a FAN head-to-gate label. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NoGateWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station

def NoGateWire (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (w : Bay), t e ≠ some (.gateWire q w)

private theorem noGateWire_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .gateWire q w) (h₂ : ∀ q w, g₂ ≠ .gateWire q w) :
    NoGateWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noGateWire_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoGateWire (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noGateWire_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoGateWire (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noGateWire_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGateWire (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noGateWire_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoGateWire x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noGateWire_readerTile p s b r

theorem noGateWire_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoGateWire x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGateWire_guideTile p s i

theorem noGateWire_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoGateWire x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGateWire_excursionTile p s b i


private theorem noGateWire_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoGateWire (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noGateWire_tile2
  · intro q w; simp
  · intro q w; simp

private theorem noGateWire_startTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (startTile p s b) := by
  cases p <;> exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (startSecondTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (bridgeStartTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (northCornerTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGateWire (northRunTile p s b i) := by
  exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGateWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGateWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGateWire x.2 := by
  cases p
  · simp [rawStorePiece, noGateWire_startTile, noGateWire_bridgeStartTile,
      noGateWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGateWire_northRunTile false s b i
    · exact noGateWire_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noGateWire_startTile, noGateWire_startSecondTile,
      noGateWire_bridgeStartTile, noGateWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGateWire_northRunTile true s b i
    · exact noGateWire_oddTerminal true s b (a, t) h

private theorem noGateWire_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGateWire (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

private theorem noGateWire_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGateWire t) :
    NoGateWire (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noGateWire_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGateWire t := noGateWire_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGateWire_north_tile2 _ _ _ _
    · simpa only [hbridge] using noGateWire_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGateWire_changedStoreTile p s b q t ht

private theorem noGateWire_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoGateWire (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noGateWire_returnTile p s b i e q w

private theorem noGateWire_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGateWire t) :
    NoGateWire (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

private theorem noGateWire_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGateWire x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

private theorem noGateWire_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGateWire x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noGateWire_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noGateWire_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGateWire_changedReturnTile p s b i
    · exact noGateWire_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGateWire_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noGateWire_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGateWire_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoGateWire t := by
      cases p
      · exact noGateWire_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noGateWire_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noGateWire_changedLoTile p s b q t ht


theorem noGateWire_forkTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noGateWire_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoGateWire x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noGateWire_readerPiece p s b x hreader
  · exact noGateWire_nativeStorePiece p s b x hstore
  · exact noGateWire_excursionPiece p s b x hexcursion
  · exact noGateWire_nativeReturnPiece p s b x hreturn

theorem noGateWire_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoGateWire x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noGateWire_nativeStationPiece p s b x hnative
  · exact noGateWire_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noGateWire_forkTile p s b

theorem stationFamily_noGateWire (e : Direction 3) (q : Parity) (w : Bay)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.gateWire q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noGateWire_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w


#print axioms stationFamily_noGateWire

end Tile.Construction.Passes.Fan.NoGateWire
