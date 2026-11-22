/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionReceivers

@[expose] public section


/-! The excursion entrance has no non-excursion receiver on zp.
The store patch exposes this port only on zm; the return patch uses exit.
These exclusions serve the store-to-excursion edge of the station route. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station

def NoExcEntrance (t : PhysicalTile 3 Label) : Prop :=
  ∀ (q : Parity) (st : State) (bit : Bool), t zp ≠ some (.excursion q st bit .entrance)

private theorem noExcEntrance_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit, g₁ ≠ .excursion q st bit .entrance)
        (h₂ : ∀ q st bit, g₂ ≠ .excursion q st bit .entrance) :
    NoExcEntrance (tile2 d₁ g₁ d₂ g₂) := by
  intro q st bit
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit (Option.some.inj h)
  · exact fun h => h₂ q st bit (Option.some.inj h)
  · simp

theorem noExcEntrance_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExcEntrance (readerTile p s b r) := by
  intro q st bit
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExcEntrance_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExcEntrance x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExcEntrance_readerTile p s b r

private theorem noExcEntrance_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExcEntrance (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExcEntrance_tile2
  · intro q st bit; simp
  · intro q st bit; simp

private theorem noExcEntrance_startTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (startTile p s b) := by
  cases p <;> exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (startSecondTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (bridgeStartTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (northCornerTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExcEntrance (northRunTile p s b i) := by
  exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExcEntrance x.2 := by
  cases p
  · simp [rawStorePiece, noExcEntrance_startTile, noExcEntrance_bridgeStartTile,
      noExcEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEntrance_northRunTile false s b i
    · exact noExcEntrance_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExcEntrance_startTile, noExcEntrance_startSecondTile,
      noExcEntrance_bridgeStartTile, noExcEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEntrance_northRunTile true s b i
    · exact noExcEntrance_oddTerminal true s b (a, t) h

private theorem noExcEntrance_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEntrance (returnTile p s b i) := by
  intro q st bit
  simp only [returnTile]
  split_ifs <;> simp

private theorem noExcEntrance_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEntrance t) :
    NoExcEntrance (changedStoreTile p s b q t) := by
  intro r st bit
  simp only [changedStoreTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact ht r st bit

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion entrance on its zp receiving face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExcEntrance_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExcEntrance t := noExcEntrance_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEntrance_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExcEntrance_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExcEntrance_changedStoreTile p s b q t ht

private theorem noExcEntrance_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEntrance (changedReturnTile p s b i) := by
  intro q st bit
  simp only [changedReturnTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact noExcEntrance_returnTile p s b i q st bit

private theorem noExcEntrance_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEntrance t) :
    NoExcEntrance (changedLoTile p s b q t) := by
  intro r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact ht r st bit

private theorem noExcEntrance_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

private theorem noExcEntrance_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExcEntrance_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the excursion entrance on its zp receiving face. -/
theorem noExcEntrance_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEntrance_changedReturnTile p s b i
    · exact noExcEntrance_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExcEntrance_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude excursion entrance on zp. -/
theorem noExcEntrance_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noExcEntrance_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoExcEntrance t := by
      cases p
      · exact noExcEntrance_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noExcEntrance_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noExcEntrance_changedLoTile p s b q t ht


theorem noExcEntrance_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (forkTile p s b) := by
  intro q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExcEntrance (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExcEntrance (roleTile p r) := by
  intro q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.excursion q st bit .entrance) (by simp)
        (by intro j; simp) (by intro d l h; cases h) zp
      cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
      | none => simpa [roleTile, headTile, hbay] using hbase
      | some bay => simp [roleTile, headTile, hbay]
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExcEntrance (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExcEntrance x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st bit
  simp only [guideTile]
  split_ifs <;> simp

#print axioms noExcEntrance_nativeStorePiece
#print axioms noExcEntrance_nativeReturnPiece
#print axioms roleTile_noExcEntrance
end Tile.Construction.Passes.Fan.ExcursionEntranceExclusion
