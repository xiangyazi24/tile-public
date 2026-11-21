/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReaderRoute

@[expose] public section


/-! Native stores and returns do not expose any of the seven reader-internal
ports.  This separates local reader decoding from joint-stock exclusion. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReaderExclusion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.ReaderRoute
open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station

/-- No face carries a selected internal reader port, at any control. -/
def NoReader (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Edge),
    t e ≠ some (.north (port q st bit k))

private theorem noReader_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, g₁ ≠ .north (port q st bit k))
    (h₂ : ∀ q st bit k, g₂ ≠ .north (port q st bit k)) :
    NoReader (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k (Option.some.inj h)
  · exact fun h => h₂ q st bit k (Option.some.inj h)
  · simp

private theorem noReader_startTile (p : Parity) (s : State) (b : Bool) :
    NoReader (startTile p s b) := by
  cases p <;> apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoReader (startSecondTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoReader (bridgeStartTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoReader (northCornerTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoReader (northRunTile p s b i) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoReader x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoReader x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReader x.2 := by
  cases p
  · simp [rawStorePiece, noReader_startTile, noReader_bridgeStartTile,
      noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile false s b i
    · exact noReader_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noReader_startTile, noReader_startSecondTile,
      noReader_bridgeStartTile, noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile true s b i
    · exact noReader_oddTerminal true s b (a, t) h

private theorem noReader_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoReader (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> cases k <;> simp [port]

private theorem noReader_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReader t) :
    NoReader (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> first | exact ht e r st bit k | (cases k <;> simp [port])

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the reader internal-edge label on every face. This
feeds the station part of the joint reader receiver classification. -/
theorem noReader_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReader t := noReader_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]
    · simpa only [hbridge] using noReader_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReader_changedStoreTile p s b q t ht

private theorem noReader_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoReader (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> first | exact noReader_returnTile p s b i e q st bit k | (cases k <;> simp [port])

private theorem noReader_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReader t) :
    NoReader (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit k | (cases k <;> simp [port])

private theorem noReader_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoReader x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

private theorem noReader_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoReader x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the reader internal-edge label on every face. -/
theorem noReader_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noReader_changedReturnTile p s b i
    · apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noReader_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude reader internal-edge on every face. -/
theorem noReader_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noReader_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoReader t := by
      cases p
      · exact noReader_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noReader_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noReader_changedLoTile p s b q t ht


theorem noReader_forkTile (p : Parity) (s : State) (b : Bool) :
    NoReader (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases k <;> simp_all [port]


open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noReader (p : Parity) (r : Role) :
    NoReader (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      simp only [roleTile, headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
              (.route p .upperStart) (fun j => .route p (.headEdge j))
              none i (.north (port q st bit k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Excursion labels form their own constructor namespace. -/
theorem excursion_noReader (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoReader x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

/-- Guide labels form their own constructor namespace. -/
theorem guide_noReader (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoReader x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

#print axioms noReader_nativeStorePiece
#print axioms noReader_nativeReturnPiece
#print axioms noReader_forkTile
#print axioms roleTile_noReader
#print axioms excursion_noReader
#print axioms guide_noReader
end Tile.Construction.Passes.Fan.ReaderExclusion
