/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.TerminalSecondReceivers

@[expose] public section


/-! Non-store constructors exclude the second evenJog and oddRepair ports.
These exclusions feed only the second parity-specific terminal interior edges. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalSecondExclusion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.TerminalSecondReceivers

private theorem noSecond_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoSecond (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

private theorem noSecond_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoSecond (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> cases q <;> simp [port]

private theorem noSecond_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoSecond (changedReturnTile p s b i) := by
  intro e q st bit
  simp only [changedReturnTile]
  split_ifs <;> first | exact noSecond_returnTile p s b i e q st bit | (cases q <;> simp [port])

private theorem noSecond_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoSecond t) :
    NoSecond (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit | (cases r <;> simp [port])

private theorem noSecond_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoSecond x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]

private theorem noSecond_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoSecond x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the second terminal port label on every face. -/
theorem noSecond_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoSecond x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSecond_changedReturnTile p s b i
    · apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSecond_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude second terminal port on every face. -/
theorem noSecond_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoSecond x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSecond_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoSecond t := by
      cases p
      · exact noSecond_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noSecond_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noSecond_changedLoTile p s b q t ht


theorem noSecond_forkTile (p : Parity) (s : State) (b : Bool) :
    NoSecond (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noSecond (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoSecond (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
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
              none i (.north (port q st bit)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noSecond (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoSecond x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels exclude both second interior terminal ports on all faces. -/
theorem reader_noSecond (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoSecond x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  cases r <;> simp only [readerTile] <;> split_ifs <;> cases q <;> simp [port]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noSecond (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoSecond x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [excursionTile]
  split_ifs <;> simp

#print axioms noSecond_nativeReturnPiece
#print axioms roleTile_noSecond
#print axioms reader_noSecond
end Tile.Construction.Passes.Fan.TerminalSecondExclusion
