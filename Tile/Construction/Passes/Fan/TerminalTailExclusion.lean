/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.TerminalTailReceivers

@[expose] public section


/-! Non-store constructors exclude the remaining evenDrop and oddRepair ports.
These exclusions are required by the native-store route consumer. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalTailExclusion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.TerminalTailReceivers

private theorem noTail_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b k, g₁ ≠ .north (port p s b k))
    (h₂ : ∀ p s b k, g₂ ≠ .north (port p s b k)) :
    NoTail (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b k (Option.some.inj h)
  · exact fun h => h₂ p s b k (Option.some.inj h)
  · simp

private theorem noTail_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoTail (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> cases q <;> simp [port]

private theorem noTail_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoTail (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> first | exact noTail_returnTile p s b i e q st bit k | (cases q <;> simp [port])

private theorem noTail_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoTail t) :
    NoTail (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit k | (cases r <;> simp [port])

private theorem noTail_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoTail x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]

private theorem noTail_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoTail x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the terminal suffix port label on every face. -/
theorem noTail_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoTail x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noTail_changedReturnTile p s b i
    · apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noTail_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude terminal suffix port on every face. -/
theorem noTail_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoTail x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noTail_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoTail t := by
      cases p
      · exact noTail_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noTail_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noTail_changedLoTile p s b q t ht


theorem noTail_forkTile (p : Parity) (s : State) (b : Bool) :
    NoTail (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noTail (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoTail (roleTile p r) := by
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


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noTail (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoTail x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels exclude both remaining terminal suffix ports on all faces. -/
theorem reader_noTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoTail x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  cases r <;> simp only [readerTile] <;> split_ifs <;> cases q <;> simp [port]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoTail x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

#print axioms noTail_nativeReturnPiece
#print axioms roleTile_noTail
#print axioms reader_noTail
end Tile.Construction.Passes.Fan.TerminalTailExclusion
