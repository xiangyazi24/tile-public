/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreBridgeReceivers

@[expose] public section


/-! Non-store constructors exclude the private full-transition bridge-zero
ports. This supplies the FAN-local last-run-to-bridge fibre. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreBridgeExclusion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StoreBridgeReceivers

private theorem noBridgeZero_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 false))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 false)) :
    NoBridgeZero (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

private theorem noBridgeZero_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeZero (returnTile p s b i) := by
  intro e tr
  simp only [returnTile]
  split_ifs <;> simp

private theorem noBridgeZero_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeZero (changedReturnTile p s b i) := by
  intro e tr
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noBridgeZero_returnTile p s b i e tr

private theorem noBridgeZero_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeZero t) :
    NoBridgeZero (changedLoTile p s b q t) := by
  intro e tr
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e tr

private theorem noBridgeZero_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

private theorem noBridgeZero_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noBridgeZero_tile2 <;> intro tr <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the bridge-zero incoming port label on every face. -/
theorem noBridgeZero_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noBridgeZero_changedReturnTile p s b i
    · apply noBridgeZero_tile2 <;> intro tr <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noBridgeZero_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude bridge-zero incoming port on every face. -/
theorem noBridgeZero_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noBridgeZero_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoBridgeZero t := by
      cases p
      · exact noBridgeZero_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noBridgeZero_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noBridgeZero_changedLoTile p s b q t ht


theorem noBridgeZero_forkTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (forkTile p s b) := by
  intro e tr
  simp only [forkTile]
  split_ifs <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noBridgeZero (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoBridgeZero (roleTile p r) := by
  intro e tr
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.bridge tr 0 false))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 false))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 false))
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
              none i (.north (.bridge tr 0 false)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.bridge tr 0 false)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noBridgeZero (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoBridgeZero x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels do not carry full-transition bridge-zero incoming port. -/
theorem reader_noBridgeZero (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoBridgeZero x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  cases r <;> simp only [readerTile] <;> split_ifs <;> simp

/-- Excursion ports use their own label constructor. -/
theorem excursion_noBridgeZero (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoBridgeZero x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [excursionTile]
  split_ifs <;> simp

#print axioms noBridgeZero_nativeReturnPiece
#print axioms roleTile_noBridgeZero
#print axioms reader_noBridgeZero
end Tile.Construction.Passes.Fan.StoreBridgeExclusion
