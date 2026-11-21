/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreReceivers

@[expose] public section


/-! Exclusions for the native store-entry fibre. Only source store start
roles receive SA on xp; the reader exposes its SA port on xm instead. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.StoreEntryExclusion
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StoreReceivers

private theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (.sa p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (.sa p s b)) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

private theorem noSA_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoSA (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> simp

private theorem noSA_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoSA (changedReturnTile p s b i) := by
  intro e q st bit
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noSA_returnTile p s b i e q st bit

private theorem noSA_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoSA t) :
    NoSA (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit

private theorem noSA_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoSA x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q st bit <;> simp

private theorem noSA_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoSA x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSA_tile2 <;> intro q st bit <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the store-entry SA port label on every face. -/
theorem noSA_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSA_changedReturnTile p s b i
    · apply noSA_tile2 <;> intro q st bit <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSA_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude store-entry SA port on every face. -/
theorem noSA_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSA_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoSA t := by
      cases p
      · exact noSA_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noSA_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noSA_changedLoTile p s b q t ht


theorem noSA_forkTile (p : Parity) (s : State) (b : Bool) :
    NoSA (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noSA (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoSA (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.sa q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.sa q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.sa q st bit))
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
              none i (.north (.sa q st bit)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.sa q st bit)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noSA (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoSA x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader SA is an outgoing xm port, never an xp receiving port. -/
theorem reader_noSA_xp (q p : Parity) (u s : State) (c b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece q u c) :
    x.2 xp ≠ some (.north (.sa p s b)) := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  cases r <;> cases c <;> simp [readerTile,xp,xm,yp,ym,zp,zm]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noSA (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoSA x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [excursionTile]
  split_ifs <;> simp

#print axioms noSA_nativeReturnPiece
#print axioms roleTile_noSA
#print axioms reader_noSA_xp
end Tile.Construction.Passes.Fan.StoreEntryExclusion
