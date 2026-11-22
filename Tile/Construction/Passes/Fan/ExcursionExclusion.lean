/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionReceivers

@[expose] public section


/-! An internal excursion edge is absent from every other FAN constructor.
Store and return patches may expose its entrance and exit, respectively;
those ports are distinct from the private indexed edges. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station

def NoExcEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Nat), t e ≠
      some (.excursion q st bit (.edge k))

private theorem noExcEdge_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, g₁ ≠ .excursion q st bit (.edge k))
        (h₂ : ∀ q st bit k, g₂ ≠ .excursion q st bit (.edge k)) :
    NoExcEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k (Option.some.inj h)
  · exact fun h => h₂ q st bit k (Option.some.inj h)
  · simp

theorem noExcEdge_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExcEdge (readerTile p s b r) := by
  intro e q st bit k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExcEdge_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExcEdge x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExcEdge_readerTile p s b r

private theorem noExcEdge_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExcEdge (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExcEdge_tile2
  · intro q st bit k; simp
  · intro q st bit k; simp

private theorem noExcEdge_startTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (startTile p s b) := by
  cases p <;> exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (startSecondTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (bridgeStartTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (northCornerTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExcEdge (northRunTile p s b i) := by
  exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExcEdge x.2 := by
  cases p
  · simp [rawStorePiece, noExcEdge_startTile, noExcEdge_bridgeStartTile,
      noExcEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEdge_northRunTile false s b i
    · exact noExcEdge_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExcEdge_startTile, noExcEdge_startSecondTile,
      noExcEdge_bridgeStartTile, noExcEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEdge_northRunTile true s b i
    · exact noExcEdge_oddTerminal true s b (a, t) h

private theorem noExcEdge_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEdge (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> simp

private theorem noExcEdge_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEdge t) :
    NoExcEdge (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion internal-edge label on every face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExcEdge_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExcEdge t := noExcEdge_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEdge_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExcEdge_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExcEdge_changedStoreTile p s b q t ht

private theorem noExcEdge_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEdge (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noExcEdge_returnTile p s b i e q st bit k

private theorem noExcEdge_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEdge t) :
    NoExcEdge (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k

private theorem noExcEdge_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

private theorem noExcEdge_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExcEdge_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the excursion internal-edge label on every face. -/
theorem noExcEdge_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEdge_changedReturnTile p s b i
    · exact noExcEdge_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExcEdge_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude excursion internal-edge on every face. -/
theorem noExcEdge_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noExcEdge_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoExcEdge t := by
      cases p
      · exact noExcEdge_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noExcEdge_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noExcEdge_changedLoTile p s b q t ht


theorem noExcEdge_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExcEdge (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExcEdge (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit (.edge k))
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
              none i (.excursion q st bit (.edge k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.excursion q st bit (.edge k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExcEdge (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExcEdge x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

#print axioms noExcEdge_nativeStorePiece
#print axioms noExcEdge_nativeReturnPiece
#print axioms roleTile_noExcEdge
end Tile.Construction.Passes.Fan.ExcursionExclusion
