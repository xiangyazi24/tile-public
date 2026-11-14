/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralExcursionReceivers

@[expose] public section


/-! Return bridge ports with index one are disjoint from every non-return
station component. The native store uses bridge index zero; Lo, guide,
excursion and route components use other source label constructors. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReturnBridgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation

def NoBridgeOne (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Bool), t e ≠ some (.north (.bridge (transition q st bit) 1 k))

private theorem noBridgeOne_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, g₁ ≠ .north (.bridge (transition q st bit) 1 k)) (h₂ : ∀ q st bit k, g₂ ≠ .north (.bridge (transition q st bit) 1 k)) :
    NoBridgeOne (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k (Option.some.inj h)
  · exact fun h => h₂ q st bit k (Option.some.inj h)
  · simp

theorem noBridgeOne_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoBridgeOne (readerTile p s b r) := by
  intro e q st bit k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noBridgeOne_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoBridgeOne x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noBridgeOne_readerTile p s b r

private theorem noBridgeOne_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (startTile p s b) := by
  cases p <;> intro e q st bit k
  all_goals simp only [startTile,Bool.false_eq_true,↓reduceIte,tile2]
  all_goals split_ifs <;> simp_all

private theorem noBridgeOne_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (startSecondTile p s b) := by
  intro e q st bit k; simp only [startSecondTile,tile2]; split_ifs <;> simp_all

private theorem noBridgeOne_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (bridgeStartTile p s b) := by
  intro e q st bit k; simp only [bridgeStartTile,tile2]; split_ifs <;> simp_all

private theorem noBridgeOne_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (northCornerTile p s b) := by
  intro e q st bit k; simp only [northCornerTile,tile2]; split_ifs <;> simp_all

private theorem noBridgeOne_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeOne (northRunTile p s b i) := by
  intro e q st bit k; simp only [northRunTile,tile2]; split_ifs <;> simp_all

private theorem noBridgeOne_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

private theorem noBridgeOne_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noBridgeOne_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeOne x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeOne_startTile, noBridgeOne_bridgeStartTile,
      noBridgeOne_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeOne_northRunTile false s b i
    · exact noBridgeOne_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeOne_startTile, noBridgeOne_startSecondTile,
      noBridgeOne_bridgeStartTile, noBridgeOne_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeOne_northRunTile true s b i
    · exact noBridgeOne_oddTerminal true s b (a, t) h

private theorem noBridgeOne_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeOne t) :
    NoBridgeOne (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k

/-- Native store rows and their index-zero bridge cannot receive a return bridge port. -/
theorem noBridgeOne_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoBridgeOne t := noBridgeOne_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro e q st bit k; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noBridgeOne_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noBridgeOne_changedStoreTile p s b q t ht

private theorem noBridgeOne_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeOne t) :
    NoBridgeOne (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k

private theorem noBridgeOne_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

private theorem noBridgeOne_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  intro e q st bit k; simp only [storeBridge,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_forkTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Section4.U4.FanStructuralRoute Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers

theorem roleTile_noBridgeOne (p : Parity) (r : Tile.Section4.U4.FanStructuralRouteRoles.Role) :
    NoBridgeOne (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.bridge (transition q st bit) 1 k)) (by simp)
        (by intro j; simp) (by intro d l h; cases h) e
      by_cases he : e = zp
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | none => simpa [roleTile,headTile,he,hbay] using hbase
        | some bay => simp [roleTile,headTile,he,hbay]
      · simpa [roleTile,headTile,he] using hbase
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noBridgeOne (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoBridgeOne x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noBridgeOne_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoBridgeOne x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

/-- The native Lo tail carries only Lo and guide labels. -/
theorem noBridgeOne_nativeLoTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t))) : NoBridgeOne x.2 := by
  obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp hx
  apply noBridgeOne_changedLoTile
  cases p
  · exact noBridgeOne_evenLoTail false s b (q,t) (by simpa using hr)
  · exact noBridgeOne_oddLoTail true s b (q,t) (by simpa using hr)

#print axioms noBridgeOne_nativeLoTail
#print axioms noBridgeOne_nativeStorePiece
#print axioms noBridgeOne_rawStorePiece
#print axioms roleTile_noBridgeOne
end Tile.Section4.U4.FanStructuralReturnBridgeExclusion
