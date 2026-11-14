/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralExcursionReceivers

@[expose] public section


/-! Only native Lo rows receive Lo labels on xm. Other station components
and release-route constructors are excluded by source face and label cases.
The return path itself is excluded separately using its final xp output. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReturnLoExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation

def NoLoXm (t : PhysicalTile 3 Label) : Prop :=
  ∀ (q : Parity) (st : State) (k : Nat), t xm ≠ some (.north (.lo q st k))

private theorem noLoXm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st k, g₁ ≠ .north (.lo q st k)) (h₂ : ∀ q st k, g₂ ≠ .north (.lo q st k)) :
    NoLoXm (tile2 d₁ g₁ d₂ g₂) := by
  intro q st k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st k (Option.some.inj h)
  · exact fun h => h₂ q st k (Option.some.inj h)
  · simp

theorem noLoXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoLoXm (readerTile p s b r) := by
  intro q st k
  cases b <;> cases r <;> simp [readerTile,xm,xp,ym,yp,zp,zm]


theorem noLoXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoLoXm x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noLoXm_readerTile p s b r

private theorem noLoXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (startTile p s b) := by
  intro q st k
  cases p <;> simp [startTile,tile2,xm,xp,ym,yp,zp,zm]


private theorem noLoXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (startSecondTile p s b) := by
  intro q st k
  simp [startSecondTile,tile2,xm,xp,ym,yp,zp,zm]


private theorem noLoXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (bridgeStartTile p s b) := by
  intro q st k
  simp [bridgeStartTile,tile2,xm,xp,ym,yp,zp,zm]


private theorem noLoXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (northCornerTile p s b) := by
  intro q st k
  simp [northCornerTile,tile2,xm,xp,ym,yp,zp,zm]


private theorem noLoXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLoXm (northRunTile p s b i) := by
  intro q st k
  simp [northRunTile,tile2,xm,xp,ym,yp,zp,zm]


private theorem noLoXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLoXm x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro q st k; simp [tile2,xm,xp,ym,yp,zp,zm]

private theorem noLoXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLoXm x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro q st k; simp [tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLoXm x.2 := by
  cases p
  · simp [rawStorePiece, noLoXm_startTile, noLoXm_bridgeStartTile,
      noLoXm_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoXm_northRunTile false s b i
    · exact noLoXm_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noLoXm_startTile, noLoXm_startSecondTile,
      noLoXm_bridgeStartTile, noLoXm_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoXm_northRunTile true s b i
    · exact noLoXm_oddTerminal true s b (a, t) h

private theorem noLoXm_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLoXm t) :
    NoLoXm (changedStoreTile p s b q t) := by
  intro r st k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st k

/-- Native store rows and their bridge have no Lo receiver on xm. -/
theorem noLoXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLoXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLoXm t := noLoXm_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro q st k; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noLoXm_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLoXm_changedStoreTile p s b q t ht

theorem noLoXm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (forkTile p s b) := by
  intro q st k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Section4.U4.FanStructuralRoute Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers

theorem roleTile_noLoXm (p : Parity) (r : Tile.Section4.U4.FanStructuralRouteRoles.Role) :
    NoLoXm (roleTile p r) := by
  intro q st k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.lo q st k)) (by simp)
        (by intro j; simp) (by intro d l h; cases h) xm
      by_cases he : xm = zp
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | none => simpa [roleTile,headTile,he,hbay] using hbase
        | some bay => simp [roleTile,headTile,he,hbay]
      · simpa [roleTile,headTile,he] using hbase
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all


/-- Guide faces use a disjoint label constructor. -/
theorem guide_noLoXm (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoLoXm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st k
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noLoXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoLoXm x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro q st k
  simp only [excursionTile]
  split_ifs <;> simp

#print axioms noLoXm_nativeStorePiece
#print axioms noLoXm_rawStorePiece
#print axioms roleTile_noLoXm
end Tile.Section4.U4.FanStructuralReturnLoExclusion
