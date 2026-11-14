/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralExcursionReceivers

@[expose] public section


/-! Positive returnPath indices are private to native return-path rows.
The raw store has only returnPath zero at its end; the native patch removes
that face. These exclusions feed the canonical native-return receiver fibre. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReturnExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation

def NoReturnPath (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity) (st : State) (bit : Bool) (k : Nat), 0 < k → t e ≠ some (.north (.returnPath (transition q st bit) k))

private theorem noReturnPath_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, 0 < k → g₁ ≠ .north (.returnPath (transition q st bit) k)) (h₂ : ∀ q st bit k, 0 < k → g₂ ≠ .north (.returnPath (transition q st bit) k)) :
    NoReturnPath (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k hk
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k hk (Option.some.inj h)
  · exact fun h => h₂ q st bit k hk (Option.some.inj h)
  · simp

theorem noReturnPath_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoReturnPath (readerTile p s b r) := by
  intro e q st bit k hk
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noReturnPath_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoReturnPath x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noReturnPath_readerTile p s b r

private theorem noReturnPath_startTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (startTile p s b) := by
  cases p <;> intro e q st bit k hk
  all_goals simp only [startTile,Bool.false_eq_true,↓reduceIte,tile2]
  all_goals split_ifs <;> simp_all

private theorem noReturnPath_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (startSecondTile p s b) := by
  intro e q st bit k hk; simp only [startSecondTile,tile2]; split_ifs <;> simp_all

private theorem noReturnPath_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (bridgeStartTile p s b) := by
  intro e q st bit k hk; simp only [bridgeStartTile,tile2]; split_ifs <;> simp_all

private theorem noReturnPath_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (northCornerTile p s b) := by
  intro e q st bit k hk; simp only [northCornerTile,tile2]; split_ifs <;> simp_all

private theorem noReturnPath_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoReturnPath (northRunTile p s b i) := by
  intro e q st bit k hk; simp only [northRunTile,tile2]; split_ifs <;> simp_all

private theorem noReturnPath_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

private theorem noReturnPath_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noReturnPath_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReturnPath x.2 := by
  cases p
  · simp [rawStorePiece, noReturnPath_startTile, noReturnPath_bridgeStartTile,
      noReturnPath_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReturnPath_northRunTile false s b i
    · exact noReturnPath_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noReturnPath_startTile, noReturnPath_startSecondTile,
      noReturnPath_bridgeStartTile, noReturnPath_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReturnPath_northRunTile true s b i
    · exact noReturnPath_oddTerminal true s b (a, t) h

private theorem noReturnPath_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReturnPath t) :
    NoReturnPath (changedStoreTile p s b q t) := by
  intro e r st bit k hk
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k hk

/-- Native store rows and their inserted bridge have no positive returnPath receiver. -/
theorem noReturnPath_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReturnPath t := noReturnPath_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro e q st bit k hk; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noReturnPath_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReturnPath_changedStoreTile p s b q t ht

private theorem noReturnPath_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReturnPath t) :
    NoReturnPath (changedLoTile p s b q t) := by
  intro e r st bit k hk
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k hk

private theorem noReturnPath_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

private theorem noReturnPath_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  intro e q st bit k hk; simp only [storeBridge,tile2]; split_ifs <;> simp_all

theorem noReturnPath_forkTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (forkTile p s b) := by
  intro e q st bit k hk
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Section4.U4.FanStructuralRoute Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralSerialReceivers

theorem roleTile_noReturnPath (p : Parity) (r : Tile.Section4.U4.FanStructuralRouteRoles.Role) :
    NoReturnPath (roleTile p r) := by
  intro e q st bit k hk
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.returnPath (transition q st bit) k)) (by simp)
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
theorem guide_noReturnPath (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoReturnPath x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k hk
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noReturnPath_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoReturnPath x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k hk
  simp only [excursionTile]
  split_ifs <;> simp

/-- The native Lo tail carries only Lo and guide labels. -/
theorem noReturnPath_nativeLoTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t))) : NoReturnPath x.2 := by
  obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp hx
  apply noReturnPath_changedLoTile
  cases p
  · exact noReturnPath_evenLoTail false s b (q,t) (by simpa using hr)
  · exact noReturnPath_oddLoTail true s b (q,t) (by simpa using hr)

/-- The inserted return bridge uses its separate bridge port constructor. -/
theorem noReturnPath_returnBridge (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (returnBridge p s b).2 := by
  intro e q st bit k hk
  simp only [returnBridge,tile2]
  split_ifs <;> simp

#print axioms noReturnPath_nativeLoTail
#print axioms noReturnPath_nativeStorePiece
#print axioms noReturnPath_rawStorePiece
#print axioms roleTile_noReturnPath
end Tile.Section4.U4.FanStructuralReturnExclusion
