/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.Driver

@[expose] public section


/-! Position-only facts used by the actual FAN driver `nodup` obligation.
The source station path is projected before any finite geometry check, so tile
labels and control-state names are never enumerated. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReturn
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Driver
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralExcursion

def rawStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let ys := sourceStartY b
  let y := sourceStoreY w
  let x := storeX p
  [pos 0 ys 0] ++
    (if p then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2] ++
    (List.finRange (northRunCount b w)).map (fun i =>
      pos x (ys + 1 + (i.val : Int)) 2) ++
    (if p then
      [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1,
        pos 2 y 1, pos 2 y 0]
    else
      [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

def nativeStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStorePositions p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then
      [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

private theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

def returnPathPositions (p : Parity) (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then
      [translated, pos (if p then 5 else 3) y 3]
    else [translated]

def nativeReturnPositions (p : Parity) (w : Bool) : List (Position 3) :=
  returnPathPositions p w ++
    (if p then [pos 7 1 0]
    else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

private theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

def excursionPositions (w : Output) : List (Position 3) :=
  (List.finRange (excursionPoints w).length).map fun i =>
    let q := excursionPoint w i
    pos q.1 q.2.1 q.2.2

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem excursionPositions_nodup (w : Output) :
    (excursionPositions w).Nodup := by
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel

def readerPositions (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
    List Tile.Construction.Passes.Fan.StructuralReader.Role).map (readerPos b)

def guidePositions : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

def stationPositions (p : Parity) (b : Bool) (w : Output) : List (Position 3) :=
  readerPositions b ++ nativeStorePositions p b w.1 ++
    excursionPositions w ++ nativeReturnPositions p w.1 ++ guidePositions ++ [pos 31 1 0]

theorem stationPiece_positions (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      stationPositions p b (output s b) := by
  simp only [stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, excursion_positions, nativeReturn_positions]
  rfl

private theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerExcursionDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (excursionPositions w) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem readerReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem readerGuideDisjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide +kernel

private theorem excursion_z_negative (w : Output) :
    ∀ q ∈ excursionPositions w, q 2 < 0 := by
  have h : (excursionPositions w).all (fun q => decide (q 2 < 0)) = true := by
    rcases w with ⟨w₀, w₁, w₃⟩
    cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

private theorem store_z_nonneg (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, 0 ≤ q 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (0 ≤ q 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeExcursionDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (excursionPositions w) := by
  apply List.disjoint_left.mpr
  intro q hs he
  have hlow := excursion_z_negative w q he
  have hhigh := store_z_nonneg p b w.1 q hs
  omega

theorem storeReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem storeGuideDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem excursionReturnDisjoint (p : Parity) (w : Output) :
    List.Disjoint (excursionPositions w) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> decide +kernel

theorem excursionGuideDisjoint (w : Output) :
    List.Disjoint (excursionPositions w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel

theorem returnGuideDisjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases p <;> cases w <;> decide +kernel

private theorem not_mem_of_all {xs : List (Position 3)} (q : Position 3)
    (h : xs.all (fun r => decide (r ≠ q)) = true) : q ∉ xs := by
  intro hq
  have hne := List.all_eq_true.mp h q hq
  exact (of_decide_eq_true hne) rfl

theorem readerExitFree (b final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ readerPositions b := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases b <;> cases final <;> decide +kernel

theorem storeExitFree (p : Parity) (b w final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ nativeStorePositions p b w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases p <;> cases b <;> cases w <;> cases final <;> decide +kernel

theorem excursionExitFree (w : Output) (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ excursionPositions w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases final <;> decide +kernel

theorem returnExitFree (p : Parity) (w final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ nativeReturnPositions p w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases p <;> cases w <;> cases final <;> decide +kernel

theorem guideExitFree (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ guidePositions ++ [pos 31 1 0] := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases final <;> decide +kernel

theorem stationPositions_exit_not_mem (p : Parity) (b : Bool) (w : Output)
    (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ stationPositions p b w := by
  intro h
  change (if final then pos 31 2 0 else pos 31 1 1) ∈
    readerPositions b ++ nativeStorePositions p b w.1 ++
      excursionPositions w ++ nativeReturnPositions p w.1 ++
      guidePositions ++ [pos 31 1 0] at h
  simp only [List.append_assoc] at h
  rcases List.mem_append.mp h with hr | h
  · exact readerExitFree b final hr
  rcases List.mem_append.mp h with hs | h
  · exact storeExitFree p b w.1 final hs
  rcases List.mem_append.mp h with he | h
  · exact excursionExitFree w final he
  rcases List.mem_append.mp h with ht | hg
  · exact returnExitFree p w.1 final ht
  · exact guideExitFree final hg

theorem driver_exit_not_mem (p : Parity) (s : State) (b final : Bool) :
    ((fanDriver p).exit s b final).1 ∉ (stationPiece p s b).map Prod.fst := by
  rw [stationPiece_positions]
  cases final
  · simpa [fanDriver] using stationPositions_exit_not_mem p b (output s b) false
  · simpa [fanDriver] using stationPositions_exit_not_mem p b (output s b) true

end Tile.Construction.Passes.Fan.Positions
