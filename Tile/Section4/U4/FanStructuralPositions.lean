/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralDriver

@[expose] public section


/-! Position-only facts used by the actual FAN driver `nodup` obligation.
The source station path is projected before any finite geometry check, so tile
labels and control-state names are never enumerated. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralPositions

open Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralReader
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralExcursion

theorem readerPositions_nodup (p : Parity) (s : State) (b : Bool) :
    ((readerPiece p s b).map Prod.fst).Nodup := by
  simp only [readerPiece, List.map_map, Function.comp_def, Prod.fst]
  cases b <;> decide

/-- Only the 63 fixed guide coordinates are checked here. The guide labels,
the station stock, and control states are absent from this computation. -/
theorem guidePositions_nodup (p : Parity) (next : State) :
    ((guidePiece p next).map Prod.fst).Nodup := by
  simp only [guidePiece, List.map_map, Function.comp_def, Prod.fst]
  decide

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

/-- Eight coordinate cases, with no physical tiles or state enumeration. -/
theorem rawStorePositions_nodup (p : Parity) (b w : Bool) :
    (rawStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

def nativeStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStorePositions p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then
      [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

private theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 FanStructuralCore.Label))
    (change : Position 3 → PhysicalTile 3 FanStructuralCore.Label →
      PhysicalTile 3 FanStructuralCore.Label)
    (bridge : Position 3 × PhysicalTile 3 FanStructuralCore.Label)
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

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

theorem nativeStorePiece_positions_nodup
    (p : Parity) (s : State) (b : Bool) :
    ((nativeStorePiece p s b).map Prod.fst).Nodup := by
  rw [nativeStore_positions]
  exact nativeStorePositions_nodup p b (output s b).1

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
    (tile : α → PhysicalTile 3 FanStructuralCore.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 FanStructuralCore.Label) :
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

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem nativeReturnPiece_positions_nodup
    (p : Parity) (s : State) (b : Bool) :
    ((nativeReturnPiece p s b).map Prod.fst).Nodup := by
  rw [nativeReturn_positions]
  exact nativeReturnPositions_nodup p (output s b).1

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
    List FanStructuralReader.Role).map (readerPos b)

def guidePositions : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Section4.U4.FanStructuralGuide.thisPoint i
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

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

private theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerStoreDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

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

/-- Pairwise disjoint source pieces give the full station position proof. -/
theorem stationPositions_nodup (p : Parity) (b : Bool) (w : Output) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w.1)
    · apply List.Nodup.append (excursionPositions_nodup w)
      · apply List.Nodup.append (nativeReturnPositions_nodup p w.1)
          guideForkPositions_nodup (returnGuideDisjoint p w.1)
      · apply List.disjoint_left.mpr
        intro q hq ht
        rcases List.mem_append.mp ht with hr | hg
        · exact (List.disjoint_left.mp (excursionReturnDisjoint p w)) hq hr
        · exact (List.disjoint_left.mp (excursionGuideDisjoint w)) hq hg
    · apply List.disjoint_left.mpr
      intro q hq ht
      rcases List.mem_append.mp ht with he | ht
      · exact (List.disjoint_left.mp (storeExcursionDisjoint p b w)) hq he
      rcases List.mem_append.mp ht with hr | hg
      · exact (List.disjoint_left.mp (storeReturnDisjoint p b w)) hq hr
      · exact (List.disjoint_left.mp (storeGuideDisjoint p b w)) hq hg
  · apply List.disjoint_left.mpr
    intro q hq ht
    rcases List.mem_append.mp ht with hs | ht
    · exact (List.disjoint_left.mp (readerStoreDisjoint p b w)) hq hs
    rcases List.mem_append.mp ht with he | ht
    · exact (List.disjoint_left.mp (readerExcursionDisjoint p b w)) hq he
    rcases List.mem_append.mp ht with hr | hg
    · exact (List.disjoint_left.mp (readerReturnDisjoint p b w)) hq hr
    · exact (List.disjoint_left.mp (readerGuideDisjoint b)) hq hg

/-- The complete source station template has no repeated position. -/
theorem stationPiece_positions_nodup (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map Prod.fst).Nodup := by
  rw [stationPiece_positions]
  exact stationPositions_nodup p b (output s b)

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

/-- The FAN driver's exact Nodup obligation, including either exit cell. -/
theorem driver_nodup (p : Parity) :
    ∀ s b final, (final = true → (fanDriver p).live s b = true) →
      (((fanDriver p).template s b ++ [(fanDriver p).exit s b final]).map Prod.fst).Nodup := by
  intro s b final _
  change ((stationPiece p s b ++ [(fanDriver p).exit s b final]).map Prod.fst).Nodup
  simp only [List.map_append, List.map_cons, List.map_nil]
  apply List.Nodup.append (stationPiece_positions_nodup p s b) (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact driver_exit_not_mem p s b final hq

#print axioms driver_nodup

end Tile.Section4.U4.FanStructuralPositions
