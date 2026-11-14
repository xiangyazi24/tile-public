/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralPassDriver

@[expose] public section


/-! Position-only facts used by the actual DELAY driver `nodup` obligation.
The source station path is projected before any finite geometry check, so tile
labels and control-state names are never enumerated. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralPositions

open Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralPassDriver

theorem readerPositions_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((readerPiece μ p s b).map Prod.fst).Nodup := by
  simp only [readerPiece, List.map_map, Function.comp_def, Prod.fst]
  cases b <;> decide

/-- Only the 63 fixed guide coordinates are checked here. The guide labels,
the station stock, and control states are absent from this computation. -/
theorem guidePositions_nodup (μ : Mode) (p : Parity) (next : DState) :
    ((guidePiece μ p next).map Prod.fst).Nodup := by
  simp only [guidePiece, List.map_map, Function.comp_def, Prod.fst]
  decide

def rawStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let ys := sourceStartY b
  let y := sourceStoreY w
  let x := storeX p
  [pos 0 ys 0] ++
    (if p == .odd then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2] ++
    (List.finRange (northRunCount b w)).map (fun i =>
      pos x (ys + 1 + (i.val : Int)) 2) ++
    (if p == .odd then
      [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1,
        pos 2 y 1, pos 2 y 0]
    else
      [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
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
    (xs : List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label))
    (change : Position 3 → PhysicalTile 3 DelayStructuralCore.Label →
      PhysicalTile 3 DelayStructuralCore.Label)
    (bridge : Position 3 × PhysicalTile 3 DelayStructuralCore.Label)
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

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

theorem nativeStorePiece_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((nativeStorePiece μ p s b).map Prod.fst).Nodup := by
  rw [nativeStore_positions]
  exact nativeStorePositions_nodup p b (delta s b).1

def returnPathPositions (p : Parity) (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then
      [translated, pos (if p == .odd then 5 else 3) y 3]
    else [translated]

def nativeReturnPositions (p : Parity) (w : Bool) : List (Position 3) :=
  returnPathPositions p w ++
    (if p == .odd then [pos 7 1 0]
    else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

private theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 DelayStructuralCore.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem nativeReturnPiece_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((nativeReturnPiece μ p s b).map Prod.fst).Nodup := by
  rw [nativeReturn_positions]
  exact nativeReturnPositions_nodup p (delta s b).1

def readerPositions (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
    List DelayStructuralReader.Role).map (readerPos b)

def guidePositions : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Section4.U4.FanStructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

def stationPositions (p : Parity) (b w : Bool) : List (Position 3) :=
  readerPositions b ++ nativeStorePositions p b w ++
    nativeReturnPositions p w ++ guidePositions ++ [pos 31 1 0]

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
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

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

private theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

theorem driver_exit_not_mem (μ : Mode) (p : Parity)
    (s : DState) (b final : Bool) :
    ((driver μ p).exit s b final).1 ∉ (localMoves μ p s b).map Prod.fst := by
  intro hmem
  obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
  have hgeom := localMoves_geometry μ p s b m hm
  cases final with
  | false =>
      have hpos : m.1 = pos 31 1 1 := heq
      have hx : m.1 0 = 31 := by rw [hpos]; rfl
      rcases hgeom.2.2.2 hx with hfork | hz
      · rw [hpos] at hfork
        exact (by decide : pos 31 1 1 ≠ pos 31 1 0) hfork
      · rw [hpos] at hz
        simp [pos] at hz
  | true =>
      have hpos : m.1 = pos 31 2 0 := heq
      have hx : m.1 0 = 31 := by rw [hpos]; rfl
      rcases hgeom.2.2.2 hx with hfork | hz
      · rw [hpos] at hfork
        exact (by decide : pos 31 2 0 ≠ pos 31 1 0) hfork
      · rw [hpos] at hz
        simp [pos] at hz

/-- The exact `Driver.Obligations.nodup` target, including either exit cell. -/
theorem driver_nodup (μ : Mode) (p : Parity) :
    ∀ s b final, (final = true → (driver μ p).live s b = true) →
      (((driver μ p).template s b ++ [(driver μ p).exit s b final]).map Prod.fst).Nodup := by
  intro s b final _
  change ((localMoves μ p s b ++ [(driver μ p).exit s b final]).map Prod.fst).Nodup
  simp only [List.map_append, List.map_cons, List.map_nil]
  apply List.Nodup.append (localMoves_positions_nodup μ p s b) (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact driver_exit_not_mem μ p s b final hq

end Tile.Section4.U4.DelayStructuralPositions
