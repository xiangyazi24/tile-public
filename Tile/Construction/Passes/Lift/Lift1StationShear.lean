/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1JBase
public import Tile.Geometry.Shear
public import Tile.Construction.Passes.Lift.PolylineShear

@[expose] public section

/-!
# The LIFT_1 station cells, piece by piece

The annotated LIFT_1 station `Tile.Construction.Passes.Lift.Lift1J.ents p b w` is the `+7` shear
(`Tile.Construction.Passes.Lift.Lift1J.shearMovesL`) of the unsheared local station
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w`: reader, store column lifted by one row
at the store row with its bridge cell (`nativeStorePieceL`), return path lifted the same way with
its bridge cell (`nativeReturnPathL`), LO tail, the 63-cell guide and the fork.  This module reads
the cells of the shear off the pieces, with no station list computed:

* `ents_shear`: the station cells are `Shear.shear` of the unsheared cells (the shear commutes
  with taking cells, `shearMovesL_cells`);
* `cells_eq`: the unsheared cells are the pieces' cells, the lifted store and return as
  `flatMap`s of the source cells with the bridge cells inserted (`Shear.nsP`);
* `chain_cells`: every crossing of the cut is a unit `y`-step (`Shear.CutAdj`, piece by piece:
  sides of the reader, start, terminal, LO tail, guide and fork; vertical runs for the store
  column and the return column; `Shear.isChain_ins` for the lifts; the joints at the pieces'
  first and last cells);
* `cover_cells`: the unsheared cells lie in the boxes `stBoxes p b w` (point boxes, run boxes,
  their north shifts `Shear.nsB`, the bridge cells, the guide's segment boxes);
* `ents_cover`: hence the station cells lie in `shearBoxes (stBoxes p b w)` (`covers_shear`), and
  `ents_guide`: the guide cell `(31, 8, 6)` is a station cell (`Shear.mem_shear`).

The same pieces (reader, lifted store with bridge, lifted return with bridge, guide, fork) make
the FAN station (`Tile.Construction.Intake.DispEnvTail.station_fst`); the lemmas of
`Tile.Geometry.Shear` used here are stated for any piece of that form.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Geometry.Segments (Covers InBox pieceBoxes covers_single inBox_self)
open Tile.Geometry.Shear
open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL
  stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL
  nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL
  returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL
  beforeBridgeL afterBridgeL bridgeMovesL)
open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)
open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)
open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)
open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

/-! ## 1. The shear commutes with the cells -/

/-- The cell of a local move. -/
def cellL (m : MoveL) : Pt := P3 m.1

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

/-! ## 2. The unsheared cells, piece by piece -/

/-- The reader cells. -/
def readerC (b : Bool) : List Pt :=
  [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
   (2, if b then 2 else 0, 0), (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0)]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

/-- The cells of the store start. -/
def startC (p : Parity) (b : Bool) : List Pt :=
  [(0, sourceStartY b, 0)] ++
    (if p = .odd then [(-1, sourceStartY b, 0)] else []) ++
    [(storeX p, sourceStartY b, 1), (storeX p, sourceStartY b, 2)]

/-- The cells of the store column's north run. -/
def runC (p : Parity) (b w : Bool) : List Pt :=
  (List.finRange (northRunCount b w)).map fun i =>
    (storeX p, sourceStartY b + 1 + (i.val : ℤ), 2)

/-- The cells of the store terminal. -/
def termC (p : Parity) (w : Bool) : List Pt :=
  if p = .odd then
    [(-1, sourceStoreY w, 2), (-1, sourceStoreY w, 1), (0, sourceStoreY w, 1),
     (1, sourceStoreY w, 1), (2, sourceStoreY w, 1), (2, sourceStoreY w, 0)]
  else
    [(0, sourceStoreY w, 2), (1, sourceStoreY w, 2), (2, sourceStoreY w, 2),
     (2, sourceStoreY w, 1), (2, sourceStoreY w, 0)]

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

/-- The store bridge cell in front of a lifted source cell. -/
def preS (p : Parity) (w : Bool) (m : MoveL) : List Pt :=
  if m.1 = pos (storeX p) (sourceStoreY w) 2 then [(storeX p, sourceStoreY w, 2)] else []

/-- The lifted store cells with the store bridge. -/
def storeC (p : Parity) (b w : Bool) : List Pt :=
  (rawStorePieceL p b w).flatMap fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

/-- The return bridge cell after a lifted return cell. -/
def postR (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : List Pt :=
  if crossesDown p w i then [(if p = .odd then 5 else 3, sourceStoreY w, 3)] else []

/-- The lifted return cells with the return bridge. -/
def retC (p : Parity) (w : Bool) : List Pt :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

/-- The LO tail cells. -/
def loC (p : Parity) : List Pt :=
  if p = .odd then [(7, 1, 0)] else [(5, 1, 0), (6, 1, 0), (7, 1, 0)]

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

/-- The guide cells. -/
def guideC : List Pt := (List.finRange 63).map thisPoint

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

/-! ## 3. Sides and joints -/

theorem storeY_ge (w : Bool) : 16 ≤ sourceStoreY w := by cases w <;> decide

theorem reader_below (b : Bool) : ∀ q ∈ readerC b, q.2.1 ≤ 12 := by
  cases b <;> decide

theorem start_below (p : Parity) (b : Bool) : ∀ q ∈ startC p b, q.2.1 ≤ 12 := by
  cases p <;> cases b <;> decide

theorem term_above (p : Parity) (w : Bool) : ∀ q ∈ termC p w, 13 ≤ q.2.1 := by
  cases p <;> cases w <;> decide

theorem lo_below (p : Parity) : ∀ q ∈ loC p, q.2.1 ≤ 12 := by
  cases p <;> decide

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints`). -/
def guideCorners : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guidePoints_eq :
    Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
      Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCorners := rfl

theorem mem_guidePoints (i : Fin 63) :
    thisPoint i ∈ Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
  unfold thisPoint Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
  exact List.getElem_mem ..

theorem cover_guide : Covers guideC (pieceBoxes guideCorners) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have h := mem_guidePoints i
  rw [guidePoints_eq] at h
  exact Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners _ h

theorem guide_below : ∀ q ∈ guideC, q.2.1 ≤ 12 := by
  intro q hq
  have h := Tile.Geometry.Segments.region_of_covers cover_guide
    (x0 := 7) (x1 := 31) (y0 := 1) (y1 := 9) (z0 := 0) (z1 := 7) (by decide) q hq
  unfold Tile.Geometry.Segments.InReg at h
  omega

theorem guideC_ne : guideC ≠ [] := by
  simp [guideC]

/-- The first source store move. -/
theorem rawStore_head (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).head? = some (pos 0 (sourceStartY b) 0, t) :=
  ⟨Tile.Construction.Passes.Lift.Lift1J.startTileL p b, rfl⟩

/-- The last source store move. -/
theorem rawStore_last (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).getLast? = some (pos 2 (sourceStoreY w) 0, t) := by
  cases p <;>
    exact ⟨_, by
      rw [rawStorePieceL]
      simp only [List.getLast?_append]
      rfl⟩

theorem pos_ne_z {a b c a' b' c' : ℤ} (h : c ≠ c') : pos a b c ≠ pos a' b' c' := by
  intro he
  have h2 := congrFun he 2
  exact h h2

theorem store_head_below (p : Parity) (b w : Bool) :
    ∀ y ∈ (storeC p b w).head?, y.2.1 ≤ 12 := by
  obtain ⟨t, ht⟩ := rawStore_head p b w
  intro y hy
  rw [storeC, head?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hy
  have hpre : preS p w (pos 0 (sourceStartY b) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  change sourceStartY b + (if sourceStoreY w ≤ sourceStartY b then 1 else 0) ≤ 12
  cases b <;> cases w <;> decide

theorem store_last_above (p : Parity) (b w : Bool) :
    ∀ x ∈ (storeC p b w).getLast?, 13 ≤ x.2.1 := by
  obtain ⟨t, ht⟩ := rawStore_last p b w
  intro x hx
  rw [storeC, getLast?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hx
  have hpre : preS p w (pos 2 (sourceStoreY w) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def,
    Option.some.injEq] at hx
  rw [← hx]
  change 13 ≤ sourceStoreY w + (if sourceStoreY w ≤ sourceStoreY w then 1 else 0)
  cases w <;> decide

theorem returnPoints_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

theorem ret_head_above (p : Parity) (w : Bool) :
    ∀ y ∈ (retC p w).head?, 13 ≤ y.2.1 := by
  intro y hy
  rw [retC, head?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (head?_finRange (returnPoints_pos p w)) (by simp)] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  have h0 : (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 = sourceStoreY w := by
    cases p <;> cases w <;> rfl
  change 13 ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 +
    (if sourceStoreY w ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 then 1 else 0)
  rw [h0]
  have := storeY_ge w
  split_ifs <;> omega

theorem ret_last_below (p : Parity) (w : Bool) :
    ∀ x ∈ (retC p w).getLast?, x.2.1 ≤ 12 := by
  intro x hx
  rw [retC, getLast?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (getLast?_finRange (returnPoints_pos p w)) (by simp)] at hx
  have hc : crossesDown p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = false := by
    cases p <;> cases w <;> rfl
  have h1 : (returnPoint p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩).2.1 = 1 := by
    cases p <;> cases w <;> rfl
  have hpost : postR p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = [] := by
    unfold postR
    rw [hc]
    rfl
  rw [hpost] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  simp only [nsP]
  rw [h1]
  have := storeY_ge w
  split_ifs <;> omega

/-! ## 4. The crossings of the cut are unit `y`-steps -/

theorem chain_rawStore (p : Parity) (b w : Bool) :
    List.IsChain CutAdj (startC p b ++ runC p b w ++ termC p w) := by
  have hn : 0 < northRunCount b w := by cases b <;> cases w <;> decide
  have hrunH : (runC p b w).head? = some (storeX p, sourceStartY b + 1 + 0, 2) := by
    rw [runC, List.head?_map, head?_finRange hn]
    rfl
  have hrunL : (runC p b w).getLast? =
      some (storeX p, sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ), 2) := by
    rw [runC, List.getLast?_map, getLast?_finRange hn]
    rfl
  have hstartL : (startC p b).getLast? = some (storeX p, sourceStartY b, 2) := by
    rw [startC]
    exact getLast?_append_some rfl
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_below _ (start_below p b),
    isChain_upF (storeX p) (sourceStartY b + 1) 2 (northRunCount b w), fun x hx y hy => ?_⟩,
    isChain_above _ (term_above p w),
    fun x hx y hy => ?_⟩
  · rw [hstartL, Option.mem_def, Option.some.injEq] at hx
    rw [hrunH, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · rw [getLast?_append_some hrunL, Option.mem_def, Option.some.injEq] at hx
    refine cutAdj_above ?_ (term_above p w y (List.mem_of_mem_head? hy))
    rw [← hx]
    change 13 ≤ sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ)
    cases b <;> cases w <;> decide

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.evenReturnPoints w =
      ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)] else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.oddReturnPoints w =
      ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.oddReturnPoints
  simp only [map_bind_cast]

theorem returnPoints_even (w : Bool) :
    returnPoints .even w = Tile.Construction.Passes.Delay.Return.evenReturnPoints w := rfl

theorem returnPoints_odd (w : Bool) :
    returnPoints .odd w = Tile.Construction.Passes.Delay.Return.oddReturnPoints w := rfl

/-- A path `A ++ D ++ B`: `A` above the cut ending above, `D` a run whose first cell is above and
whose last cell is below, `B` below the cut. -/
theorem chain_ADB {A D B : List Pt} (hA : ∀ q ∈ A, 13 ≤ q.2.1) (hD : List.IsChain CutAdj D)
    (hB : ∀ q ∈ B, q.2.1 ≤ 12) {d₀ d₁ : Pt} (h0 : D.head? = some d₀)
    (h1 : D.getLast? = some d₁)
    (h0' : 13 ≤ d₀.2.1) (h1' : d₁.2.1 ≤ 12) : List.IsChain CutAdj (A ++ D ++ B) := by
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_above A hA, hD,
    fun x hx y hy => ?_⟩, isChain_below B hB, fun x hx y hy => ?_⟩
  · rw [h0, Option.mem_def, Option.some.injEq] at hy
    rw [hy] at h0'
    exact cutAdj_above (hA x (List.mem_of_getLast? hx)) h0'
  · rw [getLast?_append_some h1, Option.mem_def, Option.some.injEq] at hx
    rw [hx] at h1'
    exact cutAdj_below h1' (hB y (List.mem_of_mem_head? hy))

theorem chain_return (p : Parity) (w : Bool) : List.IsChain CutAdj (returnPoints p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 3 17 3 17) (by decide)
      (d₀ := (3, 17, 3)) (d₁ := (3, 1, 3)) (by decide) (by decide) (by decide) (by decide)
  · rw [returnPoints_odd, odd_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 5 18 3 18) (by decide)
      (d₀ := (5, 18, 3)) (d₁ := (5, 1, 3)) (by decide) (by decide) (by decide) (by decide)

theorem finRange_returnPoint (p : Parity) (w : Bool) :
    (List.finRange (returnPoints p w).length).map (returnPoint p w) = returnPoints p w := by
  first
    | exact List.finRange_map_get (returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [returnPoint])

theorem mem_postR {p : Parity} {w : Bool} {i : Fin (returnPoints p w).length} {d : Pt}
    (hd : d ∈ postR p w i) :
    crossesDown p w i = true ∧ d = (if p = .odd then 5 else 3, sourceStoreY w, 3) := by
  unfold postR at hd
  cases hc : crossesDown p w i
  · rw [hc] at hd
    simp at hd
  · rw [hc] at hd
    exact ⟨rfl, List.mem_singleton.mp hd⟩

theorem chain_store (p : Parity) (b w : Bool) : List.IsChain CutAdj (storeC p b w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) cellL (preS p w) (fun _ => []) ?_ ?_ _ ?_
  · intro m hm
    simp only [List.append_nil, preS] at hm
    split_ifs at hm with h
    · change 14 ≤ m.1 1
      rw [h]
      change 14 ≤ sourceStoreY w
      omega
    · exact absurd rfl hm
  · intro m d hd
    simp only [List.append_nil, preS] at hd
    split_ifs at hd
    · rw [List.mem_singleton] at hd
      rw [hd]
      change 13 ≤ sourceStoreY w
      omega
    · simp at hd
  · have h := chain_rawStore p b w
    rw [← rawStore_cells] at h
    rwa [List.isChain_map] at h

theorem chain_ret (p : Parity) (w : Bool) : List.IsChain CutAdj (retC p w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) (returnPoint p w) (fun _ => []) (postR p w) ?_ ?_ _ ?_
  · intro i hi
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi
    simp only [List.nil_append] at hd
    have h := (mem_postR hd).1
    simp only [crossesDown, decide_eq_true_eq] at h
    have := h.1
    omega
  · intro i d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    change 13 ≤ sourceStoreY w
    omega
  · have h := chain_return p w
    rw [← finRange_returnPoint] at h
    rwa [List.isChain_map] at h

/-- **Every crossing of the cut by the unsheared station is a unit `y`-step.** -/
theorem chain_cells (p : Parity) (b w : Bool) :
    List.IsChain CutAdj ((stationPieceL p b w).map cellL) := by
  rw [cells_eq]
  have hst := chain_store p b w
  have hrt := chain_ret p w
  have hstne : storeC p b w ≠ [] := by
    obtain ⟨t, ht⟩ := rawStore_head p b w
    have hm : nsP (sourceStoreY w) (cellL (pos 0 (sourceStartY b) 0, t)) ∈ storeC p b w := by
      unfold storeC
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? ht, by simp⟩
    exact List.ne_nil_of_mem hm
  have hrtne : retC p w ≠ [] := by
    have hm :
        nsP (sourceStoreY w) (returnPoint p w ⟨0, returnPoints_pos p w⟩) ∈ retC p w := by
      unfold retC
      exact List.mem_flatMap.mpr ⟨⟨0, returnPoints_pos p w⟩, List.mem_finRange _, by simp⟩
    exact List.ne_nil_of_mem hm
  have hloL : (loC p).getLast? = some (7, 1, 0) := by cases p <;> rfl
  -- reader ++ store
  have h1 : List.IsChain CutAdj (readerC b ++ storeC p b w) :=
    List.isChain_append.mpr ⟨isChain_below _ (reader_below b), hst, fun x hx y hy =>
      cutAdj_below (reader_below b x (List.mem_of_getLast? hx)) (store_head_below p b w y hy)⟩
  -- return ++ LO tail
  have h2 : List.IsChain CutAdj (retC p w ++ loC p) :=
    List.isChain_append.mpr ⟨hrt, isChain_below _ (lo_below p), fun x hx y hy =>
      cutAdj_below (ret_last_below p w x hx) (lo_below p y (List.mem_of_mem_head? hy))⟩
  have h3 : List.IsChain CutAdj (readerC b ++ storeC p b w ++ (retC p w ++ loC p)) :=
    List.isChain_append.mpr ⟨h1, h2, fun x hx y hy => by
      rw [getLast?_append_some (List.getLast?_eq_some_getLast hstne)] at hx
      have hx' : x ∈ (storeC p b w).getLast? := by
        rw [List.getLast?_eq_some_getLast hstne]
        exact hx
      exact cutAdj_above (store_last_above p b w x hx')
        (ret_head_above p w y (by
          rw [List.head?_append_of_ne_nil _ hrtne] at hy
          exact hy))⟩
  have h4 : List.IsChain CutAdj
      (readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC) :=
    List.isChain_append.mpr ⟨h3, isChain_below _ guide_below, fun x hx y hy =>
      cutAdj_below
        (by
          rw [getLast?_append_some (getLast?_append_some hloL), Option.mem_def,
            Option.some.injEq] at hx
          rw [← hx]
          decide)
        (guide_below y (List.mem_of_mem_head? hy))⟩
  exact List.isChain_append.mpr ⟨h4, .singleton _, fun x hx y hy => by
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact cutAdj_below (guide_below x (mem_of_getLast?_append guideC_ne hx)) (by decide)⟩

/-! ## 5. The boxes -/

/-- Point boxes of a cell list. -/
def pts (L : List Pt) : List (Pt × Pt) := L.map fun q => (q, q)

/-- The boxes of the source store cells. -/
def rawStoreB (p : Parity) (b w : Bool) : List (Pt × Pt) :=
  pts (startC p b) ++ [upBox (storeX p) (sourceStartY b + 1) 2 (northRunCount b w)] ++
    pts (termC p w)

/-- The boxes of the source return cells. -/
def rawReturnB (p : Parity) (w : Bool) : List (Pt × Pt) :=
  if p = .odd then
    pts ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      [downBox 5 18 3 18] ++ pts [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)]
  else
    pts ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)]
        else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      [downBox 3 17 3 17] ++ pts [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)]

/-- **The boxes of the unsheared LIFT_1 station** of shape `(p, b, w)`. -/
def stBoxes (p : Parity) (b w : Bool) : List (Pt × Pt) :=
  pts (readerC b) ++
    ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) ++
    (((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) ++ pts (loC p)) ++
    pieceBoxes guideCorners ++ [((31, 1, 0), (31, 1, 0))]

theorem cover_rawStore (p : Parity) (b w : Bool) :
    Covers ((rawStorePieceL p b w).map cellL) (rawStoreB p b w) := by
  rw [rawStore_cells]
  exact ((covers_points _).append (covers_upF _ _ _ _)).append (covers_points _)

theorem cover_return (p : Parity) (w : Bool) : Covers (returnPoints p w) (rawReturnB p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact ((covers_points _).append (covers_down 3 17 3 17)).append (covers_points _)
  · rw [returnPoints_odd, odd_pieces]
    exact ((covers_points _).append (covers_down 5 18 3 18)).append (covers_points _)

theorem cover_store (p : Parity) (b w : Bool) :
    Covers (storeC p b w) ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) := by
  refine covers_ins (sourceStoreY w) cellL (preS p w) (fun _ => []) _ (cover_rawStore p b w) ?_
  intro m _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩
  · simp at hd

theorem cover_ret (p : Parity) (w : Bool) :
    Covers (retC p w) ((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) := by
  refine covers_ins (sourceStoreY w) (returnPoint p w) (fun _ => []) (postR p w) _ ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p w
  · intro i _ d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩

/-- **The unsheared station cells lie in the station boxes.** -/
theorem cover_cells (p : Parity) (b w : Bool) :
    Covers ((stationPieceL p b w).map cellL) (stBoxes p b w) := by
  rw [cells_eq]
  exact ((((covers_points _).append (cover_store p b w)).append
    ((cover_ret p w).append (covers_points _))).append cover_guide).append (covers_single _)

/-! ## 6. The sheared station -/

/-- **The station cells lie in the sheared station boxes.** -/
theorem ents_cover (p : Parity) (b w : Bool) :
    Covers ((ents p b w).map Ent.c) (shearBoxes (stBoxes p b w)) := by
  rw [ents_shear]
  exact covers_shear (isChain_step (chain_cells p b w)) (cover_cells p b w)

/-- **The guide cell `(31, 8, 6)` is a station cell.** -/
theorem ents_guide (p : Parity) (b w : Bool) : ∃ en ∈ ents p b w, en.c = (31, 8, 6) := by
  have hg : ((31 : ℤ), (8 : ℤ), (6 : ℤ)) ∈ (stationPieceL p b w).map cellL := by
    rw [cells_eq]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨⟨40, by omega⟩, List.mem_finRange _, by decide⟩
  have h := mem_shear hg
  have hs : shP ((31 : ℤ), (8 : ℤ), (6 : ℤ)) = (31, 8, 6) := by decide
  rw [hs, ← ents_shear] at h
  obtain ⟨en, hen, he⟩ := List.mem_map.mp h
  exact ⟨en, hen, he⟩

end Tile.Construction.Passes.Lift.Lift1StationShear

#print axioms Tile.Construction.Passes.Lift.Lift1StationShear.ents_cover
#print axioms Tile.Construction.Passes.Lift.Lift1StationShear.ents_guide
