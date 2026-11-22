/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Transport.PieceBoxRoutes

/-! # PieceBox for the LIFT passes and the TRAVEL stations

`docs/r5-transport-proof.md` §2.2, **PieceBox [OS]**, second part. For the
installed outgoing source pieces

* `lift1` (`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key bits`),
* `copy` (`Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode bits`),
* `travelStation` (`shiftMoves (columnOrigin L c) (Tile.Construction.Travel.TrvStation.stationPiece
  …)`),

every move `m ∈ piece.moves j` has `ptOf m.1` in the R1 pass box `stdBox`
(`x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`).

* The LIFT_1 and TRAVEL source stations are the local station of shape
  `(p, b, written s b)` (`Tile.Construction.Passes.Lift.Lift1J.stationPiece_eq`,
  `Tile.Construction.Travel.J.stationPiece_eqT`), so their cells are those of
  `Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w`: one coordinate check on each of the
  eight shapes (`stationL_box`), no state or label enumeration.
* The keyed LIFT routes are the DELAY route geometry (`tailPoints`, `lowerPoints`,
  `headPoints`, the west chain and forks), bounded by the corner boxes of
  `Tile.Construction.Passes.Delay.Cube`.
* The `+7` shear (`Tile.Construction.Passes.Lift.Lft1Shear.shearMoves`) keeps `x, y` and raises `z`
  by at most `7` (`shearMoves_box`), which takes the unsheared `z ∈ [-1, 11]` to `[-1, 18]`.

Scope (review the source analysis §3): inclusions *piece cell → `stdBox`* only, not membership
in the generated templates. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Transport.PieceBoxStations
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate ptOf_pos)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Transport.PieceBoxRoutes (StdBox)
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev SMove := Tile.Construction.Passes.Lift.Lft1Shear.Move

theorem pos_ptOf (a b c : ℤ) : ptOf (Tile.Checker.TreeStock.pos a b c) = (a, b, c) := rfl

theorem inBox_ptOf {x0 x1 y0 y1 z0 z1 : ℤ} (q : Position 3) :
    InBox x0 x1 y0 y1 z0 z1 (ptOf q) ↔
      x0 ≤ q 0 ∧ q 0 ≤ x1 ∧ y0 ≤ q 1 ∧ q 1 ≤ y1 ∧ z0 ≤ q 2 ∧ q 2 ≤ z1 := Iff.rfl

/-! ## 1. The `+7` shear keeps `x, y` and raises `z` by at most `7` -/

section Shear
open Tile.Construction.Passes.Lift.Lft1Shear

theorem shifted_coords (m : SMove) :
    (shifted m).1 0 = m.1 0 ∧ (shifted m).1 1 = m.1 1 ∧
      (shifted m).1 2 = m.1 2 + if 13 ≤ m.1 1 then 7 else 0 := ⟨rfl, rfl, rfl⟩

theorem shearGo_box {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (l : List SMove) (o sp : SMove), InBox x0 x1 y0 y1 z0 z1 (ptOf o.1) →
      (∀ m ∈ l, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1)) →
      sp.1 0 = o.1 0 → sp.1 1 = o.1 1 → sp.1 2 = o.1 2 + (if 13 ≤ o.1 1 then 7 else 0) →
      ∀ m ∈ shearGo o sp l, InBox x0 x1 y0 y1 z0 (z1 + 7) (ptOf m.1)
  | [], o, sp, ho, _, h0, h1, h2, m, hm => by
      simp only [shearGo, List.mem_singleton] at hm
      subst hm
      rw [inBox_ptOf] at ho ⊢
      rw [h0, h1, h2]
      split_ifs <;> omega
  | cur :: rest, o, sp, ho, hl, h0, h1, h2, m, hm => by
      have hc := hl cur List.mem_cons_self
      have hr : ∀ m ∈ rest, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1) :=
        fun m h => hl m (List.mem_cons_of_mem _ h)
      have ih := @shearGo_box x0 x1 y0 y1 z0 z1 rest cur
      obtain ⟨n0, n1, n2⟩ := shifted_coords cur
      have ho' := (inBox_ptOf o.1).mp ho
      have hc' := (inBox_ptOf cur.1).mp hc
      simp only [shearGo] at hm
      split_ifs at hm with hup hdown
      · simp only [crossesUp, decide_eq_true_eq] at hup
        rcases List.mem_cons.mp hm with rfl | hm
        · show InBox _ _ _ _ _ _ (ptOf sp.1)
          rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
          have hk := k.isLt
          rw [pos_ptOf]
          simp only [InBox, Bool.false_eq_true, ↓reduceIte]
          rw [n0, n1, h2]
          split_ifs <;> omega
        · exact ih (afterBridge (shifted cur) (crossedGlue o true) true) hc hr n0 n1 n2 m hm
      · simp only [crossesDown, decide_eq_true_eq] at hdown
        rcases List.mem_cons.mp hm with rfl | hm
        · show InBox _ _ _ _ _ _ (ptOf sp.1)
          rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
          have hk := k.isLt
          rw [pos_ptOf]
          simp only [InBox, Bool.false_eq_true, ↓reduceIte]
          rw [n0, n1, h2]
          split_ifs <;> omega
        · exact ih (afterBridge (shifted cur) (crossedGlue o false) false) hc hr n0 n1 n2 m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · rw [inBox_ptOf, h0, h1, h2]
          split_ifs <;> omega
        · exact ih (shifted cur) hc hr n0 n1 n2 m hm

/-- **The `+7` shear** of a sequence in a box lies in the box raised by `7` in `z`. -/
theorem shearMoves_box {x0 x1 y0 y1 z0 z1 : ℤ} (l : List SMove)
    (hl : ∀ m ∈ l, InBox x0 x1 y0 y1 z0 z1 (ptOf m.1)) :
    ∀ m ∈ shearMoves l, InBox x0 x1 y0 y1 z0 (z1 + 7) (ptOf m.1) := by
  cases l with
  | nil => simp [shearMoves]
  | cons a rest =>
    obtain ⟨n0, n1, n2⟩ := shifted_coords a
    exact shearGo_box rest a (shifted a) (hl a List.mem_cons_self)
      (fun m h => hl m (List.mem_cons_of_mem _ h)) n0 n1 n2

end Shear

/-! ## 2. The local station of shape `(p, b, w)` -/

/-- The cells of the eight local stations (`Tile.Construction.Passes.Lift.Lift1J.stationPieceL`). -/
theorem stationL_box (p : Parity) (b w : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map Prod.fst,
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem lift_station_cell (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    {m : SMove} (hm : m ∈ Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Passes.Lift.Lift1J.stationPiece_eq] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

theorem travel_station_cell (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) {m : SMove} (hm : m ∈ Tile.Construction.Travel.TrvStation.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

/-! ## 3. The keyed LIFT route (unsheared) -/

section Route
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem mem_serialPiece {xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt} {producer incoming edge
    finalPort} {m : SMove} (hm : m ∈ serialPiece xs producer incoming edge finalPort) :
    ptOf m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  rw [pos_ptOf]
  exact List.getElem_mem _

/-- **The unsheared keyed LIFT route over `n` stations** lies in
`[-3, 32n] × [-1, 25] × [-1, 11]`. -/
theorem routePieceN_box (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) {m : SMove}
    (hm : m ∈ routePieceN p k n) :
    InBox (-3) (32 * (n : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  simp only [routePieceN, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_reverse, List.mem_range] at hm
  rcases hm with ((hm | rfl) | ⟨i, hi, hm⟩) | hm
  · have h := Tile.Construction.Passes.Delay.Cube.tail_box _ false _ (mem_serialPiece hm)
    simp only [InBox] at h ⊢; omega
  · rw [pos_ptOf]; simp only [InBox]; omega
  · have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
    have hi0 : (0 : ℤ) ≤ i := by positivity
    simp only [segmentPiece, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | rfl
    · have h := Tile.Construction.Passes.Delay.Cube.lower_box _ _ _ (mem_serialPiece hm)
      push_cast at h
      simp only [InBox] at h ⊢; omega
    · obtain ⟨i', -, rfl⟩ := List.mem_map.mp hm
      have := i'.isLt
      rw [pos_ptOf]; simp only [InBox, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rw [pos_ptOf]; simp only [InBox, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h := Tile.Construction.Passes.Delay.Cube.head_box _ _ (mem_serialPiece hm)
    simp only [InBox] at h ⊢; omega

end Route

/-! ## 4. LIFT_1 -/

section Lift1
open Tile.Construction.Passes.Lift.Lft1Shear

theorem mem_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i : ℕ) {m : SMove},
      m ∈ (stationRun p s i bits).1 →
      ∃ i', i ≤ i' ∧ i' < i + bits.length ∧
        ∃ (s' : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool), m ∈ stationAt p s' b i'
  | [], s, i, m, hm => by simp [stationRun] at hm
  | b :: bs, s, i, m, hm => by
    simp only [stationRun, List.mem_append] at hm
    rcases hm with hm | hm
    · exact ⟨i, le_rfl, by simp, s, b, hm⟩
    · obtain ⟨i', h1, h2, s', b', hm'⟩ := mem_stationRun p bs _ (i + 1) hm
      exact ⟨i', by omega, by simp only [List.length_cons]; omega, s', b', hm'⟩

theorem orderedPass_box (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hL : 1 ≤ bits.length) :
    ∀ m ∈ orderedPass p k bits,
      InBox (-3) (32 * (bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, -, hi, s, b, hm⟩ := mem_stationRun p bits _ 0 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q, t⟩ := x
    have h := lift_station_cell p s b hx
    have hi' : (i : ℤ) + 1 ≤ bits.length := by omega
    dsimp only at h ⊢
    rw [pos_ptOf]; simp only [InBox] at h ⊢; omega
  · exact routePieceN_box p k _ hL hm

theorem lift1_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : finalRouteKey (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
        word.bits) = some key)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.lift1 word p key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have h := shearMoves_box _ (orderedPass_box p key word.bits hL) m' hm'
  show InBox _ _ _ _ _ _ (ptOf m'.1)
  simp only [InBox] at h ⊢; omega

end Lift1

/-! ## 5. LIFT_2 / LIFT_3 copies -/

section Copy
open Tile.Construction.Passes.Lift.CopyFamily

theorem mem_setLastLaunch : ∀ (l : List SMove) (x : String) {m : SMove},
    m ∈ setLastLaunch l x → ∃ m' ∈ l, m'.1 = m.1
  | [], _, m, h => by simp [setLastLaunch] at h
  | [a], x, m, h => by
    simp only [setLastLaunch, List.mem_singleton] at h
    exact ⟨a, List.mem_singleton_self a, by rw [h]⟩
  | a :: b :: rest, x, m, h => by
    simp only [setLastLaunch, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨m, List.mem_cons_self, rfl⟩
    · obtain ⟨m', hm', he⟩ := mem_setLastLaunch (b :: rest) x h
      exact ⟨m', List.mem_cons_of_mem _ hm', he⟩

theorem copy_orderedPass_box (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (hL : 1 ≤ bits.length) :
    ∀ m ∈ orderedPass p j mu bits,
      InBox (-3) (32 * (bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by
  intro m hm
  simp only [orderedPass, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨⟨b, i⟩, hbi, hm⟩ := List.mem_flatMap.mp hm
    have hi := List.snd_lt_of_mem_zipIdx hbi
    simp only [Nat.add_zero] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q, t⟩ := x
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    obtain ⟨q', t'⟩ := y
    dsimp only at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have h := lift_station_cell p identityState b hy
    have hi' : (i : ℤ) + 1 ≤ bits.length := by omega
    dsimp only at h ⊢
    rw [pos_ptOf]; simp only [InBox] at h ⊢; omega
  · obtain ⟨m', hm', he⟩ := mem_setLastLaunch _ _ hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨q', t'⟩ := y
    rw [← he]
    exact routePieceN_box (m := (q', t')) p .D _ hL hy

theorem copy_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (p : Parity)
    (pass : Fin 2) (mode : Bool)
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.copy word p pass mode).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  have h := shearMoves_box _ (copy_orderedPass_box p pass mode word.bits hL) m' hm'
  show InBox _ _ _ _ _ _ (ptOf m'.1)
  simp only [InBox] at h ⊢; omega

end Copy

/-! ## 6. TRAVEL stations -/

theorem travelStation_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := travel_station_cell p _ _ hx
  have hc := c.isLt
  show StdBox _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

end Tile.Construction.Transport.PieceBoxStations

#print axioms Tile.Construction.Transport.PieceBoxStations.shearMoves_box
#print axioms Tile.Construction.Transport.PieceBoxStations.stationL_box
#print axioms Tile.Construction.Transport.PieceBoxStations.routePieceN_box
#print axioms Tile.Construction.Transport.PieceBoxStations.lift1_box
#print axioms Tile.Construction.Transport.PieceBoxStations.copy_box
#print axioms Tile.Construction.Transport.PieceBoxStations.travelStation_box
