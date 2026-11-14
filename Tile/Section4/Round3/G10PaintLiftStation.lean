/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G10PaintChain
public import Tile.Section4.Round3.R5Lift1RouteJ

@[expose] public section


/-!
# G10 paint, LIFT stations: the sheared source stations form bond chains

The LIFT slots of the native OUT image must be painted with the source
generator's own tiles (`LiftLft1R5Shear.shearedStationPiece p s b` for the
stations of LIFT_1; the copy passes reuse the same local stations, §15 of
`R5Lift1J`).  This module proves, for every context `(p, s, b)` and every
word, that the sheared station sequence is a `G10PaintChain.BondChain`:

* `station_chain`: the sheared source station followed by its exit (the next
  station's LU, or the keyed route's stand-in) is a chain.  It is the good
  route `R5Lift1J.good_glob` of the global reference system, pushed through
  the source spelling `spellG` (`G10PaintChain.goodRoute_bondChain`); the
  per-shape kernel checks `R5Lift1J.allShapes` are reused, nothing is
  re-enumerated.
* `stations_chain`: the stations of a word, each at its `32 i` offset
  (`stationsAt`, which is `shearMoves` of the source `stationRun`:
  `shear_stationRun`), followed by the final station's route stand-in, form
  one chain.  Consecutive stations are glued at the fork → LU seam, which is
  the exit step of `good_glob` at `final = false`; the stand-in is the exit
  at `final = true`, available when the last successor state is productive.

The stand-in carries the reset label on `-y` only; `G10PaintLiftRoute`
replaces it by the keyed route's first tile.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10PaintLiftStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control (State step written initial)
open Tile.Section4.U4.LiftLft1R5Shear (shearMoves shearedStationPiece stationAt stationRun
  finalRouteKey)
open Tile.Section4.Round3.R5OutBtermLiftJ (P)
open Tile.Section4.Round3.R5Lift1J (Parity GLab globSys spellG spellC tag relabel relabelMove
  ents ents_map stationL exitCell exitTile t0Tile routeG good_glob allShapes
  shearedStationPiece_eq spellG_comp_tag relabel_relabel readerTileL readerTile_eq tx lastOf
  stationAt_ends shearMoves_stationAt parentC)
open Tile.Section4.Round3.R5Lift1RouteJ (Low shear_app)
open Tile.Section4.Round3.G10PaintChain

noncomputable section

/-! ## 1. Translation along `x` carries chains -/

/-- `R5Lift1J.tx d` is the translation by `(d, 0, 0)`. -/
theorem tx_eq_translate (d : ℤ) (m : SMove) :
    tx d m = (MoveMap.translate (P (d, 0, 0))).apply m := by
  simp only [tx, MoveMap.translate_apply, Prod.mk.injEq, and_true]
  funext i
  fin_cases i <;> simp [pos, P, Position.translate_apply, add_comm]

theorem bondChain_tx (d : ℤ) (ms : List SMove) (h : BondChain ms) :
    BondChain (ms.map (tx d)) := by
  have : ms.map (tx d) = ms.map (MoveMap.translate (P (d, 0, 0))).apply :=
    List.map_congr_left fun m _ => tx_eq_translate d m
  rw [this]
  exact BondChain.map _ ms h

theorem bonds_tx (d : ℤ) {a b : SMove} (h : Bonds a b) : Bonds (tx d a) (tx d b) := by
  rw [tx_eq_translate, tx_eq_translate]
  exact (MoveMap.translate _).bonds_native h

/-! ## 2. The spelled station route -/

/-- The station route of the reference system, relabelled by any `g`. -/
theorem routeG_spelled (g : GLab → String) (p : Parity) (s : State) (b final : Bool) :
    (routeG p s b final).map (relabelMove g) =
      (ents p b (written s b)).map (fun en => (P en.c, relabel (g ∘ tag p s b) en.t)) ++
        [(P (exitCell final), relabel g (exitTile p s b final))] := by
  simp only [routeG, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  apply List.map_congr_left
  intro en _
  simp only [Function.comp, relabelMove, relabel_relabel]

/-- With the source spelling, the station part is the sheared source station. -/
theorem ents_spellG (p : Parity) (s : State) (b : Bool) :
    (ents p b (written s b)).map (fun en => (P en.c, relabel (spellG ∘ tag p s b) en.t)) =
      shearedStationPiece p s b := by
  rw [shearedStationPiece_eq, ← ents_map, List.map_map, spellG_comp_tag]
  rfl

/-- **The sheared source station, with its exit, is a bond chain.** -/
theorem station_chain (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → (finalRouteKey (step s b)).isSome = true) :
    BondChain (shearedStationPiece p s b ++
      [(P (exitCell final), relabel spellG (exitTile p s b final))]) := by
  have h := goodRoute_bondChain globSys (MoveMap.relabel spellG) (P parentC) _
    (good_glob allShapes p s b final hlive)
  have hmap : (routeG p s b final).map (MoveMap.relabel (G := globSys.glue) spellG).apply =
      (routeG p s b final).map (relabelMove spellG) := rfl
  rw [hmap, routeG_spelled, ents_spellG] at h
  exact h

/-- The non-final exit, spelled: the next station's reader LU. -/
theorem exit_false_spelled (p : Parity) (s : State) (b : Bool) :
    relabel spellG (exitTile p s b false) =
      LiftLft1R5Reader.readerTile p (step s b) false .lu := by
  simp only [exitTile, Bool.false_eq_true, if_false, relabel_relabel, spellG_comp_tag]
  exact (readerTile_eq p (step s b) false .lu).symm

/-- The final exit, spelled: the route stand-in, reset label on `-y` only. -/
theorem exit_true_spelled (p : Parity) (s : State) (b : Bool) :
    relabel spellG (exitTile p s b true) = fun e =>
      if e = ym then some (LiftLft1R5Spelling.resetStartSpell p (step s b)) else none := by
  funext e
  simp only [exitTile, if_true, t0Tile, relabel]
  split_ifs <;> rfl

theorem exitCell_false : exitCell false = (31, 1, 1) := rfl
theorem exitCell_true : exitCell true = (31, 2, 0) := rfl

/-- The reader LU does not depend on the read bit. -/
theorem readerTile_lu_indep (p : Parity) (s : State) (b : Bool) :
    LiftLft1R5Reader.readerTile p s b .lu = LiftLft1R5Reader.readerTile p s false .lu := rfl

/-- The sheared source station starts with the reader LU at `(-1, 1, 1)`. -/
theorem station_head (p : Parity) (s : State) (b : Bool) :
    (shearedStationPiece p s b).head? =
      some (P (-1, 1, 1), LiftLft1R5Reader.readerTile p s b .lu) := by
  obtain ⟨en, hh, hc, ht⟩ := (allShapes p b (written s b)).head
  rw [← ents_spellG, List.head?_map, hh, Option.map_some, hc, ht, spellG_comp_tag,
    readerTile_eq p s b .lu]
  rfl

/-! ## 3. The stations of a word -/

/-- The sheared stations of a word read from state `s`, station `i` at `x = 32 i`. -/
def stationsAt (p : Parity) : State → ℕ → List Bool → List SMove
  | _, _, [] => []
  | s, i, b :: w =>
      (shearedStationPiece p s b).map (tx (32 * (i : ℤ))) ++ stationsAt p (step s b) (i + 1) w

theorem stationAt_low (p : Parity) (s : State) (b : Bool) (i : ℕ) : Low (stationAt p s b i) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationAt_ends p s b i
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · rw [h] at hb
    cases hb
    omega
  · rw [h] at ha'
    cases ha'
    omega

/-- **The shear of the source station run is the station list.** -/
theorem shear_stationRun (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ),
    shearMoves (stationRun p s i bits).1 = stationsAt p s i bits
  | [], _, _ => rfl
  | [b], s, i => by
      simp only [stationRun, List.append_nil, stationsAt]
      rw [shearMoves_stationAt]
  | b :: b' :: w, s, i => by
      have hrest : (stationRun p s i (b :: b' :: w)).1 =
          stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 := rfl
      rw [hrest, shear_app (stationAt_low p s b i), shearMoves_stationAt,
        shear_stationRun p (b' :: w) (step s b) (i + 1)]
      · rfl
      · intro c C hc
        obtain ⟨a, A, h, ha, -⟩ := stationAt_ends p (step s b) b' (i + 1)
        have hr : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
            stationAt p (step s b) b' (i + 1) ++
              (stationRun p (step (step s b) b') (i + 1 + 1) w).1 := rfl
        rw [hr, h] at hc
        cases hc
        omega

/-- The exit LU of station `i` is the first LU of station `i + 1`. -/
theorem tx_exit (i : ℤ) (t : PhysicalTile 3 String) :
    tx (32 * (i + 1)) (P (-1, 1, 1), t) = tx (32 * i) (P (31, 1, 1), t) := by
  simp only [tx, P, Prod.mk.injEq, and_true]
  funext j
  fin_cases j <;> simp [pos] <;> try ring

/-- **The stations of a word, then the final route stand-in, form a chain**, when
the last successor state is productive. -/
theorem stations_chain (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    (finalRouteKey (stationRun p s i bits).2).isSome = true →
    BondChain (stationsAt p s i bits ++
      [tx (32 * ((i : ℤ) + bits.length - 1))
        (P (31, 2, 0), relabel spellG (t0Tile p (stationRun p s i bits).2))])
  | [], _, _, h, _ => absurd rfl h
  | [b], s, i, _, hk => by
      have hq : (stationRun p s i [b]).2 = step s b := rfl
      rw [hq] at hk ⊢
      have h := bondChain_tx (32 * (i : ℤ)) _ (station_chain p s b true (fun _ => hk))
      rw [List.map_append, List.map_singleton, exitCell_true] at h
      simp only [exitTile, if_true] at h
      simp only [stationsAt, List.append_nil, List.length_singleton, Nat.cast_one,
        add_sub_cancel_right]
      exact h
  | b :: b' :: w, s, i, _, hk => by
      have hq : (stationRun p s i (b :: b' :: w)).2 =
          (stationRun p (step s b) (i + 1) (b' :: w)).2 := rfl
      rw [hq] at hk ⊢
      have ih := stations_chain p (b' :: w) (step s b) (i + 1) (by simp) hk
      have hoff : (32 * (((i + 1 : ℕ) : ℤ) + ((b' :: w).length : ℤ) - 1)) =
          32 * ((i : ℤ) + ((b :: b' :: w).length : ℤ) - 1) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [hoff] at ih
      rw [show stationsAt p s i (b :: b' :: w) =
        (shearedStationPiece p s b).map (tx (32 * (i : ℤ))) ++
          stationsAt p (step s b) (i + 1) (b' :: w) from rfl, List.append_assoc]
      have hfalse := bondChain_tx (32 * (i : ℤ)) _
        (station_chain p s b false (fun h => by cases h))
      rw [List.map_append, List.map_singleton, exitCell_false, exit_false_spelled] at hfalse
      refine BondChain.append_of_seam _ _ (BondChain.of_append_left _ _ hfalse) ih ?_
      intro a c ha hc
      have hbond := BondChain.last_bonds _ _ a hfalse ha
      have hhead : (stationsAt p (step s b) (i + 1) (b' :: w) ++
          [tx (32 * ((i : ℤ) + ((b :: b' :: w).length : ℤ) - 1))
            (P (31, 2, 0), relabel spellG (t0Tile p (stationRun p (step s b) (i + 1) (b' :: w)).2))]).head? =
          some (tx (32 * (((i + 1 : ℕ) : ℤ))) (P (-1, 1, 1),
            LiftLft1R5Reader.readerTile p (step s b) b' .lu)) := by
        rw [show stationsAt p (step s b) (i + 1) (b' :: w) =
          (shearedStationPiece p (step s b) b').map (tx (32 * (((i + 1 : ℕ) : ℤ)))) ++
            stationsAt p (step (step s b) b') (i + 1 + 1) w from rfl,
          List.append_assoc, List.head?_append, List.head?_map, station_head]
        rfl
      rw [hhead] at hc
      have hc' : c = tx (32 * (i : ℤ)) (P (31, 1, 1),
          LiftLft1R5Reader.readerTile p (step s b) false .lu) := by
        rw [Option.some.injEq] at hc
        rw [← hc, readerTile_lu_indep, Nat.cast_succ, tx_exit]
      rw [hc']
      exact hbond

/-- **The LIFT_1 stations of a word read from the initial state**, then the
final route stand-in at the last station's frame. -/
theorem lift1_stations_chain (p : Parity) (bits : List Bool) (hb : bits ≠ [])
    (hk : (finalRouteKey (stationRun p initial 0 bits).2).isSome = true) :
    BondChain (stationsAt p initial 0 bits ++
      [tx (32 * ((bits.length : ℤ) - 1))
        (P (31, 2, 0), relabel spellG (t0Tile p (stationRun p initial 0 bits).2))]) := by
  have h := stations_chain p bits initial 0 hb hk
  simpa only [Nat.cast_zero, zero_add] using h

/-- The first move of the station list of a word: the reader LU at `(-1, 1, 1)`. -/
theorem stationsAt_head (p : Parity) (s : State) (i : ℕ) (b : Bool) (w : List Bool) :
    (stationsAt p s i (b :: w)).head? =
      some (tx (32 * (i : ℤ)) (P (-1, 1, 1), LiftLft1R5Reader.readerTile p s b .lu)) := by
  show ((shearedStationPiece p s b).map (tx (32 * (i : ℤ))) ++ _).head? = _
  rw [List.head?_append, List.head?_map, station_head]
  rfl

/-- **The OUT → LIFT_1 seam**: the LU of the first LIFT_1 station bonds, on
`-z`, to the `bterm` launch label the OUT return's head exposes on `+z`. -/
theorem out_lift1_bond (side : Fin 4) (parity : Bool) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String)
    (ht : t zp = some (FamilySelectKeyedRouteStructural.launchSpell side parity .bterm)) :
    Bonds (q, t) (nbr q zp,
      LiftLft1R5Reader.readerTile (R5OutBtermLiftJ.liftParity parity) initial b .lu) := by
  refine ⟨zp, rfl, ?_⟩
  show 0 < R5Platform.glue.bond (t zp)
    (LiftLft1R5Reader.readerTile (R5OutBtermLiftJ.liftParity parity) initial b .lu
      FamilySelectKeyedRouteStructural.zm)
  rw [ht, R5OutBtermLiftJ.bterm_launch_eq_lift1_lu side parity b]
  simp [GluePhysics.bond, R5Platform.glue]

end

end Tile.Section4.Round3.G10PaintLiftStation

#print axioms Tile.Section4.Round3.G10PaintLiftStation.station_chain
#print axioms Tile.Section4.Round3.G10PaintLiftStation.station_head
#print axioms Tile.Section4.Round3.G10PaintLiftStation.shear_stationRun
#print axioms Tile.Section4.Round3.G10PaintLiftStation.stations_chain
#print axioms Tile.Section4.Round3.G10PaintLiftStation.lift1_stations_chain
#print axioms Tile.Section4.Round3.G10PaintLiftStation.out_lift1_bond
