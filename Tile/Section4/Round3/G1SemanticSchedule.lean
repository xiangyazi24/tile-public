/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.G1SemanticWord
import Tile.Section4.Round3.G1SemanticDeliveredGeometry
import Tile.Section4.Round3.Q6StructuralStateTransitionBridge
import Tile.Section4.Round3.P5LawU

/-! The source chronology in the original Q6 chain frame. Coordinate equality
and distinctness are proved on the native seed word, independently of stock
receiver uniqueness. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.G1SemanticSchedule

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Gadgets.Competition
open Tile.Section4.U4
open PassDriver PassDriverQ6ser Q6serGen
open Q6StructuralStation Q6StructuralStateTransitionBridge
open G1SemanticWord G1SemanticDeliveredGeometry
open P5LawU (refP5 refP5_glue)

attribute [local irreducible] R5Platform.platform

def pass (T : System 3 String) (v : Position 3) :
    QState → List Bool → List T.Placement
  | _, [] => []
  | q, b :: w =>
      station T (v + q6serDriver.origin w.length) (sourceState q) b ++
        pass T v (qdelta q b).2 w

private theorem origin_next (v : Position 3) (n : Nat) :
    nextOrigin (v + q6serDriver.origin (n + 1)) = v + q6serDriver.origin n := by
  funext i
  fin_cases i <;>
    simp [nextOrigin, Position.translate_apply, Driver.origin_apply,
      q6serDriver, pos, Nat.cast_add, Nat.cast_one] <;> ring

/-- The backward-indexed driver frame and the forward source chronology
are exactly the same list of physical placements. -/
theorem pass_eq_word (T : System 3 String) (v : Position 3)
    (q : QState) (b : Bool) (w : List Bool) :
    pass T v q (b :: w) =
      word T (v + q6serDriver.origin w.length) (sourceState q) (b :: w) := by
  induction w generalizing q b with
  | nil => rfl
  | cons c w ih =>
      rw [pass, word, sourceState_next, List.length_cons, origin_next,
        ← ih (qdelta q b).2 c]

theorem pass_chain (T : System 3 String)
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (v : Position 3) (q : QState) (w : List Bool) :
    List.IsChain (PositiveBond T) (pass T v q w) := by
  cases w with
  | nil => simp [pass]
  | cons b w => rw [pass_eq_word]; exact word_chain T hstrength _ _ _

private theorem local_positions (q : QState) (b : Bool) :
    (localMoves q b).map Prod.fst = qgeom (qgeoOf q b) := by
  rw [localMoves_fst, qtemplate,
    List.map_fst_zip (le_of_eq (stationSides_parts q b).2.2.2.2.2.1)]

/-- A grammar-scoped source coordinate theorem lifts compositionally to
the entire ordered pass. No equality of tile values is asserted here. -/
theorem pass_positions (T : System 3 String) (S : System 3 Q6serGen.Label)
    (v : Position 3) (q : QState) (w : List Bool)
    (hshape : ∀ t ∈ q6serDriver.stations q w,
      (stationPiece true (sourceState t.1) t.2.1).map Prod.fst =
        qgeom (qgeoOf t.1 t.2.1)) :
    (pass T v q w).map System.Placement.position =
      ((q6serDriver.passSchedule S q w).map System.Placement.position).map
        (Position.translate v) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      have hs := hshape (q, b, w) (List.mem_cons_self)
      have hp :
          (stationPiece true (sourceState q) b).map Prod.fst =
            (localMoves q b).map Prod.fst := hs.trans (local_positions q b).symm
      have hmap := congrArg
        (List.map (Position.translate (v + q6serDriver.origin w.length))) hp
      have hstation :
          (station T (v + q6serDriver.origin w.length) (sourceState q) b).map
              System.Placement.position =
            ((q6serDriver.stationSchedule S q b w.length).map
              System.Placement.position).map (Position.translate v) := by
        simpa only [station, Driver.stationSchedule, Driver.placed, List.map_map,
          Function.comp_def, Move.toPlacement_position, translateMove, q6serDriver,
          Position.translate_translate] using hmap
      rw [pass, PassDriver.Driver.passSchedule_cons q6serDriver S q b w]
      simp only [List.map_append, hstation]
      exact congrArg (fun tail =>
        ((q6serDriver.stationSchedule S q b w.length).map
          System.Placement.position).map (Position.translate v) ++ tail)
        (ih (qdelta q b).2 (fun t ht =>
          hshape t (List.mem_cons_of_mem _ ht)))

/-- Ordered separation suffices for distinctness; the original Q6 driver
has this stronger chronology-sensitive form rather than unrestricted
cross-station separation. -/
theorem follow_pass_nodup {d : Nat} {A : Type*} [DecidableEq A]
    (S : System d A) (index : PortIndex d A) (D : Driver d A)
    (O : D.NodupObligations) (s : D.State) (w : List Bool) :
    ((D.passSchedule S s w).map System.Placement.position).Nodup := by
  induction w generalizing s with
  | nil => exact List.nodup_nil
  | cons b w ih =>
      rw [Driver.passSchedule_cons, List.map_append, List.nodup_append]
      have ht : ((D.template s b).map Prod.fst).Nodup := by
        have h := O.nodup s b false (by intro h; cases h)
        rw [List.map_append, List.nodup_append] at h
        exact h.1
      have hstation : ((D.stationSchedule S s b w.length).map
          System.Placement.position).Nodup := by
        have h := ht.map (Position.translate_injective (D.origin w.length))
        simpa only [Driver.stationSchedule, Driver.placed, List.map_map,
          Function.comp_def, Move.toPlacement_position, translateMove] using h
      refine ⟨hstation, ih (D.step s b), ?_⟩
      intro p hp q hq heq
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hp
      obtain ⟨pl', hpl', rfl⟩ := List.mem_map.mp hq
      simp only [Driver.stationSchedule, Driver.placed, List.mem_map] at hpl
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hpl
      obtain ⟨t, ht, a', ha', rfl⟩ := (D.mem_passSchedule S (D.step s b) w pl').mp hpl'
      have hlt := D.stations_length_lt (D.step s b) w t ht
      obtain ⟨j, hj, hlen⟩ : ∃ j, 1 ≤ j ∧ w.length = t.2.2.length + j :=
        ⟨w.length - t.2.2.length, by omega, by omega⟩
      have hfollow := O.follows_stations s b w (D.step s b) (O.follows_step s b) t ht
      change Position.translate (D.origin w.length) a.1 =
        Position.translate (D.origin t.2.2.length) a'.1 at heq
      rw [hlen, D.translate_origin_add] at heq
      exact O.separated j hj s b t.1 t.2.1 hfollow a ha a' ha'
        (Position.translate_injective _ heq)

#print axioms pass_eq_word
#print axioms pass_chain
end

end Tile.Section4.Round3.G1SemanticSchedule
