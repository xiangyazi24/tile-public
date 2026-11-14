/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverRegional
public import Tile.Section4.Round3.PassRegional
public import Tile.Section4.Round3.WindowRunAppend
public import Tile.Section4.Round3.WindowRunEffect

@[expose] public section


/-!
# A canonical regional driver pass

The usual driver obligations certify every station route. The entry cut uses
the existing `regionalCut`, whose frontier condition concerns only a chosen
window. The induction executes each station with `station_forced_regional`,
transports the material cut to the next station, and appends the window runs.
The final exit remains enabled even when it lies outside the window.

This constructs a canonical legal run with the exact pass schedule. Safety
under arbitrary outside interleavings requires a separate boundary rely
condition and projection theorem. No scheduler-completion claim is made.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

/-- The canonical row of stations is forced inside `W`. The entry is the
existing materialized regional cut, and the schedule membership hypothesis
ensures that every station placement lies in `W`. The final unplaced handoff
is both enabled and the only move in `W` when its cell lies there. -/
theorem pass_forced_regional (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (W : Set (Position d)) :
    ∀ (w : List Bool) (s : D.State) (b : Bool) (st : S.State),
      D.live (D.lastStation s b w).1 (D.lastStation s b w).2 = true →
      (D.regionalCut S W s b w).Holds st →
      (∀ pl ∈ D.passSchedule S s (b :: w), pl.position ∈ W) →
      ∃ (N : ℕ) (R : WindowRun S W N),
        R.state 0 = st ∧
        R.placements = D.passSchedule S s (b :: w) ∧
        (∀ i, R.pos i ∈ W) ∧
        S.CanAttach (R.state (Fin.last N)) (D.finalExit s b w).1
          (D.finalExit s b w).2 ∧
        (∀ p ∈ W, ∀ t, S.CanAttach (R.state (Fin.last N)) p t ↔
          (p = (D.finalExit s b w).1 ∧ t = (D.finalExit s b w).2)) := by
  intro w
  induction w with
  | nil =>
      intro s b st hlive hcut hwrite
      obtain ⟨hcarriedAll, hparent, hvacantAll, hfinalVacant, hfront⟩ :=
        (D.regional_cut_holds_iff S W s b [] st).mp hcut
      have hcarried := hcarriedAll (s, b, []) (by simp)
      have hvacant := hvacantAll (s, b, []) (by simp)
      have hstationCut : D.StationRegionalCut S W st s b 0 true := by
        refine ⟨hcarried, hparent, hvacant, ?_, ?_⟩
        · rw [D.translateMove_origin_zero]
          exact hfinalVacant
        · intro p hp t
          simpa only [Finset.mem_singleton, translateMove, Prod.mk.injEq, List.length_nil] using hfront p hp t
      have hstationW : ∀ m ∈ D.placed s b 0, m.1 ∈ W := by
        intro m hm
        have hsched : Move.toPlacement S m ∈ D.stationSchedule S s b 0 :=
          List.mem_map.mpr ⟨m, hm, rfl⟩
        have hpass : Move.toPlacement S m ∈ D.passSchedule S s (b :: []) := by
          rw [D.passSchedule_cons]
          exact List.mem_append.mpr (Or.inl hsched)
        exact hwrite _ hpass
      obtain ⟨R, hstart, hplaces, hinside, henExit, hfinish⟩ :=
        D.station_forced_regional S index O hindex hτ W s b 0 true st
          (fun _ => hlive) hstationCut hstationW
      change R.placements = D.stationSchedule S s b 0 at hplaces
      refine ⟨_, R, hstart, ?_, hinside, ?_, ?_⟩
      · rw [hplaces, D.passSchedule_cons]
        simp [passSchedule]
      · simpa only [finalExit, D.lastStation_nil, D.translateMove_origin_zero] using henExit
      · simpa only [finalExit, D.lastStation_nil, D.translateMove_origin_zero] using hfinish
  | cons b' w ih =>
      intro s b st hlive hcut hwrite
      obtain ⟨hcarriedAll, hparent, hvacantAll, hfinalVacant, hfront⟩ :=
        (D.regional_cut_holds_iff S W s b (b' :: w) st).mp hcut
      have hfirst : D.first (D.step s b) b' ∈ D.template (D.step s b) b' :=
        D.first_mem _ _ (O.head_first _ _)
      have hexitEq : translateMove (D.origin (b' :: w).length) (D.exit s b false) =
          translateMove (D.origin w.length) (D.first (D.step s b) b') := by
        rw [List.length_cons, D.translateMove_origin_succ, O.exit_nonfinal]
      have hcarried := hcarriedAll (s, b, b' :: w) (by simp)
      have hvacant := hvacantAll (s, b, b' :: w) (by simp)
      have hexit : Configuration.Vacant st.1
          (translateMove (D.origin (b' :: w).length) (D.exit s b false)).1 := by
        rw [hexitEq]
        exact hvacantAll (D.step s b, b', w) (by simp) _
          (List.mem_map.mpr ⟨_, hfirst, rfl⟩)
      have hstationCut : D.StationRegionalCut S W st s b (b' :: w).length false := by
        refine ⟨hcarried, hparent, hvacant, hexit, ?_⟩
        intro p hp t
        simpa only [Finset.mem_singleton, translateMove, Prod.mk.injEq] using hfront p hp t
      have hstationW : ∀ m ∈ D.placed s b (b' :: w).length, m.1 ∈ W := by
        intro m hm
        have hsched : Move.toPlacement S m ∈
            D.stationSchedule S s b (b' :: w).length :=
          List.mem_map.mpr ⟨m, hm, rfl⟩
        have hpass : Move.toPlacement S m ∈ D.passSchedule S s (b :: b' :: w) := by
          rw [D.passSchedule_cons]
          exact List.mem_append.mpr (Or.inl hsched)
        exact hwrite _ hpass
      obtain ⟨R₁, hstart, hplaces₁, hinside₁, hen₁, hfinish₁⟩ :=
        D.station_forced_regional S index O hindex hτ W s b (b' :: w).length false st
          (fun h => absurd h Bool.false_ne_true) hstationCut hstationW
      change R₁.placements = D.stationSchedule S s b (b' :: w).length at hplaces₁
      have hnext :
          (D.regionalCut S W (D.step s b) b' w).Holds (R₁.state (Fin.last _)) := by
        apply (D.regional_cut_holds_iff S W (D.step s b) b' w
          (R₁.state (Fin.last _))).mpr
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro t ht p hp
          apply R₁.endpoint_occupied_of_initial
          rw [hstart]
          exact hcarriedAll t (List.mem_cons_of_mem _ ht) p hp
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := O.parent_produced s b b' w.isEmpty p hp
          have h := R₁.endpoint_occupied_of_mem _ hplaces₁
            (Move.toPlacement S (translateMove (D.origin (b' :: w).length) q))
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
          simpa only [Move.toPlacement_position, translateMove, List.length_cons,
            D.translate_origin_succ] using h
        · intro t ht m hm
          apply R₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hvacantAll t (List.mem_cons_of_mem _ ht) m hm
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [placed, List.mem_map] at hm
            obtain ⟨q', hq', rfl⟩ := hm
            have hlt := D.stations_length_lt _ _ t ht
            obtain ⟨j, hj, hk⟩ : ∃ j, 1 ≤ j ∧ (b' :: w).length = t.2.2.length + j :=
              ⟨(b' :: w).length - t.2.2.length, by omega, by omega⟩
            simp only [Move.toPlacement_position, translateMove]
            rw [hk, D.translate_origin_add]
            intro heq
            exact O.separated j hj _ _ _ _ q hq q' hq'
              (Position.translate_injective _ heq).symm
        · apply R₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hfinalVacant
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [Move.toPlacement_position, translateMove, finalExit]
            intro heq
            exact O.exit_separated (b' :: w).length (by simp) s b _ _ hlive q hq heq.symm
        · intro p hp t
          have hf := hfinish₁ p hp t
          rw [hexitEq] at hf
          simpa only [Finset.mem_singleton, translateMove, Prod.mk.injEq] using hf
      have hwriteTail : ∀ pl ∈ D.passSchedule S (D.step s b) (b' :: w),
          pl.position ∈ W := by
        intro pl hpl
        apply hwrite pl
        rw [D.passSchedule_cons]
        exact List.mem_append.mpr (Or.inr hpl)
      obtain ⟨N₂, R₂, hR₂0, hplaces₂, hinside₂, hen₂, hfinish₂⟩ :=
        ih (D.step s b) b' (R₁.state (Fin.last _)) hlive hnext hwriteTail
      have hjoin : R₁.state (Fin.last _) = R₂.state 0 := hR₂0.symm
      let R := WindowRun.append R₁ R₂ hjoin
      refine ⟨_, R, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [R, WindowRun.append_state_zero] using hstart
      · change R.placements = D.passSchedule S s (b :: b' :: w)
        dsimp only [R]
        rw [WindowRun.placements_append, hplaces₁, hplaces₂]
        exact (D.passSchedule_cons S s b (b' :: w)).symm
      · exact WindowRun.append_pos_mem R₁ R₂ hjoin hinside₁ hinside₂
      · simpa only [R, WindowRun.append_state_last, D.finalExit_cons] using hen₂
      · simpa only [R, WindowRun.append_state_last, D.finalExit_cons] using hfinish₂

#print axioms pass_forced_regional

end Driver
end Tile.Section4.Round3.PassDriver
