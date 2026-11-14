/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.Q6serRetMiss
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.P5ScheduleEntryContacts
import Tile.Section4.Round3.Intake
import Tile.Section4.Round3.FaceLabels
import Tile.Section4.Round3.MigratedCore
import Tile.Section4.Round3.R5ClaimFactsS4
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.IntakeQ6Ret

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.Q6serChainJoin (DeliveredInput)
open Tile.Section4.Round3.Q6serChainMaterial
  (qSchedule qgCells qSchedule_geometry station_geometry_region)
open Tile.Section4.Round3.Q6serGen (qgeoOf)
open Tile.Section4.Round3.Q6serRetMiss

/-- The delivered Q6 row misses every RET walk of positive height at the
same C/M base. The RET height is independent of the payload's probe value. -/
theorem delivered_q6_ne_ret_cell
    (S : System 3 Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (c : PassDriverReturnGenerated.Cell)
    (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Q6serRetFrame.retBase C M) (cellPos c) := by
  intro he
  have hts : (Q6serTriggerWord.triggerSuffix I.ds).length + 2 = M :=
    Q6serRetFrame.triggerSuffix_length_add_two M I.ds I.probe_length
  obtain ⟨t, ht, u, hu, hpu⟩ := qSchedule_geometry hpl
  obtain ⟨hg7, hg03, hg4, hg56⟩ :=
    station_geometry_region I.d0 I.d1 I.mark I.counter0 I.fields I.body I.ds I.fields_length t ht
  have heq := hpu.symm.trans he
  have h0 := congrArg (fun q : Position 3 => q 0) heq
  have h1 := congrArg (fun q : Position 3 => q 1) heq
  have h2 := congrArg (fun q : Position 3 => q 2) heq
  simp only [PassDriverChain.cp, PassDriverChain.cellPos_zero, PassDriverChain.cellPos_one,
    PassDriverChain.cellPos_two, PassDriverChain.addCell, PassDriverChain.col,
    Position.translate_apply, Q6serRetFrame.retBase, cellPos_zero, cellPos_one, cellPos_two,
    Tile.Checker.TreeStock.pos]
    at h0 h1 h2
  try simp at h0
  try simp at h1
  try simp at h2
  have huy : u.2.1 ≤ 25 := by
    have := List.all_eq_true.mp (Q6serChainVacancy.q_y_checked ⟨_, hg7⟩) u hu
    simpa using this
  rcases ret_high_or_low hm hc with hhigh | hlow
  · omega
  · have hsep := List.all_eq_true.mp
      (List.all_eq_true.mp (qRetSep_all ⟨_, hg7⟩) u hu) c hlow
    have hbad : ¬ QRetBad (qgeoOf t.1 t.2.1) u c := fun hb => by
      rw [decide_eq_true hb] at hsep
      exact absurd hsep (by decide)
    apply hbad
    have hd : c.1 - u.1 = 32 * ((M : ℤ) + 1 - t.2.2.length) := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hd]
    rcases (by omega : qgeoOf t.1 t.2.1 ≤ 3 ∨ qgeoOf t.1 t.2.1 = 4 ∨
        5 ≤ qgeoOf t.1 t.2.1) with hg | hg | hg
    · have := hg03 hg
      left
      exact ⟨hg, by omega⟩
    · have := hg4 hg
      right; left
      exact ⟨hg, by omega⟩
    · have := (hg56 hg).1
      right; right
      exact ⟨hg, by omega⟩

/-- The entry form includes the literal C-prime entry required by RetIdle. -/
theorem delivered_q6_ne_ret_entry
    (S : System 3 Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (en : PassDriverReturnGenerated.Entry)
    (hen : en ∈ walk (M + 1) m ++ [cprimeIn]) :
    pl.position ≠
      Position.translate (Q6serRetFrame.retBase C M) (cellPos en.cell) := by
  apply delivered_q6_ne_ret_cell S C M m I hm pl hpl en.cell
  rw [← walk_cells]
  exact List.mem_map_of_mem hen


#print axioms delivered_q6_ne_ret_cell
#print axioms delivered_q6_ne_ret_entry
end Tile.Section4.Round3.IntakeQ6Ret
