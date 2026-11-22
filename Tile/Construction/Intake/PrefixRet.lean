/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ReaderRetMiss
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Intake.MigratedCore
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Select.TraceProved

set_option autoImplicit false

namespace Tile.Construction.Intake.PrefixRet

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)
open Tile.Construction.Prefix.ReaderChainMaterial
  (qSchedule qgCells qSchedule_geometry station_geometry_region)
open Tile.Construction.Prefix.Q6serGen (qgeoOf)
open Tile.Construction.Prefix.ReaderRetMiss

/-- The delivered Q6 row misses every RET walk of positive height at the
same C/M base. The RET height is independent of the payload's probe value. -/
theorem delivered_q6_ne_ret_cell
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (c : Tile.Construction.Return.Generated.Cell)
    (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  intro he
  have hts : (Tile.Construction.Prefix.ReaderTriggerWord.triggerSuffix I.ds).length + 2 = M :=
    Tile.Construction.Prefix.ReaderRetFrame.triggerSuffix_length_add_two M I.ds I.probe_length
  obtain ⟨t, ht, u, hu, hpu⟩ := qSchedule_geometry hpl
  obtain ⟨hg7, hg03, hg4, hg56⟩ :=
    station_geometry_region I.d0 I.d1 I.mark I.counter0 I.fields I.body I.ds I.fields_length t ht
  have heq := hpu.symm.trans he
  have h0 := congrArg (fun q : Position 3 => q 0) heq
  have h1 := congrArg (fun q : Position 3 => q 1) heq
  have h2 := congrArg (fun q : Position 3 => q 2) heq
  simp only [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.cellPos_zero,
      Tile.Construction.Chain.Chain.cellPos_one,
    Tile.Construction.Chain.Chain.cellPos_two, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col,
    Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase, cellPos_zero,
        cellPos_one, cellPos_two,
    Tile.Checker.TreeStock.pos]
    at h0 h1 h2
  try simp at h0
  try simp at h1
  try simp at h2
  have huy : u.2.1 ≤ 25 := by
    have := List.all_eq_true.mp (Tile.Construction.Prefix.ReaderChainVacancy.q_y_checked ⟨_, hg7⟩) u
        hu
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
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ)
    (I : DeliveredInput C M) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ qSchedule S C I.word)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (M + 1) m ++ [cprimeIn]) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M)
          (cellPos en.cell) := by
  apply delivered_q6_ne_ret_cell S C M m I hm pl hpl en.cell
  rw [← walk_cells]
  exact List.mem_map_of_mem hen


#print axioms delivered_q6_ne_ret_cell
#print axioms delivered_q6_ne_ret_entry
end Tile.Construction.Intake.PrefixRet
