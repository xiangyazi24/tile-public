/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.OutPrefixEffectBF
public import Tile.Section4.Round3.R5StarTrunkTraces
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! # ALIGN/PACE option paths are the deterministic scan (M3 §7.3, "AL/PA singleton transitions")

The dispatch trunk `R5StarDeliveryMoves.trunkMoves` uses, at every phase of a dispatch root,
the canonical column traces `R5StarTrunkTraces.phaseTrace` (the deterministic table scan). A
registered dispatch station occurrence carries an arbitrary installed option path
(`CbpColumn`). This module shows that on the eight installed BF tables the *active closure*
(states reachable through key `≥ 4`) of the ALIGN header and of the PACE header is
deterministic, exactly as `OutPrefixEffect` does for the OUT header. Hence:

* `column_row`: every installed CBP column trace of a phase of a root has the canonical row;
* `exit_column` / `exit_row`: every installed exit of a phase has the canonical column and row;
* `station_moves` / `extra_moves` / `return_moves`: the corresponding dispatch source pieces
  have literally the canonical move lists.

The check `alpaCheck` is one linear pass over the literal option/key arrays per header
(`OutPrefixEffect.detCheck`), on the mask produced by the generator-only worklist search
`OutPrefixEffect.activeMask`, which soundness never inspects (the pattern of
`OutPrefixEffectBF`). No word, stock or station shape is decided.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarAlignPaceDeterminism

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.OutPrefixEffect
open Tile.Section4.Round3.SelectPrefixEffect (OutputPath)
open Tile.Section4.U4.SelectTraceTable (Rec recTree TreeOK)
open Tile.Section4.Round3.R5AlignChain (sideTable)
open Tile.Section4.Round3.R5StarOutgoingSource (cbpData CbpColumn)
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch (CbpExit Root SourcePiece)
open Tile.Section4.Round3.R5StarTrunkTraces (phaseTrace phaseExit)

/-! ## 1. The check -/

/-- The active closure of `start` is deterministic and contains `start`. -/
def detAt (t : Tile.Checker.IndexTree.T Rec) (D : Data) (start : Nat) : Bool :=
  detCheck D (activeMask t start) && (activeMask t start).testBit start

/-- **The ALIGN/PACE check of a certified table**: both header closures are deterministic. -/
def alpaCheck (t : Tile.Checker.IndexTree.T Rec) (T : BFTable) : Bool :=
  detAt t T.data T.alignStart && detAt t T.data T.paceStart

theorem check_0e : alpaCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel
theorem check_0o : alpaCheck (recTree BF0o.data) (sideTable 0 true) = true := by decide +kernel
theorem check_1e : alpaCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel
theorem check_1o : alpaCheck (recTree BF1o.data) (sideTable 1 true) = true := by decide +kernel
theorem check_2e : alpaCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel
theorem check_2o : alpaCheck (recTree BF2o.data) (sideTable 2 true) = true := by decide +kernel
theorem check_3e : alpaCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel
theorem check_3o : alpaCheck (recTree BF3o.data) (sideTable 3 true) = true := by decide +kernel

theorem sideTable_alpa (side : Fin 4) (odd : Bool) :
    alpaCheck (recTree (sideTable side odd).data) (sideTable side odd) = true := by
  fin_cases side <;> cases odd
  exacts [check_0e, check_0o, check_1e, check_1o, check_2e, check_2o, check_3e, check_3o]

theorem detAt_spec {t : Tile.Checker.IndexTree.T Rec} {D : Data} {s : Nat}
    (h : detAt t D s = true) : ∃ mask : Nat, detCheck D mask = true ∧ mask.testBit s = true := by
  unfold detAt at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, h.1, h.2⟩

theorem alpa_spec {t : Tile.Checker.IndexTree.T Rec} {T : BFTable} (h : alpaCheck t T = true) :
    detAt t T.data T.alignStart = true ∧ detAt t T.data T.paceStart = true := by
  unfold alpaCheck at h
  rw [Bool.and_eq_true] at h
  exact h

theorem phaseStart_cases (T : BFTable) (j i : Nat) :
    (T.phaseStart j i).val = T.alignStart ∨ (T.phaseStart j i).val = T.paceStart := by
  unfold BFTable.phaseStart
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every phase start of a root has a deterministic active closure. -/
theorem phaseStart_det (root : Root) (phase : Nat) :
    ∃ mask : Nat,
      detCheck (sideTable root.side (root.phaseParity phase)).data mask = true ∧
        mask.testBit (root.phaseStart phase) = true := by
  obtain ⟨ha, hp⟩ := alpa_spec (sideTable_alpa root.side (root.phaseParity phase))
  have e : root.phaseStart phase =
      ((sideTable root.side (root.phaseParity phase)).phaseStart root.chosen.val phase).val := rfl
  rw [e]
  rcases phaseStart_cases (sideTable root.side (root.phaseParity phase)) root.chosen.val phase
    with hs | hs
  · rw [hs]; exact detAt_spec ha
  · rw [hs]; exact detAt_spec hp

/-! ## 2. Column traces and exits are canonical -/

theorem row_ext {r r' : Row} (hs : r.s = r'.s) (hb : r.b = r'.b)
    (h : (r.bp, r.t) = (r'.bp, r'.t)) : r = r' := by
  cases r; cases r'
  simp only [Prod.mk.injEq] at h
  simp_all

/-- **Every installed column trace of a phase of a root has the canonical row.** -/
theorem column_row (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    tr.row = (phaseTrace root phase c).row := by
  have hM := R5StarTrunkTraces.sideTable_machine root.side (root.phaseParity phase.val)
  obtain ⟨mask, hdet, hm⟩ := phaseStart_det root phase.val
  have p := hM.outputPath tr.path
  obtain ⟨hscan, hmT⟩ := path_scan hdet p hm
  have hrun := R5StarTrunkTraces.phase_run root phase
  have hdrop := R5StarTrunkTraces.scanRun_drop hrun c.val
  rw [List.drop_eq_getElem_cons c.isLt, hscan] at hdrop
  have hk : 4 ≤ (sideTable root.side (root.phaseParity phase.val)).data.keyOf tr.state :=
    hdrop.2.1
  have hr := hM.rows_eq ▸ tr.row_mem
  have hdet' := row_det hdet hmT hk hr tr.source_eq
  have hfst : (sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val)) =
      (tr.state, tr.writtenPrefix) := hscan
  have hst : ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 =
      tr.state := by rw [hfst]
  have hcs : (phaseTrace root phase c).row.s =
      ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
        (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 := rfl
  have hcan : ((phaseTrace root phase c).row.bp, (phaseTrace root phase c).row.t) =
      (sideTable root.side (root.phaseParity phase.val)).data.pick
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
          (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1
        ((root.phaseWord phase.val).bits[c.val]'c.isLt) false := rfl
  apply row_ext
  · rw [hcs, hst]
    exact tr.source_eq
  · exact tr.read_eq
  · rw [hdet', hcan, hst, tr.read_eq]

/-- Every installed exit of a phase sits at the canonical final column. -/
theorem exit_column (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.column = (phaseExit root phase).column := by
  apply Fin.ext
  have h1 := ex.final
  have h2 := R5StarTrunkTraces.phaseExit_column root phase
  omega

/-- **Every installed exit of a phase has the canonical final row.** -/
theorem exit_row (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.trace.row = (phaseExit root phase).trace.row := by
  rw [column_row root phase ex.column ex.trace, R5StarTrunkTraces.phaseExit_trace,
    exit_column root phase ex]

/-! ## 3. The dispatch CBP pieces are canonical -/

theorem station_moves (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    (SourcePiece.cbpStation root phase c tr).moves =
      (SourcePiece.cbpStation root phase c (phaseTrace root phase c)).moves := by
  simp only [SourcePiece.moves]
  rw [column_row root phase c tr]

theorem extra_moves (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    (SourcePiece.cbpExtra root phase ex key).moves =
      (SourcePiece.cbpExtra root phase (phaseExit root phase) rfl).moves := by
  simp only [SourcePiece.moves, CbpExit.extraMoves]
  rw [exit_row root phase ex, exit_column root phase ex]

theorem return_moves (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    (SourcePiece.cbpReturn root phase ex key).moves =
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves := by
  simp only [SourcePiece.moves, CbpExit.returnMoves]
  rw [key, R5StarTrunkTraces.phaseExit_key]

end Tile.Section4.Round3.R5StarAlignPaceDeterminism

#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.sideTable_alpa
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.phaseStart_det
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.column_row
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.exit_column
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.exit_row
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.station_moves
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.extra_moves
#print axioms Tile.Section4.Round3.R5StarAlignPaceDeterminism.return_moves
