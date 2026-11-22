/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.PrefixEffectBF
public import Tile.Construction.Transport.TrunkTraces
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! # ALIGN/PACE option paths are the deterministic scan (M3 §7.3, "AL/PA singleton transitions")

The dispatch trunk `Tile.Construction.Intake.DeliveryMoves.trunkMoves` uses, at every phase of a
dispatch root, the canonical column traces `Tile.Construction.Transport.TrunkTraces.phaseTrace` (the
deterministic table scan). A registered dispatch station occurrence carries an arbitrary installed
option path (`CbpColumn`). This module shows that on the eight installed BF tables the *active
closure* (states reachable through key `≥ 4`) of the ALIGN header and of the PACE header is
deterministic, exactly as `Tile.Construction.Passes.Out.PrefixEffect` does for the OUT header.
Hence:

* `column_row`: every installed CBP column trace of a phase of a root has the canonical row;
* `exit_column` / `exit_row`: every installed exit of a phase has the canonical column and row;
* `station_moves` / `extra_moves` / `return_moves`: the corresponding dispatch source pieces
  have literally the canonical move lists.

The check `alpaCheck` is one linear pass over the literal option/key arrays per header
(`Tile.Construction.Passes.Out.PrefixEffect.detCheck`), on the mask produced by the generator-only
worklist search `Tile.Construction.Passes.Out.PrefixEffect.activeMask`, which soundness never
inspects (the pattern of `Tile.Construction.Passes.Out.PrefixEffectBF`); it is evaluated on the four
parity-`e` tables, and a parity-`o` table, which has the machine tables and header states of the
parity-`e` table of its side, takes that check (`alpaCheck_congr`). No word, stock or station shape
is decided.
-/
set_option autoImplicit false

namespace Tile.Construction.Align.PaceDeterminism

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.PrefixEffect
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)
open Tile.Construction.Align.Chain (sideTable)
open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root SourcePiece)
open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-! ## 1. The check -/

/-- The active closure of `start` is deterministic and contains `start`. -/
def detAt (t : Tile.Checker.IndexTree.T Rec) (D : Data) (start : Nat) : Bool :=
  detCheck D (activeMask t start) && (activeMask t start).testBit start

/-- **The ALIGN/PACE check of a certified table**: both header closures are deterministic. -/
def alpaCheck (t : Tile.Checker.IndexTree.T Rec) (T : BFTable) : Bool :=
  detAt t T.data T.alignStart && detAt t T.data T.paceStart

/-- `alpaCheck` reads only `n`, the machine tables and the two header states of the table. -/
theorem alpaCheck_congr {T T' : BFTable} (hn : T.data.n = T'.data.n)
    (hk : T.data.keyTable = T'.data.keyTable) (ho : T.data.optTable = T'.data.optTable)
    (ha : T.alignStart = T'.alignStart) (hp : T.paceStart = T'.paceStart) :
    alpaCheck (recTree T.data) T = alpaCheck (recTree T'.data) T' := by
  unfold alpaCheck detAt detCheck recTree
  rw [hn, hk, ho, ha, hp]

theorem check_0e : alpaCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel
/-- The parity-`o` table of each side has the machine tables and header states of the
parity-`e` table of that side. -/
theorem check_0o : alpaCheck (recTree BF0o.data) (sideTable 0 true) = true :=
  (alpaCheck_congr (T := sideTable 0 true) (T' := sideTable 0 false) rfl rfl rfl rfl rfl).trans
    check_0e
theorem check_1e : alpaCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel
theorem check_1o : alpaCheck (recTree BF1o.data) (sideTable 1 true) = true :=
  (alpaCheck_congr (T := sideTable 1 true) (T' := sideTable 1 false) rfl rfl rfl rfl rfl).trans
    check_1e
theorem check_2e : alpaCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel
theorem check_2o : alpaCheck (recTree BF2o.data) (sideTable 2 true) = true :=
  (alpaCheck_congr (T := sideTable 2 true) (T' := sideTable 2 false) rfl rfl rfl rfl rfl).trans
    check_2e
theorem check_3e : alpaCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel
theorem check_3o : alpaCheck (recTree BF3o.data) (sideTable 3 true) = true :=
  (alpaCheck_congr (T := sideTable 3 true) (T' := sideTable 3 false) rfl rfl rfl rfl rfl).trans
    check_3e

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
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity phase.val)
  obtain ⟨mask, hdet, hm⟩ := phaseStart_det root phase.val
  have p := hM.outputPath tr.path
  obtain ⟨hscan, hmT⟩ := path_scan hdet p hm
  have hrun := Tile.Construction.Transport.TrunkTraces.phase_run root phase
  have hdrop := Tile.Construction.Transport.TrunkTraces.scanRun_drop hrun c.val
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
  have h2 := Tile.Construction.Transport.TrunkTraces.phaseExit_column root phase
  omega

/-- **Every installed exit of a phase has the canonical final row.** -/
theorem exit_row (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.trace.row = (phaseExit root phase).trace.row := by
  rw [column_row root phase ex.column ex.trace,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace,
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
  rw [key, Tile.Construction.Transport.TrunkTraces.phaseExit_key]

end Tile.Construction.Align.PaceDeterminism

#print axioms Tile.Construction.Align.PaceDeterminism.sideTable_alpa
#print axioms Tile.Construction.Align.PaceDeterminism.phaseStart_det
#print axioms Tile.Construction.Align.PaceDeterminism.column_row
#print axioms Tile.Construction.Align.PaceDeterminism.exit_column
#print axioms Tile.Construction.Align.PaceDeterminism.exit_row
#print axioms Tile.Construction.Align.PaceDeterminism.station_moves
#print axioms Tile.Construction.Align.PaceDeterminism.extra_moves
#print axioms Tile.Construction.Align.PaceDeterminism.return_moves
