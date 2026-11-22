/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual FUP.0 read material from an earlier draft: checkpoint29, result
484ad8acb41bd6acc460f4f89fc7407a55674dca. Verified by the designated CHECK:
EXIT0/errors0/sorry0,6.59s; all eight printed lists use standard axioms.
The 37 embedded cp09 declarations are reused from accepted canonical modules;
all nine new declaration statements and proofs retain the original bytes
modulo three namespace/owner qualifications. Exact whole-source genealogy
supplies the actual earlier writer; no caller writer or output premise.
-/
import Tile.Construction.Passes.Cbp.NonzeroCbpReadCover
import Tile.Construction.Passes.Fup.ZeroStopCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ZeroReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- The existing cbpFup output equality identifies the actual common length. -/
theorem fupZero_length (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits) :
    (root.fupWord 0).bits.length = (root.phaseWord phase.val).bits.length := by
  exact (congrArg List.length output).symm.trans
    (Tile.Construction.Passes.Cbp.NonzeroCbpReturnGeometry.cbp_output_length exit)

/-- The common column offset commutes with the actual last-CBP/FUP.0 frame shift. -/
theorem fupZero_column_place (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (lastPhase : phase.val = root.content.n)
    (o p : Position 3) :
    (root.fupFrame 0).place (Position.translate o p) =
      (root.phaseFrame phase.val).place
        (Position.translate o (Position.translate (pos 0 17 0) p)) := by
  rw [Tile.Construction.Passes.Fup.ZeroStopGeometry.fupZero_place_from_last_cbp root phase
      lastPhase]
  congr 1
  funext axis
  simp [Position.translate]
  ring

private theorem shift_read (written : Bool) :
    Position.translate (pos 0 17 0) (Tile.Construction.Passes.Delay.Driver.readGuard written) =
      pos 2 (if written then 17 else 19) 0 := by
  cases written <;> funext axis <;>
    fin_cases axis <;> simp
                        [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.readGuard,
      Matrix.vecHead, Matrix.vecTail]

/-- The actual completed source prefix determines the requested FUP.0 bit. -/
theorem fupZero_read_bit (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (output : exit.output = (root.fupWord 0).bits)
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: exit.output) :
    (root.fupWord 0).bits[column.val]? = some trace.row.bp := by
  rw [← output]
  exact Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_written_of_prefix
    trace exit.output writtenPrefixProof

/-- The native source store coordinate is exactly the current FUP.0 read site. -/
theorem fupZero_read_position (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (column : Nat) (written : Bool) :
    (root.phaseFrame phase.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column)
        (pos 2 (if written then 17 else 19) 0)) =
      (root.fupFrame 0).place (Position.translate
        (columnOrigin (root.fupWord 0).bits.length column)
        (Tile.Construction.Passes.Delay.Driver.readGuard written)) := by
  rw [cbpStationOrigin_eq, fupZero_length root phase exit output,
    fupZero_column_place root phase lastPhase, shift_read]

/-- Literal membership in the existing completed CBP station moves. -/
theorem fupZero_read_site_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n)
    (output : exit.output = (root.fupWord 0).bits)
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (root.fupFrame 0).place (Position.translate
        (columnOrigin (root.fupWord 0).bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) ∈
      (Dispatch.SourcePiece.cbpStation root phase column trace).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  have member := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpStation_store_site_mem
    root phase column trace
  rw [fupZero_read_position root phase exit lastPhase output column.val trace.row.bp]
    at member
  exact member

#check @fupZero_length
#check @fupZero_column_place
#check @fupZero_read_bit
#check @fupZero_read_position
#check @fupZero_read_site_mem
#print axioms fupZero_length
#print axioms fupZero_column_place
#print axioms fupZero_read_bit
#print axioms fupZero_read_position
#print axioms fupZero_read_site_mem

end
end Tile.Construction.Passes.Fup.ZeroReadGeometry

/- Actual FUP.0 read assembly using the accepted cp09/cp18 genealogy.
No new writer, output-bit, completion, geometry or producer premise. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.ZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every read of the actual FUP.0 entry is covered by a literal
earlier station writer from the immediately preceding actual dispatch phase.
Completion, output bit, native slot, geometry and chronology are all derived. -/
theorem fupZero_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0) :
    ∀ column : Fin (root.fupWord 0).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
        ⟨.read column.val ((root.fupWord 0).bits.get column),
          (root.fupFrame 0).place
            (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get
                  column)))⟩) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    Tile.Construction.Passes.Fup.ZeroStopCover.fupZero_completed_predecessor (prevOf T c hc) reg
        edgeData after registered
      root entryColumn piece firstColumn firstIndex
  have lengthEq := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_length root phase exit
      houtput
  intro column
  have bound : column.val < (root.phaseWord phase.val).bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, station, oldColumn, trace, beforeTerminal, stationSource,
      stationPiece, sameColumn, lastSlot, outputPrefix⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.cbp_completed_column T terminal (hc ▸ ht) final
        hregistered
      root phase exit key hpiece column.val bound
  have bitLookup := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_read_bit
    root phase exit houtput oldColumn trace outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.fupWord 0).bits.get column = trace.row.bp :=
    Option.some.inj bitLookup
  let need : Need :=
    ⟨.read column.val ((root.fupWord 0).bits.get column),
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get column)))⟩
  have site : (root.fupFrame 0).place
      (Position.translate (columnOrigin (root.fupWord 0).bits.length oldColumn.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) = need.position := by
    change (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length oldColumn.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard trace.row.bp)) =
      (root.fupFrame 0).place
        (Position.translate (columnOrigin (root.fupWord 0).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord 0).bits.get column)))
    rw [sameColumn, bit]
  have atStore := Tile.Construction.Passes.Fup.ZeroReadGeometry.fupZero_read_site_mem
    root phase exit hphase houtput oldColumn trace
  have listed : need.position ∈ station.source.moves.map
      (fun m => station.frame.place m.1) := by
    change need.position ∈ station.source.moves.map
      (fun m => station.source.frame.place m.1)
    rw [stationPiece]
    exact site ▸ atStore
  obtain ⟨a, haN, writer, writerColumn, writerTrace, noLater,
      writerSource, writerPiece, writerSite⟩ :=
    Tile.Construction.Passes.Cbp.NonzeroCbpReadCover.completed_cbp_station_writer T completed hpN
        station stationSource
      root phase oldColumn trace stationPiece lastSlot need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt noLater (lt_trans beforeTerminal ht)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact writerSource
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [writerPiece]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0)) need :=
    .dispatchPrevious root (.fup 0) need writer precedes writerSite
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The read-tagged members of the unchanged source needs list. -/
theorem fupZero_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.fup 0)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0)) need) := by
  have covers := fupZero_read_covers T c hc reg edgeData after registered
    root entryColumn piece firstColumn firstIndex
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every exact needs.get index tagged read is covered at the actual
FUP.0 entry, in the target form required by EntryRecipeCover. -/
theorem fupZero_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (entryColumn : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 entryColumn)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  exact fupZero_read_mem_cover T c hc reg edgeData after registered
    root entryColumn piece firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#check @fupZero_read_covers
#check @fupZero_read_branch
#print axioms fupZero_read_covers
#print axioms fupZero_read_mem_cover
#print axioms fupZero_read_branch

end
end Tile.Construction.Passes.Fup.ZeroReadCover
