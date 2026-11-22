/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Transport.TrunkTraces
import Tile.Construction.Select.Tail
import Tile.Construction.Intake.DeliveryLinks
import Tile.Construction.Transport.BayWord
import Tile.Construction.Passes.Fan.HeadBays

/-!
# The SELECT continuation and dispatch trunk of the delivery list (transport proof §2.4)

`docs/r5-transport-proof.md` §2.4 defines `deliveryMoves ξ bay` piece by piece.  This module
fixes, as Lean data, its first two items (the arm, OUT through the TDN.12 handoff, is built
separately):

1. **SELECT continuation** of a source selection `sel` (`selectContinuation sel`): the slots of
   the TAKE station after the TAKE slot, the stations of the later columns with the column
   traces `Tile.Construction.Select.Tail.colTrace sel.exit c`, then the exit's extra and keyed
   return, all at the TAKE's frame;
2. **dispatch trunk** of a root `ρ` toward `bay` (`trunkMoves ρ bay`): for every phase
   `0 … n` the stations with `Tile.Construction.Transport.TrunkTraces.phaseTrace`, the extra and
   keyed return of `Tile.Construction.Transport.TrunkTraces.phaseExit`; for every FUP pass the
   stations, the prefix, the segments `0, 1, …, L-1` and the head; the FAN stations, the reset, the
   FAN head up to the bay fork (`bayForkNat bay + 1` roles) and the bay gate.

Every piece is placed by its own frame (`placed`).  `delivery sel bay` is the concatenation
for the root `sel.root` of the selection.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryMoves

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Intake.DeliveryLinks (Move)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

noncomputable section

/-- Source moves placed by a native frame. -/
def placed (f : NativeFrame) (ms : List StringMove) : List Move :=
  ms.map fun m => (f.place m.1, m.2)

/-- The placed moves of a dispatch piece. -/
def pieceMoves (P : SourcePiece) : List Move := placed P.frame P.moves

/-- The raw station of row `r` at column `c` of a word of length `L` (the shape of
`SourcePiece.moves (.cbpStation …)` and `SelectStationRole.sourcePrefix`). -/
def stationRaw (side : Fin 4) (odd : Bool) (L c : Nat) (r : Tile.Construction.Select.Select.Row) :
    List StringMove :=
  ((cbpData side odd).slots r.b r.bp).map fun slot =>
    (Position.translate (cbpStationOrigin side odd L c) slot.1,
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          ((cbpData side odd).tile slot.2.1 r)))

/-! ## 1. The SELECT continuation -/

section Select

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- The rest of the TAKE station after the TAKE slot. -/
def takeRest (sel : SourceSelection cert x u) : List Move :=
  placed sel.role.frame
    ((stationRaw sel.role.side sel.role.odd sel.role.word.bits.length sel.role.column.val
      sel.role.trace.row).drop (sel.role.slot.val + 1))

/-- The stations of the columns after the TAKE column. -/
def laterStations (sel : SourceSelection cert x u) : List Move :=
  ((List.finRange sel.role.word.bits.length).filter fun c => sel.role.column.val < c.val).flatMap
    fun c => placed sel.role.frame
      (stationRaw sel.role.side sel.role.odd sel.role.word.bits.length c.val
        (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row)

/-- **The SELECT continuation** (transport proof §2.4 item 1). -/
def selectContinuation (sel : SourceSelection cert x u) : List Move :=
  takeRest sel ++ laterStations sel ++ placed sel.role.frame sel.exit.extraMoves ++
    placed sel.role.frame sel.exit.returnMoves

end Select

/-! ## 2. The dispatch trunk -/

section Trunk

variable (root : Root)

/-- Phase `phase`: its stations, extra and keyed return. -/
def phaseMoves (phase : Fin (root.content.n + 1)) : List Move :=
  ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
      pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c))) ++
    pieceMoves (.cbpExtra root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
        rfl) ++
    pieceMoves (.cbpReturn root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
        rfl)

/-- FUP pass `pass`: stations, prefix, segments in source order, head. -/
def fupMoves (pass : Fin 9) : List Move :=
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun c =>
      pieceMoves (.fupStation root pass c)) ++
    pieceMoves (.fupPrefix root pass) ++
    ((List.finRange (root.fupWord pass).bits.length).flatMap fun s =>
      pieceMoves (.fupSegment root pass s)) ++
    pieceMoves (.fupHead root pass)

/-- FAN toward `bay`: stations, reset, the head up to the bay fork, the bay gate. -/
def fanMoves (bay : Fin 3) : List Move :=
  ((List.finRange root.fanWord.bits.length).flatMap fun c =>
      pieceMoves (.fanStation root c)) ++
    pieceMoves (.fanReset root (Tile.Construction.Transport.BayWord.fanFinalState_done root)) ++
    (pieceMoves (.fanHead root (Tile.Construction.Transport.BayWord.fanFinalState_done root))).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ++
    pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay)

/-- **The dispatch trunk** of `root` toward `bay` (transport proof §2.4 item 2). -/
def trunkMoves (bay : Fin 3) : List Move :=
  (List.finRange (root.content.n + 1)).flatMap (phaseMoves root) ++
    (List.finRange 9).flatMap (fupMoves root) ++ fanMoves root bay

end Trunk

/-- **The SELECT continuation and the dispatch trunk** of a source selection toward `bay`. -/
def delivery {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) : List Move :=
  selectContinuation sel ++ trunkMoves sel.root bay

theorem stationRaw_eq_moves (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
        phase c)).moves =
      stationRaw root.side (root.phaseParity phase.val) (root.phaseWord phase.val).bits.length c.val
        (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, stationRaw]

end

end Tile.Construction.Intake.DeliveryMoves

#print axioms Tile.Construction.Intake.DeliveryMoves.selectContinuation
#print axioms Tile.Construction.Intake.DeliveryMoves.trunkMoves
#print axioms Tile.Construction.Intake.DeliveryMoves.delivery
#print axioms Tile.Construction.Intake.DeliveryMoves.stationRaw_eq_moves
