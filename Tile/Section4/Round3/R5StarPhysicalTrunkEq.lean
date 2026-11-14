/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarRootPhysicalFields
import Tile.Section4.Round3.R5StarDeliveryPrefixParents

/-! Exact canonical trunk congruence from the recovered physical program.
Only deterministic canonical scans are compared; occurrence certificates
and word metadata do not enter these full-move list projections. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarPhysicalTrunkEq

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch
open Tile.Section4.Round3.R5StarRootPhysicalFields
open Tile.Section4.Round3.R5StarDeliveryMoves

noncomputable section

/-- Reuse the checked full-list congruence API even when the index bounds
    are only propositionally equal. There are no path/certificate assumptions. -/
private theorem finRange_flatMap_transport
    {α : Type} {m n : Nat} (hm : m = n)
    (f : Fin m → List α) (g : Fin n → List α)
    (hfg : ∀ i : Fin m, f i = g (Fin.cast hm i)) :
    (List.finRange m).flatMap f =
      (List.finRange n).flatMap g := by
  subst n
  apply R5StarDeliveryPrefixParents.flatMap_congr_mem
  intro i _
  simpa using hfg i

/-- W7 phase block. A canonical column row is generated from tableScan;
    neither the scan proof nor the original WordVersion metadata is read. -/
private theorem phaseMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (k : Nat) (ha : k < a.content.n + 1)
    (hb : k < b.content.n + 1) :
    phaseMoves a ⟨k, ha⟩ = phaseMoves b ⟨k, hb⟩ := by
  have hp : a.parity=b.parity := by
    have hh := congrArg Bool.not (h.phaseParity 0)
    simpa only [Root.phaseParity,R5AlignPaceJ.passParity,Bool.not_not] using hh
  simp only [
    phaseMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    R5StarTrunkTraces.phaseTrace,
    R5StarTrunkTraces.phaseExit,
    R5StarTrunkTraces.scanColumn,
    R5StarTrunkTraces.scanExit,
    CbpExit.extraMoves, CbpExit.returnMoves,
    hs, hp, h.phaseParity k, h.phaseFrame k,
    h.phaseWordBits k, h.phaseStart k, h.phaseKey k
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length (h.phaseWordBits k))
    intro i
    rfl
  · rfl

/-- The FUP list includes the stations, prefix, *ordered* segments and head.
    All row/length/frame/parity dependencies occur in PhysicalProgramEq. -/
private theorem fupMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (pass : Fin 9) :
    R5StarDeliveryMoves.fupMoves a pass = R5StarDeliveryMoves.fupMoves b pass := by
  simp only [
    R5StarDeliveryMoves.fupMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    hs, h.fupWordBits pass, h.fupParity pass, h.fupFrame pass
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length (h.fupWordBits pass))
    intro i
    rfl
  · apply congrArg₂ List.append
    · rfl
    · apply congrArg₂ List.append
      · apply finRange_flatMap_transport (congrArg List.length (h.fupWordBits pass))
        intro i
        rfl
      · rfl

/-- The FAN list contains the stations, full reset, the precise fork-length
    prefix of the head, and the gate; source proof arguments are erased. -/
private theorem fanMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (bay : Fin 3) :
    fanMoves a bay = fanMoves b bay := by
  simp only [
    fanMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    hs, h.fanWordBits, h.fanParity, h.fanFrame,
    h.fanStateAt
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length h.fanWordBits)
    intro i
    rfl
  · rfl

/-- Exact equality of the canonical dispatch trunk, including ordered
    positions and complete six-face tiles. Historical metadata may differ. -/
theorem trunkMoves_eq_of_physicalProgramEq
    (a b : Root) (h : PhysicalProgramEq a b)
    (hs : a.side = b.side) (bay : Fin 3) :
    trunkMoves a bay = trunkMoves b bay := by
  have hn : a.content.n + 1 = b.content.n + 1 :=
    congrArg (fun n : Nat => n + 1) h.count
  have hPhases :
      (List.finRange (a.content.n + 1)).flatMap (phaseMoves a) =
      (List.finRange (b.content.n + 1)).flatMap (phaseMoves b) := by
    apply finRange_flatMap_transport hn
      (phaseMoves a) (phaseMoves b)
    intro i
    simpa [Fin.cast] using
      phaseMoves_congr a b h hs i.val i.isLt
        (by simpa only [← h.count] using i.isLt)
  have hFup :
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves a) =
      (List.finRange 9).flatMap (R5StarDeliveryMoves.fupMoves b) := by
    apply R5StarDeliveryPrefixParents.flatMap_congr_mem
    intro pass _
    exact fupMoves_congr a b h hs pass
  have hFan : fanMoves a bay = fanMoves b bay :=
    fanMoves_congr a b h hs bay
  simp only [trunkMoves]
  rw [hPhases, hFup, hFan]

/-- Requested four-observable-fields interface. -/
theorem trunkMoves_eq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame)
    (bay : Fin 3) :
    trunkMoves a bay = trunkMoves b bay :=
  trunkMoves_eq_of_physicalProgramEq a b
    (physicalProgramEq_of_original a b hw hs hp hf) hs bay

end
end Tile.Section4.Round3.R5StarPhysicalTrunkEq

#check @Tile.Section4.Round3.R5StarPhysicalTrunkEq.trunkMoves_eq_of_physicalProgramEq
#print axioms Tile.Section4.Round3.R5StarPhysicalTrunkEq.trunkMoves_eq_of_physicalProgramEq
#print axioms Tile.Section4.Round3.R5StarPhysicalTrunkEq.trunkMoves_eq_of_original
