/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarPredCell
import Tile.Section4.Round3.R5StarKeyedReturnContact
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarRetainedAlignKey
import Tile.Section4.Round3.R5StarOddAlignHeaderAndEntry
import Tile.Section4.Round3.R5StarSeamLifts
import Tile.Section4.Round3.R5StarKeyedReturnLinks
import Tile.Section4.Round3.R5StarTrunkTraces

/-!
# Actual terminal SELECT-return to initial dispatch raw registration

an earlier draft: repair 01 plus one closed-Boolean normalization passed development
CHECK20090 with the original public types and only standard axioms.
Task: TILE_RELATIVE_EXTENSION_LEAN_20261017, checkpoint 50.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
Feedback: 41100d9768d4d160b78aa86114c9005ab9f17f14.
Original source a3bd0b09be2e77ddd55a0e93826e8c5c9355ed88afa5ddab2a96b7a6d10ee701
failed native CHECK with nine diagnostics at unchanged default limits.
Accepted dependencies: checkpoint48 R5StarRetainedAlignKey at
bd300aa6413e2ae509848e9b96524b92cd9d2af9 and checkpoint49
R5StarOddAlignHeaderAndEntry at 1c9531e26a5395d53802fa6328fd566e28de88ba.
The development checker has mutable-dependency caveats; final exact source
and dependency acceptance remains the integrated build.

The public admission theorem retains exactly the original raw Tower, actual
parent registration and terminal SELECT-return hypotheses. It derives actual
forward contact, full child node and initial occurrence internally, then
consumes the existing s2_root_binding and s2_lift. No new premise is added.
-/

/- Consolidated source component: TerminalReturnGeometry.lean -/
/-!
# The original SELECT return's terminal node and blocked input neighbour

Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.

The final two moves are obtained by splitting the original headPiece.
The arbitrary-length return front is never enumerated. The full terminal
tile is the original spelled, frozen-frame head50 tile. No stock membership,
receiver classifier, physical child, current-node identity, or strengthened
source contract is assumed. Membership in source Blk is not a claim of
physical occupancy without the separate installed blocked-occupied theorem.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TerminalReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural (Key Port Role sourceFaces spell launchSpell zm zp)
open R5StarOutgoingSource (EntryRef NativeFrame StringMove)
open R5StarOutgoingSource.Dispatch (CbpExit)
open R5StarSource (SelectReturnRole AuthSource)

/-! ## The original list's two-entry suffix -/

/-- Only the final two literal head entries are exposed. The front is
the original headPiece front, not a replacement path or a generated table.
The final runs of headStep are two -x, seven -y, then one +z. -/
theorem headPiece_suffix :
    ∃ front : List (R5OutBtermLiftJ.Pt × R5OutBtermLiftJ.RT),
    R5OutBtermLiftJ.headPiece = front ++
      [(((0, 18, -1) : R5OutBtermLiftJ.Pt), R5OutBtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : R5OutBtermLiftJ.Pt), R5OutBtermLiftJ.RT.role (.head 50))] := by
  exact ⟨R5OutBtermLiftJ.headPiece.take 49, rfl⟩

theorem head49_move :
    R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 0)
      ((0, 18, -1), R5OutBtermLiftJ.RT.role (.head 49)) =
      (pos (-1) 18 (-1), sourceFaces (.head 49)) := by
  rfl

theorem head50_move :
    R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 0)
      ((0, 18, 0), R5OutBtermLiftJ.RT.role (.head 50)) =
      (pos (-1) 18 0, sourceFaces (.head 50)) := by
  rfl

/-- Every source return body has this exact whole-move suffix. The
parameter m and all of its preceding segments remain symbolic. -/
theorem bodyM_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), R5OutBtermLiftJ.bodyM m = front ++
      [(pos (-1) 18 (-1), sourceFaces (.head 49)),
       (pos (-1) 18 0, sourceFaces (.head 50))] := by
  obtain ⟨headPrefix, headSuffix⟩ := headPiece_suffix
  refine ⟨R5OutBtermLiftJ.tailPiece.map
      (R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh (m + 1))) ++
    ((R5OutBtermLiftJ.segPiece .first).map
      (R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh (m + 1))) ++
      (R5OutBtermLiftJ.segsM m ++ headPrefix.map
        (R5OutBtermLiftJ.toMove (R5OutBtermLiftJ.sh 0)))), ?_⟩
  unfold R5OutBtermLiftJ.bodyM
  rw [headSuffix, List.map_append]
  simp only [List.map_cons, List.map_nil, head49_move, head50_move, List.append_assoc]

private theorem suffix_last {α : Type} {l front : List α} {a b : α}
    (suffix : l = front ++ [a, b]) (i : Nat) (last : i + 1 = l.length) :
    (l[i]'(by omega)) = b := by
  subst l
  have hi : i = front.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at last
    omega
  rw [List.getElem_append_right (by omega)]
  have offset : i - front.length = 1 := by omega
  simp only [offset, List.getElem_cons_succ, List.getElem_cons_zero]

private theorem suffix_penultimate {α : Type} {l front : List α} {a b : α}
    (suffix : l = front ++ [a, b]) (i : Nat) (last : i + 1 = l.length) :
    0 < i ∧ (l[i - 1]'(by omega)) = a := by
  subst l
  have hi : i = front.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at last
    omega
  refine ⟨by omega, ?_⟩
  rw [List.getElem_append_right (by omega)]
  have hz : i - 1 - front.length = 0 := by omega
  simp only [hz, List.getElem_cons_zero]

def terminalTile (side : Fin 4) (odd : Bool) (key : Key) : PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (GlueLift.liftTile (spell side odd key) (sourceFaces (.head 50)))

def launchLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex side) (launchSpell side odd key)

def inputLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex side) (spell side odd key (.headEdge 49))

/-- Rendering the exact two-entry source suffix preserves both full tiles.
This does not reconstruct exit.key from any physical tile. -/
theorem return_moves_suffix (before : SelectReturnRole) (body : before.extra = false) :
    ∃ front : List StringMove, before.moves = front ++
      [(pos (-1) 18 (-1), FrozenFrames.tile (CBPElbow.cbpFrameIndex before.side)
          (GlueLift.liftTile (spell before.side before.odd before.exit.key)
            (sourceFaces (.head 49)))),
       (pos (-1) 18 0, terminalTile before.side before.odd before.exit.key)] := by
  obtain ⟨front, suffix⟩ := bodyM_suffix (before.word.bits.length - 1)
  refine ⟨front.map (fun m => (m.1,
    FrozenFrames.tile (CBPElbow.cbpFrameIndex before.side)
      (GlueLift.liftTile (spell before.side before.odd before.exit.key) m.2))), ?_⟩
  simp only [SelectReturnRole.moves, body, Bool.false_eq_true, if_false,
    CbpExit.returnMoves, suffix, List.map_append, List.map_cons, List.map_nil, terminalTile]

theorem terminal_localMove (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.localMove =
      (pos (-1) 18 0, terminalTile before.side before.odd before.exit.key) := by
  obtain ⟨front, suffix⟩ := return_moves_suffix before body
  change (before.moves[before.index.val]'before.index.isLt) = _
  exact suffix_last suffix before.index.val last

/-- Exact position and original whole tile of the actual source role. -/
theorem terminal_node (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    (before.position, before.tile) =
      (before.frame.place (pos (-1) 18 0),
       FrozenFrames.tile (CBPElbow.cbpFrameIndex before.side)
         (GlueLift.liftTile (spell before.side before.odd before.exit.key)
           (sourceFaces (.head 50)))) := by
  change (before.frame.place before.localMove.1, before.localMove.2) = _
  exact congrArg (fun m : StringMove => (before.frame.place m.1, m.2))
    (terminal_localMove before body last)

theorem terminal_predecessorLocal (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.predecessorLocal = pos (-1) 18 (-1) := by
  obtain ⟨front, suffix⟩ := return_moves_suffix before body
  obtain ⟨positive, previous⟩ := suffix_penultimate suffix before.index.val last
  unfold SelectReturnRole.predecessorLocal
  rw [dif_neg (by omega)]
  change (before.moves[before.index.val - 1]'_).1 = _
  rw [previous]

theorem terminal_predecessorPosition (before : SelectReturnRole)
    (body : before.extra = false) (last : before.index.val + 1 = before.moves.length) :
    before.predecessorPosition = before.frame.place (pos (-1) 18 (-1)) := by
  exact congrArg before.frame.place (terminal_predecessorLocal before body last)

/-! ## Vertical geometry in the actual native/frozen frame conventions -/

/-- Only the four frame definitions and the two vertical directions are
unfolded here; no source roles, rows, stock, or tile states are traversed. -/
theorem turn_vertical (j : Fin 4) (sign : AxisSign) :
    OwnedFrame.turnJ j ⟨2, sign⟩ = ⟨2, sign⟩ := by
  fin_cases j <;> cases sign <;> rfl

theorem pullback_vertical (j : Fin 4) (sign : AxisSign) :
    (OwnedFrame.turnJ j).symm ⟨2, sign⟩ = ⟨2, sign⟩ := by
  apply (OwnedFrame.turnJ j).injective
  rw [Equiv.apply_symm_apply, turn_vertical]

theorem pullback_eq_vertical (j : Fin 4) (sign : AxisSign) (d : Direction 3) :
    (OwnedFrame.turnJ j).symm d = ⟨2, sign⟩ ↔ d = ⟨2, sign⟩ := by
  constructor
  · intro h
    exact (OwnedFrame.turnJ j).symm.injective
      (h.trans (pullback_vertical j sign).symm)
  · intro h
    rw [h, pullback_vertical]

theorem terminal_inputFace (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) : before.inputFace = zm := by
  unfold SelectReturnRole.inputFace
  rw [terminal_localMove before body last, terminal_predecessorLocal before body last]
  change OwnedFrame.turnJ before.frame.turn zm = zm
  exact turn_vertical before.frame.turn .negative

theorem terminal_input_neighbour (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    nbr before.position zm = before.predecessorPosition := by
  have node := congrArg Prod.fst (terminal_node before body last)
  change before.position = before.frame.place (pos (-1) 18 0) at node
  rw [node, terminal_predecessorPosition before body last]
  calc
    nbr (before.frame.place (pos (-1) 18 0)) zm =
        before.frame.place (nbr (pos (-1) 18 0) zm) := by
      simpa only [turn_vertical] using
        R5StarKeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zm
    _ = before.frame.place (pos (-1) 18 (-1)) := by
      apply congrArg before.frame.place
      funext axis
      fin_cases axis <;> rfl

/-- The sole backward nonblank neighbour is the existing source predCell,
hence belongs to the existing Blk. No additional occupancy hypothesis is
introduced here. -/
theorem terminal_input_neighbour_mem_Blk
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    (before : SelectReturnRole) (choice : EntryRef) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    nbr before.position zm ∈
      (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
        before choice).Blk := by
  rw [terminal_input_neighbour before body last]
  exact R5StarPredCell.predCell_mem_Blk
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) before choice)

/-! ## The full terminal tile, with only its two vertical faces -/

theorem head50_faces (d : Direction 3) :
    sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  rfl

/-- The full frozen-frame tile equation, not merely the existence of a
forward label. Quarter turns preserve the two vertical directions. -/
theorem terminalTile_faces (side : Fin 4) (odd : Bool) (key : Key) (d : Direction 3) :
    terminalTile side odd key d =
      if d = zm then some (inputLabel side odd key)
      else if d = zp then some (launchLabel side odd key) else none := by
  unfold terminalTile
  rw [FrozenFrames.tile_apply, GlueLift.liftTile_apply, head50_faces]
  change ((if (OwnedFrame.turnJ (CBPElbow.cbpFrameIndex side)).symm d = zm
      then some (.headEdge 49)
      else if (OwnedFrame.turnJ (CBPElbow.cbpFrameIndex side)).symm d = zp
        then some .launch else none).map (spell side odd key)).map
      (FrozenFrames.label (CBPElbow.cbpFrameIndex side)) = _
  simp only [pullback_eq_vertical (CBPElbow.cbpFrameIndex side) .negative d,
    pullback_eq_vertical (CBPElbow.cbpFrameIndex side) .positive d]
  split_ifs <;> rfl

theorem terminal_faces (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (d : Direction 3) :
    before.tile d =
      if d = zm then some (inputLabel before.side before.odd before.exit.key)
      else if d = zp then some (launchLabel before.side before.odd before.exit.key)
      else none := by
  have tile := congrArg Prod.snd (terminal_node before body last)
  change before.tile = terminalTile before.side before.odd before.exit.key at tile
  rw [tile]
  exact terminalTile_faces before.side before.odd before.exit.key d

theorem terminal_nonblank_faces (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (d : Direction 3) (label : String)
    (face : before.tile d = some label) : d = zm ∨ d = zp := by
  rw [terminal_faces before body last d] at face
  split_ifs at face with hm hp
  · exact Or.inl hm
  · exact Or.inr hp

theorem terminal_launch (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.tile zp = some (launchLabel before.side before.odd before.exit.key) := by
  rw [terminal_faces before body last zp] <;> rfl

end Tile.Section4.Round3.R5TerminalReturnGeometry

-- Prepared audit requests only. None has been executed.
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.headPiece_suffix
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.bodyM_suffix
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.return_moves_suffix
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_localMove
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_node
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_predecessorLocal
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_predecessorPosition
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_inputFace
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_input_neighbour
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_input_neighbour_mem_Blk
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminalTile_faces
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_faces
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_nonblank_faces
#check @Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_launch
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.headPiece_suffix
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.bodyM_suffix
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.return_moves_suffix
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_localMove
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_node
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_predecessorLocal
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_predecessorPosition
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_inputFace
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_input_neighbour
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_input_neighbour_mem_Blk
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminalTile_faces
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_faces
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_nonblank_faces
#print axioms Tile.Section4.Round3.R5TerminalReturnGeometry.terminal_launch


/- Consolidated source component: ActualBirthNode.lean -/
/-!
# Actual SELECT-return launch contact and whole child node

Source-only draft pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
This component is consolidated after TerminalReturnGeometry.lean.
The last two imports are accepted checkpoint 48/49 canonical dependencies,
reported by feedback41100d9768d4d160b78aa86114c9005ab9f17f14.
This revised component has not been executed in the source-only repair lane.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural (zm zp launchSpell)
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource (EntryRef)
open R5TerminalReturnGeometry

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The positive actual birth contact can only use the terminal source's
forward +z face. The other nonblank face meets its existing blocked predCell.
The actual tile, direction, and position are retained from birth_contact. -/
theorem actual_child_contact (raw : RawSkeleton history) (n : Nat)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prevOf T c hc p hp).source = .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    (raw.parent c).direction.opposite = zp ∧
      (history.placement c).position = before.frame.place (pos (-1) 18 1) ∧
      (history.placement c).tile ∈ DelayDepositRepairStock.starInventory.stock ∧
      (history.placement c).tile zm = some (FrozenFrames.label
        (CBPElbow.cbpFrameIndex before.side) (launchSpell before.side false .align)) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    R5StarInteriorLift.birth_contact T c hc p hp hpar
  rw [hprev] at position positive fresh
  change (history.placement c).position =
    nbr before.position (raw.parent c).direction.opposite at position
  change 0 < R5Platform.glue.bond
    (before.tile (raw.parent c).direction.opposite)
    ((history.placement c).tile (raw.parent c).direction.opposite.opposite) at positive
  obtain ⟨label, parentFace, childFace, _strength⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp positive
  have forward : (raw.parent c).direction.opposite = zp := by
    rcases terminal_nonblank_faces before body terminal
      (raw.parent c).direction.opposite label parentFace with backward | forward
    · exfalso
      apply fresh
      rw [position, backward]
      exact terminal_input_neighbour_mem_Blk before oldChoice body terminal
    · exact forward
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  have even : before.odd = false :=
    (R5StarTowerOutputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  have align := R5StarRetainedAlignKey.retained_selectReturn_key_align
    raw n T c hc p hp before oldChoice hprev body terminal
  have labelEq : label = launchLabel before.side before.odd before.exit.key := by
    rw [forward] at parentFace
    exact Option.some.inj (parentFace.symm.trans (terminal_launch before body terminal))
  have face : (history.placement c).tile zm = some (FrozenFrames.label
      (CBPElbow.cbpFrameIndex before.side) (launchSpell before.side false .align)) := by
    rw [forward] at childFace
    change (history.placement c).tile zm = some label at childFace
    simpa only [labelEq, launchLabel, even, align] using childFace
  have place : (history.placement c).position =
      before.frame.place (pos (-1) 18 1) := by
    have node := congrArg Prod.fst (terminal_node before body terminal)
    change before.position = before.frame.place (pos (-1) 18 0) at node
    rw [position, forward, node]
    calc
      nbr (before.frame.place (pos (-1) 18 0)) zp =
          before.frame.place (nbr (pos (-1) 18 0) zp) := by
        simpa only [turn_vertical] using
          R5StarKeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zp
      _ = before.frame.place (pos (-1) 18 1) := by
        apply congrArg before.frame.place
        funext axis
        fin_cases axis <;> rfl
  exact ⟨forward, place, stock, face⟩

/-- The complete node of the actual child, using only the original raw
parent, registered terminal return, and actual Tower birth assumptions.
The whole-U* inverse is applied to the tile supplied by birth_contact. -/
theorem actual_child_node (raw : RawSkeleton history) (n : Nat)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prevOf T c hc p hp).source = .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    ((history.placement c).position, (history.placement c).tile) =
      (before.frame.place (pos (-1) 18 1),
        R5StarSeamReification.cbpHeader before.side true 0) := by
  obtain ⟨_direction, position, stock, face⟩ :=
    actual_child_contact raw n T c hc p hp hpar before oldChoice hprev body terminal
  exact Prod.ext position
    (R5StarOddAlignInventory.star_odd_align_header before.side
      (history.placement c).tile stock face)

end

end Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration

#check @Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.actual_child_contact
#check @Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.actual_child_node
#print axioms Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.actual_child_contact
#print axioms Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.actual_child_node


/- Consolidated source component: SelectReturnDispatchAssembly.lean -/
/-!
# Assembly fragment: the terminal SELECT return admits its first dispatch

The assembled module passed development CHECK20090.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.

Append this section after the internally derived actual_child_node theorem
in the consolidated R5StarSelectReturnDispatchRegistration module. This is
not a standalone import target and does not introduce actual_child_node as
an axiom or caller premise.

Required original imports include R5StarSeamLifts, R5StarKeyedReturnLinks,
and R5StarTrunkTraces. Accepted canonical dependencies are
R5StarRetainedAlignKey (checkpoint 48, bd300aa6413e2ae509848e9b96524b92cd9d2af9)
and R5StarOddAlignHeaderAndEntry (checkpoint 49,
1c9531e26a5395d53802fa6328fd566e28de88ba).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain
open R5StarOutgoingSource (EntryRef)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarSeamReification (cbpHeader)

/-- Every root's phase zero starts at the existing ALIGN start state.
This consumes the installed symbolic launch-data theorem; it does not
scan states, rows, or stock. -/
theorem initial_phaseStart_zero (root : Root) : root.phaseStart 0 = 0 := by
  change ((R5AlignChain.sideTable root.side (root.phaseParity 0)).phaseStart
    root.chosen.val 0).val = 0
  simp only [PassDriverSelect.BFTable.phaseStart, Nat.zero_le, if_true,
    PassDriverSelect.BFTable.alignS]
  exact (R5StarKeyedReturnLinks.launch_data root.side (root.phaseParity 0)).2.1

/-- The first dispatch LU is one z-step beyond the terminal return node,
in the original return's coordinates. No history fact is needed here. -/
theorem initial_phaseFrame_place (root : Root) :
    (root.phaseFrame 0).place (pos (-1) 1 1) =
      root.frame.place (pos (-1) 18 1) := by
  change (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) = _
  calc
    (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) =
        root.frame.place (pos 0 17 0 + pos (-1) 1 1) :=
      R5StarKeyedReturnLinks.shift_place _ _ _
    _ = root.frame.place (pos (-1) 18 1) := by
      congr 1
      funext axis
      fin_cases axis <;> rfl

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- S2 admission from the original corrected-tower and terminal-return
hypotheses. The actual child node is proved internally in this module.
The root, its prior binding, and its first occurrence are constructed
internally and kept in the same existential package throughout. -/
theorem select_return_dispatch_admitted
    (raw : RawSkeleton history) (n : ℕ) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (R5StarBirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    R5StarSeamLifts.Admitted raw c (R5StarBirthStep.prevOf T c hc) := by
  have hchild :
      ((history.placement c).position, (history.placement c).tile) =
        (before.frame.place (pos (-1) 18 1), cbpHeader before.side true 0) :=
    actual_child_node raw n T c hc p hp hpar before oldChoice hprev body terminal
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  have hodd : before.odd = false :=
    (R5StarTowerOutputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  obtain ⟨root, hword, hsender, hjob, hversion, hanchor, hside, hparity, hframe,
      _hcanonical, hselected⟩ :=
    R5StarSeamLifts.s2_root_binding raw n T c hc p hp before oldChoice hprev body terminal
  have hphaseParity : root.phaseParity 0 = true := by
    change Bool.not root.parity = true
    rw [hparity, hodd]
    decide
  obtain ⟨phase, column, a, hphase, hcolumn, hself, hparent, hpiece, hfirst, hpending,
      hmove⟩ :=
    R5InitialDispatchReification.initialDispatchReification root
      (.birth (history.rank c)) (.birth (history.rank p))
  have hnode : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile) := by
    calc
      (a.position, a.tile) =
          ((root.phaseFrame 0).place (pos (-1) 1 1),
            cbpHeader root.side (root.phaseParity 0) (root.phaseStart 0)) := hmove
      _ = (before.frame.place (pos (-1) 18 1), cbpHeader before.side true 0) := by
        rw [initial_phaseFrame_place, hframe, hphaseParity, initial_phaseStart_zero, hside]
      _ = ((history.placement c).position, (history.placement c).tile) := hchild.symm
  exact R5StarSeamLifts.s2_lift raw c p hp (R5StarBirthStep.prevOf T c hc) hpar
    before oldChoice hprev root a phase column
    (R5StarTrunkTraces.phaseTrace root phase column) hpiece body terminal
    hword hsender hjob hversion hanchor hside hparity hframe hphase hcolumn
    hfirst hpending hself hparent hnode hselected

end

end Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration

-- Prepared audit requests; not executed in the source-only lane.
#check @Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.initial_phaseStart_zero
#print axioms Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.initial_phaseStart_zero
#check @Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.initial_phaseFrame_place
#print axioms Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.initial_phaseFrame_place
#check @Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.select_return_dispatch_admitted
#print axioms Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration.select_return_dispatch_admitted
