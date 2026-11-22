/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.PredCell
import Tile.Construction.Return.KeyedReturnContact
import Tile.Construction.Select.InteriorLift
import Tile.Construction.Align.RetainedAlignKey
import Tile.Construction.Odd.AlignHeaderAndEntry
import Tile.Construction.Select.SeamLifts
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Transport.TrunkTraces

/-!
# Actual terminal SELECT-return to initial dispatch raw registration

an earlier draft: repair 01 plus one closed-Boolean normalization passed development
CHECK20090 with the original public types and only standard axioms.
Task: TILE_RELATIVE_EXTENSION_LEAN_20261017, checkpoint 50.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
Feedback: 41100d9768d4d160b78aa86114c9005ab9f17f14.
Original source a3bd0b09be2e77ddd55a0e93826e8c5c9355ed88afa5ddab2a96b7a6d10ee701
failed native CHECK with nine diagnostics at unchanged default limits.
Accepted dependencies: checkpoint48 Tile.Construction.Align.RetainedAlignKey at
bd300aa6413e2ae509848e9b96524b92cd9d2af9 and checkpoint49
Tile.Construction.Odd.AlignHeaderAndEntry at 1c9531e26a5395d53802fa6328fd566e28de88ba.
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

namespace Tile.Construction.Select.TerminalReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Construction.Family.SelectKeyedRoute (Key Port Role sourceFaces spell launchSpell zm zp)
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef NativeFrame StringMove)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)
open Tile.Construction.Prefix.Source (SelectReturnRole AuthSource)

/-! ## The original list's two-entry suffix -/

/-- Only the final two literal head entries are exposed. The front is
the original headPiece front, not a replacement path or a generated table.
The final runs of headStep are two -x, seven -y, then one +z. -/
theorem headPiece_suffix :
    ∃ front : List (Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
        Tile.Construction.Passes.Out.BtermLiftJ.RT),
    Tile.Construction.Passes.Out.BtermLiftJ.headPiece = front ++
      [(((0, 18, -1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
          Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
           Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50))] := by
  exact ⟨Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49, rfl⟩

theorem head49_move :
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      ((0, 18, -1), Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)) =
      (pos (-1) 18 (-1), sourceFaces (.head 49)) := by
  rfl

theorem head50_move :
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      ((0, 18, 0), Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50)) =
      (pos (-1) 18 0, sourceFaces (.head 50)) := by
  rfl

/-- Every source return body has this exact whole-move suffix. The
parameter m and all of its preceding segments remain symbolic. -/
theorem bodyM_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), Tile.Construction.Passes.Out.BtermLiftJ.bodyM m = front ++
      [(pos (-1) 18 (-1), sourceFaces (.head 49)),
       (pos (-1) 18 0, sourceFaces (.head 50))] := by
  obtain ⟨headPrefix, headSuffix⟩ := headPiece_suffix
  refine ⟨Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m + 1))) ++
    ((Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first).map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m + 1))) ++
      (Tile.Construction.Passes.Out.BtermLiftJ.segsM m ++ headPrefix.map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
            0)))), ?_⟩
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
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
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (spell side odd key) (sourceFaces (.head 50)))

def launchLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side odd key)

def inputLabel (side : Fin 4) (odd : Bool) (key : Key) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (spell side odd key (.headEdge 49))

/-- Rendering the exact two-entry source suffix preserves both full tiles.
This does not reconstruct exit.key from any physical tile. -/
theorem return_moves_suffix (before : SelectReturnRole) (body : before.extra = false) :
    ∃ front : List StringMove, before.moves = front ++
      [(pos (-1) 18 (-1), Tile.Construction.Frames.Frozen.tile
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
          (GlueLift.liftTile (spell before.side before.odd before.exit.key)
            (sourceFaces (.head 49)))),
       (pos (-1) 18 0, terminalTile before.side before.odd before.exit.key)] := by
  obtain ⟨front, suffix⟩ := bodyM_suffix (before.word.bits.length - 1)
  refine ⟨front.map (fun m => (m.1,
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        before.side)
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
       Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
           before.side)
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
    Tile.Construction.Family.OwnedFrame.turnJ j ⟨2, sign⟩ = ⟨2, sign⟩ := by
  fin_cases j <;> cases sign <;> rfl

theorem pullback_vertical (j : Fin 4) (sign : AxisSign) :
    (Tile.Construction.Family.OwnedFrame.turnJ j).symm ⟨2, sign⟩ = ⟨2, sign⟩ := by
  apply (Tile.Construction.Family.OwnedFrame.turnJ j).injective
  rw [Equiv.apply_symm_apply, turn_vertical]

theorem pullback_eq_vertical (j : Fin 4) (sign : AxisSign) (d : Direction 3) :
    (Tile.Construction.Family.OwnedFrame.turnJ j).symm d = ⟨2, sign⟩ ↔ d = ⟨2, sign⟩ := by
  constructor
  · intro h
    exact (Tile.Construction.Family.OwnedFrame.turnJ j).symm.injective
      (h.trans (pullback_vertical j sign).symm)
  · intro h
    rw [h, pullback_vertical]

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
        Tile.Construction.Return.KeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zm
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
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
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
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, head50_faces]
  change ((if (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)).symm d = zm
      then some (.headEdge 49)
      else if (Tile.Construction.Family.OwnedFrame.turnJ
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)).symm d = zp
        then some .launch else none).map (spell side odd key)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) = _
  simp only [pullback_eq_vertical (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) .negative
      d,
    pullback_eq_vertical (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) .positive d]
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

end Tile.Construction.Select.TerminalReturnGeometry

-- Prepared audit requests only. None has been executed.
#check @Tile.Construction.Select.TerminalReturnGeometry.headPiece_suffix
#check @Tile.Construction.Select.TerminalReturnGeometry.bodyM_suffix
#check @Tile.Construction.Select.TerminalReturnGeometry.return_moves_suffix
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_localMove
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_node
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_predecessorLocal
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_predecessorPosition
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_input_neighbour
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_input_neighbour_mem_Blk
#check @Tile.Construction.Select.TerminalReturnGeometry.terminalTile_faces
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_faces
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_nonblank_faces
#check @Tile.Construction.Select.TerminalReturnGeometry.terminal_launch
#print axioms Tile.Construction.Select.TerminalReturnGeometry.headPiece_suffix
#print axioms Tile.Construction.Select.TerminalReturnGeometry.bodyM_suffix
#print axioms Tile.Construction.Select.TerminalReturnGeometry.return_moves_suffix
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_localMove
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_node
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_predecessorLocal
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_predecessorPosition
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_input_neighbour
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_input_neighbour_mem_Blk
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminalTile_faces
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_faces
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_nonblank_faces
#print axioms Tile.Construction.Select.TerminalReturnGeometry.terminal_launch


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

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Family.SelectKeyedRoute (zm zp launchSpell)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
open Tile.Construction.Select.TerminalReturnGeometry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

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
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
            (launchSpell before.side false .align)) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
  rw [hprev] at position positive fresh
  change (history.placement c).position =
    nbr before.position (raw.parent c).direction.opposite at position
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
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
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  have align := Tile.Construction.Align.RetainedAlignKey.retained_selectReturn_key_align
    raw n T c hc p hp before oldChoice hprev body terminal
  have labelEq : label = launchLabel before.side before.odd before.exit.key := by
    rw [forward] at parentFace
    exact Option.some.inj (parentFace.symm.trans (terminal_launch before body terminal))
  have face : (history.placement c).tile zm = some (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
          (launchSpell before.side false .align)) := by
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
          Tile.Construction.Return.KeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zp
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
        Tile.Construction.Select.SeamReification.cbpHeader before.side true 0) := by
  obtain ⟨_direction, position, stock, face⟩ :=
    actual_child_contact raw n T c hc p hp hpar before oldChoice hprev body terminal
  exact Prod.ext position
    (Tile.Construction.Odd.AlignInventory.star_odd_align_header before.side
      (history.placement c).tile stock face)

end

end Tile.Construction.Select.ReturnDispatchRegistration

#check @Tile.Construction.Select.ReturnDispatchRegistration.actual_child_contact
#check @Tile.Construction.Select.ReturnDispatchRegistration.actual_child_node
#print axioms Tile.Construction.Select.ReturnDispatchRegistration.actual_child_contact
#print axioms Tile.Construction.Select.ReturnDispatchRegistration.actual_child_node


/- Consolidated source component: SelectReturnDispatchAssembly.lean -/
/-!
# Assembly fragment: the terminal SELECT return admits its first dispatch

The assembled module passed development CHECK20090.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.

Append this section after the internally derived actual_child_node theorem
in the consolidated Tile.Construction.Select.ReturnDispatchRegistration module. This is
not a standalone import target and does not introduce actual_child_node as
an axiom or caller premise.

Required original imports include Tile.Construction.Select.SeamLifts,
Tile.Construction.Return.KeyedReturnLinks, and Tile.Construction.Transport.TrunkTraces. Accepted
canonical dependencies are Tile.Construction.Align.RetainedAlignKey (checkpoint 48,
bd300aa6413e2ae509848e9b96524b92cd9d2af9) and Tile.Construction.Odd.AlignHeaderAndEntry (checkpoint
49, 1c9531e26a5395d53802fa6328fd566e28de88ba).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Select.SeamReification (cbpHeader)

/-- Every root's phase zero starts at the existing ALIGN start state.
This consumes the installed symbolic launch-data theorem; it does not
scan states, rows, or stock. -/
theorem initial_phaseStart_zero (root : Root) : root.phaseStart 0 = 0 := by
  change ((Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity 0)).phaseStart
    root.chosen.val 0).val = 0
  simp only [Tile.Construction.Select.Select.BFTable.phaseStart, Nat.zero_le, if_true,
    Tile.Construction.Select.Select.BFTable.alignS]
  exact (Tile.Construction.Return.KeyedReturnLinks.launch_data root.side (root.phaseParity 0)).2.1

/-- The first dispatch LU is one z-step beyond the terminal return node,
in the original return's coordinates. No history fact is needed here. -/
theorem initial_phaseFrame_place (root : Root) :
    (root.phaseFrame 0).place (pos (-1) 1 1) =
      root.frame.place (pos (-1) 18 1) := by
  change (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) = _
  calc
    (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) =
        root.frame.place (pos 0 17 0 + pos (-1) 1 1) :=
      Tile.Construction.Return.KeyedReturnLinks.shift_place _ _ _
    _ = root.frame.place (pos (-1) 18 1) := by
      congr 1
      funext axis
      fin_cases axis <;> rfl

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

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
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
        hc) := by
  have hchild :
      ((history.placement c).position, (history.placement c).tile) =
        (before.frame.place (pos (-1) 18 1), cbpHeader before.side true 0) :=
    actual_child_node raw n T c hc p hp hpar before oldChoice hprev body terminal
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  have hodd : before.odd = false :=
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  obtain ⟨root, hword, hsender, hjob, hversion, hanchor, hside, hparity, hframe,
      _hcanonical, hselected⟩ :=
    Tile.Construction.Select.SeamLifts.s2_root_binding raw n T c hc p hp before oldChoice hprev body
        terminal
  have hphaseParity : root.phaseParity 0 = true := by
    change Bool.not root.parity = true
    rw [hparity, hodd]
    decide
  obtain ⟨phase, column, a, hphase, hcolumn, hself, hparent, hpiece, hfirst, hpending,
      hmove⟩ :=
    Tile.Construction.Odd.InitialDispatchReification.initialDispatchReification root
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
  exact Tile.Construction.Select.SeamLifts.s2_lift raw c p hp
      (Tile.Construction.Tower.BirthStep.prevOf T c hc) hpar
    before oldChoice hprev root a phase column
    (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase column) hpiece body terminal
    hword hsender hjob hversion hanchor hside hparity hframe hphase hcolumn
    hfirst hpending hself hparent hnode hselected

end

end Tile.Construction.Select.ReturnDispatchRegistration

-- Prepared audit requests; not executed in the source-only lane.
#check @Tile.Construction.Select.ReturnDispatchRegistration.initial_phaseStart_zero
#print axioms Tile.Construction.Select.ReturnDispatchRegistration.initial_phaseStart_zero
#check @Tile.Construction.Select.ReturnDispatchRegistration.initial_phaseFrame_place
#print axioms Tile.Construction.Select.ReturnDispatchRegistration.initial_phaseFrame_place
#check @Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted
#print axioms Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted
