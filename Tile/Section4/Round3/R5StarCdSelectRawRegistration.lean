/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
an earlier draft: cp46 source-derived actual CD-last to initial SELECT registration.
Original source pin: 2c26ba1cc3c64d6ee6198f03bf630a27e21bbd8c.
Verified by the designated CHECK: EXIT0, errors0, sorry0, standard axioms,
9.55s. The whole actual child header and original registration are derived;
no current-child classifier, material cover or completion is assumed.
Total SourceRegistration remains open.
-/
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarSeamReification
import Tile.Section4.Round3.R5StarPredSeams
import Tile.Section4.Round3.R5StarRetContact
import Tile.Section4.Round3.R5StarStarTransfer
import Tile.Section4.Round3.GateClosed

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCdSelectRawRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource (NativeFrame)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

private def launchLabel (s : Fin 4) : String :=
  FrozenFrames.label (FrozenBgateSideFrames.totalFrame s 2)
    (FrozenBgateFrames.bfLaunch (FrozenBgateSideFrames.totalFrame s 2))

/-- The already installed singleton uses exactly the expected whole header. -/
private theorem table_header_eq (s : Fin 4) :
    R5NativeSelectClassifier.renderSelect (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s)) false
      ((R5FamNativeSelected2.evenTable (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s))).base.data.luTile
        (R5FamNativeSelected2.evenTable (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s))).selS) =
      R5StarSeamReification.cbpHeader (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s)) false 3 := by
  fin_cases s <;> rfl

/-- U* adds no receiver of this BF launch; the existing full-tile singleton
then determines all six child faces. Only four fixed side spellings reduce. -/
theorem star_gate_header (s : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ DelayDepositRepairStock.starInventory.stock)
    (face : t CDprimeStructural.zm = some (launchLabel s)) :
    t = R5StarSeamReification.cbpHeader
      (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s)) false 3 := by
  have h0 : (launchLabel s).toList[0]? = some 'c' := by
    fin_cases s <;> rfl
  have h7 : (launchLabel s).toList[7]? = some 'B' := by
    fin_cases s <;> rfl
  have member : t ∈ DelayDepositRepairStock.starInventory.fibre
      CDprimeStructural.zm (some (launchLabel s)) :=
    Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := R5StarStarTransfer.bf_star_fibre_subset_seam
    CDprimeStructural.zm (launchLabel s) h0 h7 member
  have fibre : P5SeamRepair.r5InventorySeam.fibre CDprimeStructural.zm
      (some (launchLabel s)) =
      {R5NativeSelectClassifier.renderSelect
        (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s)) false
        ((R5FamNativeSelected2.evenTable
          (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s))).base.data.luTile
          (R5FamNativeSelected2.evenTable
            (MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s))).selS)} :=
    GateClosed.repaired_gate_fibre s
  rw [table_header_eq s] at fibre
  rw [fibre] at old
  exact Finset.mem_singleton.mp old

/-- The gate has only its turned input and its vertical launch. This uses
the existing blank-face theorem, not an inventory enumeration. -/
private theorem gate_faces (s : Fin 4) (e : Direction 3)
    (live : FrozenBgateSideFrames.key s 2 e ≠ none) :
    e = CDprimeStructural.zp ∨ e = R5RetNativeJ.rotD 2 s CDprimeStructural.yp := by
  obtain ⟨d, rfl⟩ := R5StarRetContact.rotD_surjective 2 s e
  by_cases hz : d = CDprimeStructural.zp
  · subst d
    exact Or.inl (R5CdResidue.rotD_zp 2 s)
  by_cases hy : d = CDprimeStructural.yp
  · exact Or.inr (congrArg (R5RetNativeJ.rotD 2 s) hy)
  exact (live (R5CdResidue.key_blank 2 s d hz hy)).elim

private theorem frame_gate_input (origin : Position 3) (s : Fin 4) :
    nbr ((NativeFrame.mk origin (2 + s)).place (pos (-1) 1 0))
        (R5RetNativeJ.rotD 2 s CDprimeStructural.yp) =
      (NativeFrame.mk origin (2 + s)).place (pos (-1) 2 0) := by
  fin_cases s <;> funext axis <;> fin_cases axis <;>
    simp [NativeFrame.place, R5RetNativeJ.rotD, nbr, Position.translate,
      QuarterTurn.rotateDirection, QuarterTurn.rotateAxis, QuarterTurn.rotateSign,
      QuarterTurn.rotatePosition, QT.rhoPow, QT.rho, QT.comp,
      CDprimeStructural.yp, Direction.step, AxisSign.coefficient, AxisSign.opposite, Pi.single_apply,
      pos, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem frame_gate_launch (origin : Position 3) (s : Fin 4) :
    nbr ((NativeFrame.mk origin (2 + s)).place (pos (-1) 1 0)) CDprimeStructural.zp =
      (NativeFrame.mk origin (2 + s)).place (pos (-1) 1 1) := by
  fin_cases s <;> funext axis <;> fin_cases axis <;>
    simp [NativeFrame.place, nbr, Position.translate,
      QuarterTurn.rotatePosition, QT.rhoPow, QT.rho, QT.comp,
      CDprimeStructural.zp, Direction.step, AxisSign.coefficient, AxisSign.opposite, Pi.single_apply,
      pos, Matrix.vecHead, Matrix.vecTail] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

private theorem gate_move (r : ReceiverContext code) :
    R5CdNativeJ.gateJ (R5NativeBoardS.nativeCd r.side) (r.cdPlace hcode hseed) =
      ((r.selectFrame hcode hseed).place (pos (-1) 1 0),
        FrozenBgateSideFrames.key r.side 2) := by
  change (r.cdPlace hcode hseed
      (R5OutBtermLiftJ.P (((-1, 1, 0) : R5OutBtermLiftJ.Pt) + R5CdNativeJ.sh 0)),
      R5NativeBoardS.nativeCd r.side R5CdNativeJ.gateTile) = _
  rw [R5CdNativeJ.add_sh_zero, R5StarPredSeams.cdPlace_eq_select]
  apply Prod.ext rfl
  exact R5GateFibre3.fCS_gate r.side
    (R5NativeBoardS.konnPatch r.side (R5CdCoherence.spellCD 2 r.side))

private theorem stop_move (r : ReceiverContext code) :
    R5CdNativeJ.mapM (r.cdPlace hcode hseed) (R5NativeBoardS.nativeCd r.side)
      (R5CdNativeJ.toMove (R5CdNativeJ.sh 0)
        (((-1, 2, 0) : R5OutBtermLiftJ.Pt), R5CdNativeJ.RT.role CDprimeStructural.Role.stop)) =
      ((r.selectFrame hcode hseed).place (pos (-1) 2 0),
        R5NativeBoardS.nativeCd r.side (CDprimeStructural.sourceFaces .stop)) := by
  change (r.cdPlace hcode hseed
      (R5OutBtermLiftJ.P (((-1, 2, 0) : R5OutBtermLiftJ.Pt) + R5CdNativeJ.sh 0)),
      R5NativeBoardS.nativeCd r.side (CDprimeStructural.sourceFaces .stop)) = _
  rw [R5CdNativeJ.add_sh_zero, R5StarPredSeams.cdPlace_eq_select] <;> rfl

/-- The literal CD list ends in DSTOP, then the full installed side gate. -/
private theorem cd_tail (r : ReceiverContext code) :
    ∃ earlier : List R5StarOutgoingSource.StringMove,
      r.cdMoves hcode hseed = earlier ++
        [((r.selectFrame hcode hseed).place (pos (-1) 2 0),
          R5NativeBoardS.nativeCd r.side (CDprimeStructural.sourceFaces .stop)),
         ((r.selectFrame hcode hseed).place (pos (-1) 1 0),
          FrozenBgateSideFrames.key r.side 2)] := by
  refine ⟨((R5CdNativeJ.headPiece.map (R5CdNativeJ.toMove (R5CdNativeJ.sh r.cdWidth))) ++
      R5CdNativeJ.persM r.cdWidth).map
        (R5CdNativeJ.mapM (r.cdPlace hcode hseed) (R5NativeBoardS.nativeCd r.side)), ?_⟩
  simp only [ReceiverContext.cdMoves, R5CdNativeJ.cdFullJ, R5CdNativeJ.cdSchedJ,
    R5CdNativeJ.routeJ, R5CdNativeJ.bodyM, R5CdNativeJ.stopPiece,
    List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  rw [stop_move r, gate_move r] <;>
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem cd_terminal_node (r : ReceiverContext code)
    (i : Fin (r.cdMoves hcode hseed).length)
    (last : i.val + 1 = (r.cdMoves hcode hseed).length) :
    (r.cdMoves hcode hseed).get i =
      ((r.selectFrame hcode hseed).place (pos (-1) 1 0),
        FrozenBgateSideFrames.key r.side 2) := by
  obtain ⟨earlier, tail⟩ := cd_tail (hcode := hcode) (hseed := hseed) r
  have lastNode : (r.cdMoves hcode hseed).getLast? =
      some ((r.selectFrame hcode hseed).place (pos (-1) 1 0),
        FrozenBgateSideFrames.key r.side 2) := by
    rw [tail]
    exact R5StarPredSeams.getLast?_append_of _ _ rfl
  exact R5StarPredSeams.getElem_of_getLast? _ i.val i.isLt last lastNode

/-- The reverse gate contact returns to the actual CD prefix DSTOP cell. -/
theorem cd_input_mem_blocked (r : ReceiverContext code)
    (i : Fin (r.cdMoves hcode hseed).length)
    (last : i.val + 1 = (r.cdMoves hcode hseed).length) :
    (r.selectFrame hcode hseed).place (pos (-1) 2 0) ∈
      (AuthSource.receiver r (.cd i) : AuthSource code hcode hseed).Blk := by
  obtain ⟨earlier, tail⟩ := cd_tail (hcode := hcode) (hseed := hseed) r
  have len : (r.cdMoves hcode hseed).length = earlier.length + 2 := by
    rw [tail]
    simp
  have bound : earlier.length < (r.cdMoves hcode hseed).length := by omega
  have before : earlier.length < i.val := by omega
  have stop : ((r.cdMoves hcode hseed)[earlier.length]'bound).1 =
      (r.selectFrame hcode hseed).place (pos (-1) 2 0) := by
    have stopOption : (r.cdMoves hcode hseed)[earlier.length]? =
        some ((r.selectFrame hcode hseed).place (pos (-1) 2 0),
          R5NativeBoardS.nativeCd r.side (CDprimeStructural.sourceFaces .stop)) := by
      rw [tail]
      simp
    exact congrArg Prod.fst (Option.some.inj
      ((List.getElem?_eq_getElem bound).symm.trans stopOption))
  have member := R5StarBlockedOccupied.take_map_mem
    (g := Prod.fst) bound before
  rw [stop] at member
  exact List.mem_cons_of_mem _ (List.mem_append_right _ member)

variable {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Actual birth contact at a terminal CD gate determines the entire child
node. Blank faces and the blocked input eliminate all nonlaunch contacts. -/
theorem raw_cd_select_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hprev : (prevOf T c hc p hp).source = .receiver r (.cd i))
    (last : i.val + 1 = (r.cdMoves hcode hseed).length) :
    ((history.placement c).position, (history.placement c).tile) =
      ((r.selectFrame hcode hseed).place (pos (-1) 1 1),
        R5StarSeamReification.cbpHeader r.selectSide false 3) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    R5StarInteriorLift.birth_contact T c hc p hp hpar
  rw [hprev] at position positive fresh
  change (history.placement c).position =
    nbr ((r.cdMoves hcode hseed).get i).1 (raw.parent c).direction.opposite at position
  change 0 < bondStrength R5Platform.glue.interactionLaw
    ((r.cdMoves hcode hseed).get i).2 (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  rw [cd_terminal_node r i last] at position positive
  change 0 < R5Platform.glue.bond
    (FrozenBgateSideFrames.key r.side 2 (raw.parent c).direction.opposite)
    ((history.placement c).tile (raw.parent c).direction.opposite.opposite) at positive
  obtain ⟨label, parentFace, childFace, strength⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp positive
  have live : FrozenBgateSideFrames.key r.side 2 (raw.parent c).direction.opposite ≠ none := by
    rw [parentFace]
    exact Option.some_ne_none label
  rcases gate_faces r.side (raw.parent c).direction.opposite live with launch | input
  · have tile : (history.placement c).tile =
        R5StarSeamReification.cbpHeader r.selectSide false 3 := by
      rw [launch] at parentFace childFace
      have launchFace := R5CdResidue.key_zp 2 r.side
      have labelEq : label = launchLabel r.side :=
        Option.some.inj (parentFace.symm.trans launchFace)
      apply star_gate_header r.side (history.placement c).tile stock
      change (history.placement c).tile CDprimeStructural.zm = some label at childFace
      simpa only [labelEq] using childFace
    have place : (history.placement c).position =
        (r.selectFrame hcode hseed).place (pos (-1) 1 1) := by
      rw [position, launch]
      exact frame_gate_launch _ r.side
    exact Prod.ext place tile
  · exfalso
    apply fresh
    rw [position, input]
    have inputPosition :
        nbr ((r.selectFrame hcode hseed).place (pos (-1) 1 0))
            (R5RetNativeJ.rotD 2 r.side CDprimeStructural.yp) =
          (r.selectFrame hcode hseed).place (pos (-1) 2 0) :=
      frame_gate_input _ r.side
    rw [inputPosition]
    exact cd_input_mem_blocked r i last

/-- The requested actual CD-last → initial SELECT registration. The whole
child node is derived above; the existing seam lift supplies all bindings. -/
theorem raw_cd_select_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hprev : (prevOf T c hc p hp).source = .receiver r (.cd i))
    (last : i.val + 1 = (r.cdMoves hcode hseed).length) :
    R5StarSeamLifts.Admitted raw c (prevOf T c hc) := by
  obtain ⟨a, word, side, parity, frame, column, first, plain, expected⟩ :=
    R5StarSeamReification.s1EntryReification hcode hseed r
  have node := raw_cd_select_node raw T c hc p hp hpar r i hprev last
  exact R5StarSeamLifts.s1_lift raw c p hp (prevOf T c hc) hpar r i hprev last
    a word side parity frame column first plain (expected.trans node.symm)

end

#check @star_gate_header
#print axioms star_gate_header
#check @cd_terminal_node
#print axioms cd_terminal_node
#check @cd_input_mem_blocked
#print axioms cd_input_mem_blocked
#check @raw_cd_select_node
#print axioms raw_cd_select_node
#check @raw_cd_select_admitted
#print axioms raw_cd_select_admitted

end Tile.Section4.Round3.R5StarCdSelectRawRegistration
