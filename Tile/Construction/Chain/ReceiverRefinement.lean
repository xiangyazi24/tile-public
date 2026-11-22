/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.SealReceivers

/-!
# Exact receivers of original CHAIN output wires

The actual positive bond and its exact source output wire are retained.
The whole U* contact fibre and typed receiver uniqueness identify the complete
receiver tile. Indexed route order and blocked fork alternatives are separate
source geometry obligations; this module assumes no material cover.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ReceiverRefinement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped (Role outs)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeTile nodeInW nodeInF)
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Every original reset, return or seal role is installed in its exact frame. -/
theorem frame_role_mem_U5 (turn : Fin 4) (role : Role) :
    Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Passes.Lift.ChainStock.faces
        role) ∈
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rcases role with role | (role | role)
  · exact Tile.Construction.Prefix.WorkingResetContact.frame_mem_U5 turn role
  · exact Tile.Construction.Prefix.PeriodicReturnContact.frame_mem_U5 turn role
  · exact Tile.Construction.Prefix.SealReceivers.frame_mem_U5 turn role

/-- The existing source grammars give the query-separating head of every
nonblank original role face, without traversing an inventory. -/
theorem source_face_head (role : Role) (direction : Direction 3) (label : String)
    (face : Tile.Construction.Passes.Lift.ChainStock.faces role direction = some label) :
    Tile.Construction.Passes.Delay.DepositPrefixForeign.Head label := by
  rcases role with role | (role | role)
  · exact Tile.Construction.Passes.Delay.DepositPrefixForeign.reset_role_head role direction label
      face
  · change (Tile.Construction.Prefix.Return.typedFaces role direction).map
      Tile.Construction.Prefix.Return.spell = some label at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.return_port_head port
  · change (Tile.Construction.Prefix.SealLN.typedFaces role direction).map
      Tile.Construction.Prefix.SealLN.spell = some label at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact Tile.Construction.Passes.Delay.DepositPrefixForeign.seal_port_head port

/-- For a private original output wire, any whole-U* positive receiver is
the exact typed target node. The private-wire guard is an intrinsic output
branch condition; no receiver registration or material cover is assumed. -/
theorem private_output_receiver (turn : Fin 4) (role : Role)
    (direction : Direction 3) (wire : W)
    (privateWire : ChainCls (spellW wire))
    (sourceFace : Tile.Construction.Passes.Lift.ChainStock.faces role direction =
        some (spellW wire))
    (output : (direction, wire) ∈ outs role)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Passes.Lift.ChainStock.faces
          role)) tile
      (turnJ turn direction)) :
    ∃ target : Node, recv wire = some target ∧ nodeInW target = wire ∧
      nodeInF target = direction.opposite ∧
      tile = Tile.Construction.Frames.Frozen.tile turn (nodeTile target) := by
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have spelled : Tile.Construction.Frames.Frozen.tile turn
      (Tile.Construction.Passes.Lift.ChainStock.faces role)
      (turnJ turn direction) = some (Tile.Construction.Frames.Frozen.label turn (spellW wire)) := by
    rw [tile_face, sourceFace]
    rfl
  have matching : tile (turnJ turn direction).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (spellW wire)) :=
    childFace.trans (parentFace.symm.trans spelled)
  obtain ⟨receiver, tileEq, receiverFace⟩ := Tile.Construction.Prefix.SealReceivers.star_chain_recv
    turn wire privateWire (source_face_head role direction _ sourceFace)
    _ (frame_role_mem_U5 turn role) _ spelled _ tile stock matching
  rw [← turnJ_opp, Equiv.symm_apply_apply] at receiverFace
  obtain ⟨target, targetEq, targetWire, targetFace⟩ :=
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target output
  have same : (Node.role receiver) = target :=
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face targetEq (by
      rw [targetFace]
      exact receiverFace)
  refine ⟨target, targetEq, targetWire, targetFace, ?_⟩
  exact tileEq.trans (congrArg (fun node : Node => Tile.Construction.Frames.Frozen.tile turn
      (nodeTile node)) same)

/-- The completed-Q6 entry wire is an input only. This follows from the
original reset/return output constructors and the checked seal grammar. -/
theorem output_ne_reset (role : Role) (direction : Direction 3) (wire : W)
    (output : (direction, wire) ∈ outs role) : wire ≠ .resetEntry := by
  rcases role with (⟨phase, index⟩ | first) | (role | role)
  · change (direction, wire) ∈ [(Tile.Construction.Prefix.ProbeTailRouteChainTyped.rOutF phase
      index, Tile.Construction.Prefix.ProbeTailRouteChainTyped.rOutW phase index)] at output
    have same := (Prod.mk.inj (List.mem_singleton.mp output)).2
    rw [same]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.rOutW
    split_ifs
    · intro impossible
      cases impossible
    · cases phase <;> (intro impossible; cases impossible)
  · change (direction, wire) ∈
      [(Tile.Construction.Prefix.Return.zm, W.rLower first),
          (Tile.Construction.Prefix.Return.zp, W.rUpper)] at output
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at output
    rcases output with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [same] <;>
      (intro impossible; cases impossible)
  · change (direction, wire) ∈ Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts role
      at output
    cases role with
    | entrance index =>
      simp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_singleton,
          Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | middle index =>
      simp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_singleton,
          Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | terminal index =>
      simp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_singleton,
          Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | fork =>
      simp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_cons,
          List.not_mem_nil,
        or_false, Prod.mk.injEq] at output
      rcases output with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [same] <;>
        (intro impossible; cases impossible)
  · exact Tile.Construction.Prefix.SealReceivers.out_ne_reset role output

end

#print sig Tile.Construction.Chain.ReceiverRefinement.frame_role_mem_U5
#print axioms frame_role_mem_U5
#check @source_face_head
#print axioms source_face_head
#check @private_output_receiver
#print axioms private_output_receiver
#check @output_ne_reset
#print axioms output_ne_reset

end Tile.Construction.Chain.ReceiverRefinement
