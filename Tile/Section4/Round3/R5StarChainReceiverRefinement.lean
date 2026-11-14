/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6SealReceivers

/-!
# Exact receivers of original CHAIN output wires

The actual positive bond and its exact source output wire are retained.
The whole U* contact fibre and typed receiver uniqueness identify the complete
receiver tile. Indexed route order and blocked fork alternatives are separate
source geometry obligations; this module assumes no material cover.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarChainReceiverRefinement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TRouteChainWire (W spellW)
open P5TRouteChainTyped (Role outs)
open P5TRouteChainReceiver (Node recv nodeTile nodeInW nodeInF)
open P5TChainPrivateClass (ChainCls)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N

/-- Every original reset, return or seal role is installed in its exact frame. -/
theorem frame_role_mem_U5 (turn : Fin 4) (role : Role) :
    FrozenFrames.tile turn (G1P5ChainStock.faces role) ∈
      P5SeamRepair.r5InventorySeam.stock := by
  rcases role with role | (role | role)
  · exact R5StarQ6WorkingResetContact.frame_mem_U5 turn role
  · exact R5StarQ6PeriodicReturnContact.frame_mem_U5 turn role
  · exact R5StarQ6SealReceivers.frame_mem_U5 turn role

/-- The existing source grammars give the query-separating head of every
nonblank original role face, without traversing an inventory. -/
theorem source_face_head (role : Role) (direction : Direction 3) (label : String)
    (face : G1P5ChainStock.faces role direction = some label) :
    DelayDepositQ6Foreign.Head label := by
  rcases role with role | (role | role)
  · exact DelayDepositQ6Foreign.reset_role_head role direction label face
  · change (Q6StructuralReturn.typedFaces role direction).map
      Q6StructuralReturn.spell = some label at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact DelayDepositQ6Foreign.return_port_head port
  · change (Q6StructuralSealLN.typedFaces role direction).map
      Q6StructuralSealLN.spell = some label at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact DelayDepositQ6Foreign.seal_port_head port

/-- For a private original output wire, any whole-U* positive receiver is
the exact typed target node. The private-wire guard is an intrinsic output
branch condition; no receiver registration or material cover is assumed. -/
theorem private_output_receiver (turn : Fin 4) (role : Role)
    (direction : Direction 3) (wire : W)
    (privateWire : ChainCls (spellW wire))
    (sourceFace : G1P5ChainStock.faces role direction = some (spellW wire))
    (output : (direction, wire) ∈ outs role)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (G1P5ChainStock.faces role)) tile
      (turnJ turn direction)) :
    ∃ target : Node, recv wire = some target ∧ nodeInW target = wire ∧
      nodeInF target = direction.opposite ∧
      tile = FrozenFrames.tile turn (nodeTile target) := by
  obtain ⟨label, parentFace, childFace⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ positive
  have spelled : FrozenFrames.tile turn (G1P5ChainStock.faces role)
      (turnJ turn direction) = some (FrozenFrames.label turn (spellW wire)) := by
    rw [tile_face, sourceFace]
    rfl
  have matching : tile (turnJ turn direction).opposite =
      some (FrozenFrames.label turn (spellW wire)) :=
    childFace.trans (parentFace.symm.trans spelled)
  obtain ⟨receiver, tileEq, receiverFace⟩ := R5StarQ6SealReceivers.star_chain_recv
    turn wire privateWire (source_face_head role direction _ sourceFace)
    _ (frame_role_mem_U5 turn role) _ spelled _ tile stock matching
  rw [← turnJ_opp, Equiv.symm_apply_apply] at receiverFace
  obtain ⟨target, targetEq, targetWire, targetFace⟩ :=
    P5TRouteChainReceiver.output_target output
  have same : (Node.role receiver) = target :=
    P5TRouteChainReceiver.node_eq_of_receiver_face targetEq (by
      rw [targetFace]
      exact receiverFace)
  refine ⟨target, targetEq, targetWire, targetFace, ?_⟩
  exact tileEq.trans (congrArg (fun node : Node => FrozenFrames.tile turn (nodeTile node)) same)

/-- The completed-Q6 entry wire is an input only. This follows from the
original reset/return output constructors and the checked seal grammar. -/
theorem output_ne_reset (role : Role) (direction : Direction 3) (wire : W)
    (output : (direction, wire) ∈ outs role) : wire ≠ .resetEntry := by
  rcases role with (⟨phase, index⟩ | first) | (role | role)
  · change (direction, wire) ∈ [(P5TRouteChainTyped.rOutF phase index, P5TRouteChainTyped.rOutW phase index)] at output
    have same := (Prod.mk.inj (List.mem_singleton.mp output)).2
    rw [same]
    unfold P5TRouteChainTyped.rOutW
    split_ifs
    · intro impossible
      cases impossible
    · cases phase <;> (intro impossible; cases impossible)
  · change (direction, wire) ∈
      [(Q6StructuralReturn.zm, W.rLower first), (Q6StructuralReturn.zp, W.rUpper)] at output
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at output
    rcases output with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [same] <;>
      (intro impossible; cases impossible)
  · change (direction, wire) ∈ P5TRouteChainTyped.retOuts role at output
    cases role with
    | entrance index =>
      simp only [P5TRouteChainTyped.retOuts, List.mem_singleton, Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | middle index =>
      simp only [P5TRouteChainTyped.retOuts, List.mem_singleton, Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | terminal index =>
      simp only [P5TRouteChainTyped.retOuts, List.mem_singleton, Prod.mk.injEq] at output
      rw [output.2]
      split_ifs <;> (intro impossible; cases impossible)
    | fork =>
      simp only [P5TRouteChainTyped.retOuts, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at output
      rcases output with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [same] <;>
        (intro impossible; cases impossible)
  · exact R5StarQ6SealReceivers.out_ne_reset role output

/-- Complete whole-U* contact refinement preserving the original output
wire and target node. Only the original designated input and final launch
are separate alternatives; every private output has its exact whole tile. -/
theorem positive_contact_refined (turn : Fin 4) (role : Role)
    (tile : PhysicalTile 3 String) (direction : Direction 3)
    (stock : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (G1P5ChainStock.faces role)) tile direction) :
    direction = turnJ turn (P5TRouteChainTyped.inF role) ∨
    ∃ (unframed : Direction 3) (wire : W), direction = turnJ turn unframed ∧
      (unframed, wire) ∈ outs role ∧
      (wire = .launch ∨ ∃ target : Node, recv wire = some target ∧
        nodeInW target = wire ∧ nodeInF target = unframed.opposite ∧
        tile = FrozenFrames.tile turn (nodeTile target)) := by
  obtain ⟨label, parentFace, _⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ positive
  obtain ⟨unframed, rfl⟩ : ∃ unframed : Direction 3,
      direction = turnJ turn unframed := ⟨(turnJ turn).symm direction, by simp⟩
  rw [tile_face] at parentFace
  obtain ⟨label, sourceFace, _⟩ := Option.map_eq_some_iff.mp parentFace
  have mappedFace : (P5TRouteChainTyped.TW role unframed).map spellW = some label := by
    change P5TRouteChainTyped.spellTile (P5TRouteChainTyped.TW role) unframed = some label
    rw [← P5TRouteChainTyped.faces_eq]
    exact sourceFace
  obtain ⟨wire, wireFace, rfl⟩ := Option.map_eq_some_iff.mp mappedFace
  change P5TRouteChainTyped.ioT (P5TRouteChainTyped.inF role)
    (P5TRouteChainTyped.inW role) (outs role) unframed = some wire at wireFace
  rcases P5TRouteChainTyped.ioT_cases _ _ _ _ _ wireFace with
      ⟨input, _⟩ | output
  · exact Or.inl (congrArg (turnJ turn) input)
  · right
    refine ⟨unframed, wire, rfl, output, ?_⟩
    by_cases launch : wire = .launch
    · exact Or.inl launch
    · right
      have privateWire : ChainCls (spellW wire) := by
        rcases P5TChainPrivateWire.wire_classification wire with privateWire | reset | final
        · exact privateWire
        · exact (output_ne_reset role unframed wire output reset).elim
        · exact (launch final).elim
      exact private_output_receiver turn role unframed wire privateWire sourceFace output tile stock positive

end

#print sig Tile.Section4.Round3.R5StarChainReceiverRefinement.frame_role_mem_U5
#print axioms frame_role_mem_U5
#check @source_face_head
#print axioms source_face_head
#check @private_output_receiver
#print axioms private_output_receiver
#check @output_ne_reset
#print axioms output_ne_reset
#check @positive_contact_refined
#print axioms positive_contact_refined

end Tile.Section4.Round3.R5StarChainReceiverRefinement
