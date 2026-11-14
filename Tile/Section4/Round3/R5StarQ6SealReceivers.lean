/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6PeriodicReturnContact
import Tile.Section4.Round3.P5TRouteChainReceiver
import Tile.Section4.Round3.P5TChainPrivateWire
import Tile.Section4.U4.SeamRepairPrivateExclusion

/-!
# Whole-U* receivers of the CHAIN wires and the internal outputs of the odd seal

The periodic return hands its direct-return exit to the retained seal cap
(`R5StarQ6PeriodicReturnContact.positive_contact`, third alternative).  The retained odd seal
(`Q6StructuralSealLN`: the patched cap suffix, west, head and fork) is described by the typed
CHAIN wires of `P5TRouteChainTyped` (`sealInF`, `sealInW`, `sealOuts`), whose
combined-stock receivers are `P5TRouteChainReceiver.recv`.

* `core_chain_recv`: a framed closed CHAIN label inside a frozen frame of the Z10B core is
  presented only by a CHAIN role (working reset, periodic return, retained seal), in the query
  frame (odd stations and PROBE excluded by the private prefix, frames by closedness);
* `star_chain_recv`: **every U* receiver of a framed CHAIN wire is a framed CHAIN role**
  carrying that wire on the matching face (U5 by `R5StarChainPlatform.platform_core`, N by the
  DELAY query separation);
* `frame_mem_U5`, `frame_mem_star`: every framed seal role is installed (fixed by the seam
  repair through its private input face);
* `positive_contact_internal`: **every positive contact of a framed seal role with a U* tile is
  on its designated input face, or with the framed CHAIN role that `recv` names for the output
  wire (`ChainChild`), or across the PROBE launch output** (`(d, .launch) ∈ sealOuts r`), whose
  receivers are not CHAIN tiles and are treated separately.

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5StarQ6SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open DelayDepositRepairStock
open Tile.Section4.U4.SourceLabelGrammar (Closed)
open Tile.Section4.Round3.P5TChainPrivateClass (ChainCls chainHeads)
open Tile.Section4.Round3.R5StarQ6WorkingResetContact (frozen_closed_fibre N_no_head
  frozen_not_E return_closed)
open Tile.Section4.U4.OddStationPrivateExclusion (QueryHead)
open P5TRouteChainWire (W spellW launchS)
open P5TRouteChainTyped (ioT ioT_cases spellTile TW inF inW outs sealInF sealInW
  sealOuts sOutW sInW)
open P5TRouteChainReceiver (Node recv nodeTile nodeInF nodeInW output_target
  node_eq_of_receiver_face)
open Q6StructuralSealLN (Role Phase)

attribute [local irreducible] Inventory.stock Family.stock
  starInventory E N DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths
  DelayDepositRepairLabels.M P5SeamRepair.r5InventorySeam

/-- The CHAIN roles: working reset, periodic return, retained seal. -/
abbrev CRole := G1P5ChainStock.Role

/-- A seal role as a CHAIN role. -/
abbrev cr (r : Role) : CRole := .inr (.inr r)

/-! ## 1. CHAIN labels -/

/-- A CHAIN label is a private query head followed by a tail. -/
theorem query_of_chainCls {l : String} (h : ChainCls l) :
    ∃ q : QueryHead, ∃ tail, l = q.text ++ tail := by
  obtain ⟨hd, hh, t, ht⟩ := h
  have key : ∀ q : QueryHead, q.text.toList ++ t = l.toList →
      l = q.text ++ String.ofList t := by
    intro q hq
    calc l = String.ofList l.toList := (String.ofList_toList).symm
      _ = String.ofList (q.text.toList ++ t) := by rw [hq]
      _ = String.ofList q.text.toList ++ String.ofList t := String.ofList_append
      _ = q.text ++ String.ofList t := by rw [String.ofList_toList]
  simp only [chainHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨.workingReset, _, key .workingReset ht⟩
  · exact ⟨.periodicReturn, _, key .periodicReturn ht⟩
  · exact ⟨.directReturn, _, key .directReturn ht⟩
  · exact ⟨.oddSeal, _, key .oddSeal ht⟩

/-- A CHAIN label begins with `c43-r1-Q`. -/
theorem q_of_chainCls {l : String} (h : ChainCls l) : ∃ tail, l = "c43-r1-Q" ++ tail := by
  obtain ⟨q, tail, rfl⟩ := query_of_chainCls h
  exact ⟨q.qtail ++ tail, by rw [QueryHead.text_eq_qprefix, String.append_assoc]⟩

/-! ## 2. Core receivers of a CHAIN label -/

private theorem frozen_union_fibre (F G : Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (FrozenFrames.family j (F.union G)).fibre d port =
      (FrozenFrames.family j F).fibre d port ∪
        (FrozenFrames.family j G).fibre d port := by
  simp only [Family.fibre, FrozenFrames.stock_family, Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Every retained seal label is closed. -/
theorem seal_closed (u : PhysicalTile 3 String) (hu : u ∈ Q6StructuralSealLN.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff u).mp hu
  change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← P5TRouteChainTyped.spellW_sealW]
  exact P5TChainPrivateWire.wire_closed _

/-- **A framed closed CHAIN label inside a frozen frame of the Z10B core is presented only by
a CHAIN role, in the query frame.** -/
theorem core_chain_recv {j k : Fin 4} {D : Direction 3} {L : String} (hL : ChainCls L)
    (hc : Closed L) {x : PhysicalTile 3 String}
    (hx : x ∈ (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre D
      (some (FrozenFrames.label k L))) :
    ∃ r : CRole, x = FrozenFrames.tile k (G1P5ChainStock.faces r) ∧
      G1P5ChainStock.faces r ((turnJ k).symm D) = some L := by
  obtain ⟨q, tail, rfl⟩ := query_of_chainCls hL
  unfold Z10BStructuralCore.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [OddStationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, rfl⟩ :=
      frozen_closed_fibre R5StarQ6WorkingResetContact.family_closed hc hx
    obtain ⟨r, rfl, hr⟩ := (Q6StructuralWorkingReset.mem_fibre_iff _ _ u).mp hu
    exact ⟨.inl r, rfl, hr⟩
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre return_closed hc hx
    obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hu
    change u ∈ Q6StructuralReturn.recipe.family.stock at hs
    rw [Q6StructuralIndex.Recipe.family_stock] at hs
    obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff u).mp hs
    exact ⟨.inr (.inl r), rfl, hd⟩
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre seal_closed hc hx
    obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hu
    obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff u).mp hs
    exact ⟨.inr (.inr r), rfl, hd⟩
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      ProbePrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      ProbePrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- **Every U* receiver of a framed CHAIN wire is a framed CHAIN role** carrying the wire on
the unframed receiving face.  `y` is any installed producer of the framed wire (it fixes the
old-label side of the new-tile trichotomy). -/
theorem star_chain_recv (turn : Fin 4) (w : W) (hw : ChainCls (spellW w))
    (hH : DelayDepositQ6Foreign.Head (spellW w)) (y : PhysicalTile 3 String)
    (hy : y ∈ P5SeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (FrozenFrames.label turn (spellW w)))
    (D : Direction 3) (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x D = some (FrozenFrames.label turn (spellW w))) :
    ∃ r : CRole, x = FrozenFrames.tile turn (G1P5ChainStock.faces r) ∧
      G1P5ChainStock.faces r ((turnJ turn).symm D) = some (spellW w) := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := R5StarChainPlatform.platform_core turn _ hw D x hold hf
    exact core_chain_recv hw (P5TChainPrivateWire.wire_closed w) hj
  · exact absurd hf (N_no_head hH turn y hy dy hyl x hnew D)

/-! ## 3. The framed seal roles are installed -/

/-- The framed retained seal role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  FrozenFrames.tile turn (Q6StructuralSealLN.faces r)

theorem faces_mem_base (r : Role) : Q6StructuralSealLN.faces r ∈ Z10BStructural.base.stock := by
  rw [Z10BStructural.mem_base_stock]
  right; right
  rw [Z10BStructuralCore.coreFamily]
  simp only [Family.stock_union, Finset.mem_union]
  right; right; right; left
  exact (Q6StructuralSealLN.mem_stock_iff _).mpr ⟨r, rfl⟩

private theorem mem_of_family (I : Tile.Section4.U4.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Section4.U4.Inventory.mem_stock.mpr ⟨f, h⟩

/-- The designated input wire of a seal role is a CHAIN wire (never the reset entry or the
launch). -/
theorem sealInW_ne (r : Role) : sealInW r ≠ .resetEntry ∧ sealInW r ≠ .launch := by
  cases r with
  | cap i =>
    dsimp only [P5TRouteChainTyped.sealInW, P5TRouteChainTyped.sInW]
    split_ifs with h0 h1
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    · exact absurd h1 (by simp [Q6StructuralSealLN.capIndex])
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | west i =>
    dsimp only [P5TRouteChainTyped.sealInW, P5TRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | head i =>
    dsimp only [P5TRouteChainTyped.sealInW, P5TRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | fork => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem in_chain (r : Role) : ChainCls (spellW (sealInW r)) := by
  rcases P5TChainPrivateWire.wire_classification (sealInW r) with h | h | h
  · exact h
  · exact absurd h (sealInW_ne r).1
  · exact absurd h (sealInW_ne r).2

/-- Every seal role carries its input wire on its input face. -/
theorem input_face (r : Role) :
    Q6StructuralSealLN.faces r (sealInF r) = some (spellW (sealInW r)) :=
  P5TRouteChainReceiver.node_input (.role (cr r))

/-- The seam repair fixes every framed seal role (a private input face). -/
theorem frame_fixed (turn : Fin 4) (r : Role) :
    P5SeamRepair.seamRepairAll (frameRole turn r) = frameRole turn r := by
  obtain ⟨tail, ht⟩ := q_of_chainCls (in_chain r)
  apply SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ turn
    (turnJ turn (sealInF r)) tail
  rw [frameRole, tile_face, input_face, ht]
  rfl

/-- **Every framed seal role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ P5SeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((FrozenFrames.family turn Z10BStructural.base).map
      P5SeamRepair.seamRepairAll).stock := by
    rw [Family.stock_map]
    refine Finset.mem_image.mpr ⟨frameRole turn r, ?_, frame_fixed turn r⟩
    rw [FrozenFrames.stock_family]
    exact Finset.mem_image_of_mem _ (faces_mem_base r)
  unfold P5SeamRepair.r5InventorySeam
  exact mem_of_family (P5SeamRepair.mapInventory P5SeamRepair.seamRepairAll
    R5Inventory.r5Inventory) (R5Inventory.Fam.z10b turn) _ h

/-- **Every framed seal role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ starInventory.stock := by
  refine old_mem_star _ (frame_mem_U5 turn r) (frozen_not_E _ ?_ turn)
  intro d l h
  change (Q6StructuralSealLN.typedFaces r d).map Q6StructuralSealLN.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact DelayDepositQ6Foreign.seal_port_head p

/-! ## 4. The internal outputs -/

theorem sOutW_ne (p : Phase) (j : Fin (Q6StructuralSealLN.points p).length) :
    sOutW p j ≠ .resetEntry := by
  unfold P5TRouteChainTyped.sOutW
  split_ifs
  · intro h; cases h
  · cases p <;> (intro h; cases h)

/-- No seal output is the public reset entry. -/
theorem out_ne_reset (r : Role) {o : Direction 3} {w : W} (h : (o, w) ∈ sealOuts r) :
    w ≠ .resetEntry := by
  cases r with
  | cap i =>
    simp only [sealOuts, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]; exact sOutW_ne _ _
  | west i =>
    simp only [sealOuts, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]; exact sOutW_ne _ _
  | head i =>
    simp only [sealOuts, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]; exact sOutW_ne _ _
  | fork =>
    simp only [sealOuts, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)

/-- A framed CHAIN role whose designated input is the given face. -/
def ChainChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : CRole, x = FrozenFrames.tile turn (G1P5ChainStock.faces r) ∧
    turnJ turn (inF r) = d

/-- **Whole-U* outgoing law of every framed seal role, internal part.** Every positive contact
of a framed retained seal role with a tile of U* is on its designated input face, or with a
framed CHAIN role whose designated input is the opposite face, or across a PROBE launch
output of the role. -/
theorem positive_contact_internal (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (frameRole turn r) x e) :
    e = turnJ turn (sealInF r) ∨ ChainChild turn x e.opposite ∨
      ∃ d, e = turnJ turn d ∧ (d, W.launch) ∈ sealOuts r := by
  obtain ⟨g, hu, hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn d).opposite = some (FrozenFrames.label turn l) := hv
  have hH : DelayDepositQ6Foreign.Head l := by
    have hl2 := hl
    change (Q6StructuralSealLN.typedFaces r d).map Q6StructuralSealLN.spell = some l at hl2
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hl2
    exact DelayDepositQ6Foreign.seal_port_head p
  have hl' : spellTile (TW (cr r)) d = some l := by
    rw [← P5TRouteChainTyped.faces_eq]; exact hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl'
  rcases ioT_cases _ _ _ d w hw with ⟨hin, _⟩ | hout
  · exact Or.inl (by rw [hin]; rfl)
  · by_cases hL : w = .launch
    · subst hL
      exact Or.inr (Or.inr ⟨d, rfl, hout⟩)
    · right; left
      have hcls : ChainCls (spellW w) := by
        rcases P5TChainPrivateWire.wire_classification w with h | h | h
        · exact h
        · exact absurd h (out_ne_reset r hout)
        · exact absurd h hL
      have hy : frameRole turn r (turnJ turn d) = some (FrozenFrames.label turn (spellW w)) := by
        rw [frameRole, tile_face, hl]; rfl
      obtain ⟨r', rfl, hr'⟩ := star_chain_recv turn w hcls hH _ (frame_mem_U5 turn r) _ hy
        _ x hx hf
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hr'
      obtain ⟨q, hrecv, _, hdir⟩ := output_target hout
      have hq := node_eq_of_receiver_face (q' := .role r') hrecv (by rw [hdir]; exact hr')
      subst hq
      refine ⟨r', rfl, ?_⟩
      change inF r' = d.opposite at hdir
      rw [hdir, turnJ_opp]

end Tile.Section4.Round3.R5StarQ6SealReceivers

#print axioms Tile.Section4.Round3.R5StarQ6SealReceivers.core_chain_recv
#print axioms Tile.Section4.Round3.R5StarQ6SealReceivers.star_chain_recv
#print axioms Tile.Section4.Round3.R5StarQ6SealReceivers.frame_mem_star
#print axioms Tile.Section4.Round3.R5StarQ6SealReceivers.positive_contact_internal
