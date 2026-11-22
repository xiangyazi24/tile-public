/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.PeriodicReturnContact
import Tile.Construction.Prefix.ProbeTailRouteChainReceiver
import Tile.Construction.Prefix.ProbeTailChainPrivateWire
import Tile.Construction.Probe.SeamRepairPrivateExclusion

/-!
# Whole-U* receivers of the CHAIN wires and the internal outputs of the odd seal

The periodic return hands its direct-return exit to the retained seal cap
(`Tile.Construction.Prefix.PeriodicReturnContact.positive_contact`, third alternative).  The
retained odd seal (`Tile.Construction.Prefix.SealLN`: the patched cap suffix, west, head and fork)
is described by the typed CHAIN wires of `Tile.Construction.Prefix.ProbeTailRouteChainTyped`
(`sealInF`, `sealInW`, `sealOuts`), whose combined-stock receivers are
`Tile.Construction.Prefix.ProbeTailRouteChainReceiver.recv`.

* `core_chain_recv`: a framed closed CHAIN label inside a frozen frame of the Z10B core is
  presented only by a CHAIN role (working reset, periodic return, retained seal), in the query
  frame (odd stations and PROBE excluded by the private prefix, frames by closedness);
* `star_chain_recv`: **every U* receiver of a framed CHAIN wire is a framed CHAIN role**
  carrying that wire on the matching face (U5 by `Tile.Construction.Chain.Platform.platform_core`, N
  by the DELAY query separation);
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

namespace Tile.Construction.Prefix.SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Labels.SourceLabelGrammar (Closed)
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)
open Tile.Construction.Prefix.WorkingResetContact (frozen_closed_fibre N_no_head
  frozen_not_E return_closed)
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped
    (ioT ioT_cases spellTile TW inF inW outs sealInF sealInW
  sealOuts sOutW sInW)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver
    (Node recv nodeTile nodeInF nodeInW output_target
  node_eq_of_receiver_face)
open Tile.Construction.Prefix.SealLN (Role Phase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The CHAIN roles: working reset, periodic return, retained seal. -/
abbrev CRole := Tile.Construction.Passes.Lift.ChainStock.Role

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

private theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Every retained seal label is closed. -/
theorem seal_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.SealLN.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff u).mp hu
  change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← Tile.Construction.Prefix.ProbeTailRouteChainTyped.spellW_sealW]
  exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed _

/-- **A framed closed CHAIN label inside a frozen frame of the Z10B core is presented only by
a CHAIN role, in the query frame.** -/
theorem core_chain_recv {j k : Fin 4} {D : Direction 3} {L : String} (hL : ChainCls L)
    (hc : Closed L) {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L))) :
    ∃ r : CRole, x = Tile.Construction.Frames.Frozen.tile k
        (Tile.Construction.Passes.Lift.ChainStock.faces r) ∧
      Tile.Construction.Passes.Lift.ChainStock.faces r ((turnJ k).symm D) = some L := by
  obtain ⟨q, tail, rfl⟩ := query_of_chainCls hL
  unfold Tile.Construction.FrameZero.Core.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [Tile.Construction.Odd.StationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, rfl⟩ :=
      frozen_closed_fibre Tile.Construction.Prefix.WorkingResetContact.family_closed hc hx
    obtain ⟨r, rfl, hr⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff _ _ u).mp hu
    exact ⟨.inl r, rfl, hr⟩
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre return_closed hc hx
    obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
    change u ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hs
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hs
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff u).mp hs
    exact ⟨.inr (.inl r), rfl, hd⟩
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre seal_closed hc hx
    obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff u).mp hs
    exact ⟨.inr (.inr r), rfl, hd⟩
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      Tile.Construction.Probe.PrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- **Every U* receiver of a framed CHAIN wire is a framed CHAIN role** carrying the wire on
the unframed receiving face.  `y` is any installed producer of the framed wire (it fixes the
old-label side of the new-tile trichotomy). -/
theorem star_chain_recv (turn : Fin 4) (w : W) (hw : ChainCls (spellW w))
    (hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head (spellW w))
        (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn (spellW w)))
    (D : Direction 3) (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x D = some (Tile.Construction.Frames.Frozen.label turn (spellW w))) :
    ∃ r : CRole, x = Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Passes.Lift.ChainStock.faces r) ∧
      Tile.Construction.Passes.Lift.ChainStock.faces r ((turnJ turn).symm D) = some (spellW w) := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := Tile.Construction.Chain.Platform.platform_core turn _ hw D x hold hf
    exact core_chain_recv hw (Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed w) hj
  · exact absurd hf (N_no_head hH turn y hy dy hyl x hnew D)

/-! ## 3. The framed seal roles are installed -/

/-- The framed retained seal role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.SealLN.faces r)

theorem faces_mem_base (r : Role) : Tile.Construction.Prefix.SealLN.faces r ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock]
  right; right
  rw [Tile.Construction.FrameZero.Core.coreFamily]
  simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union]
  right; right; right; left
  exact (Tile.Construction.Prefix.SealLN.mem_stock_iff _).mpr ⟨r, rfl⟩

private theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

/-- The designated input wire of a seal role is a CHAIN wire (never the reset entry or the
launch). -/
theorem sealInW_ne (r : Role) : sealInW r ≠ .resetEntry ∧ sealInW r ≠ .launch := by
  cases r with
  | cap i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs with h0 h1
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    · exact absurd h1 (by simp [Tile.Construction.Prefix.SealLN.capIndex])
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | west i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | head i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | fork => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem in_chain (r : Role) : ChainCls (spellW (sealInW r)) := by
  rcases Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_classification (sealInW r) with
      h | h | h
  · exact h
  · exact absurd h (sealInW_ne r).1
  · exact absurd h (sealInW_ne r).2

/-- Every seal role carries its input wire on its input face. -/
theorem input_face (r : Role) :
    Tile.Construction.Prefix.SealLN.faces r (sealInF r) = some (spellW (sealInW r)) :=
  Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input (.role (cr r))

/-- The seam repair fixes every framed seal role (a private input face). -/
theorem frame_fixed (turn : Fin 4) (r : Role) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (frameRole turn r) =
        frameRole turn r := by
  obtain ⟨tail, ht⟩ := q_of_chainCls (in_chain r)
  apply Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ turn
    (turnJ turn (sealInF r)) tail
  rw [frameRole, tile_face, input_face, ht]
  rfl

/-- **Every framed seal role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((Tile.Construction.Frames.Frozen.family turn
      Tile.Construction.FrameZero.Z10BStructural.base).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨frameRole turn r, ?_, frame_fixed turn r⟩
    rw [Tile.Construction.Frames.Frozen.stock_family]
    exact Finset.mem_image_of_mem _ (faces_mem_base r)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory) (Tile.Construction.Labels.Inventory.Fam.z10b
        turn) _ h

/-- **Every framed seal role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ starInventory.stock := by
  refine old_mem_star _ (frame_mem_U5 turn r) (frozen_not_E _ ?_ turn)
  intro d l h
  change (Tile.Construction.Prefix.SealLN.typedFaces r d).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.seal_port_head p

/-! ## 4. The internal outputs -/

theorem sOutW_ne (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) :
    sOutW p j ≠ .resetEntry := by
  unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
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
  ∃ r : CRole, x = Tile.Construction.Frames.Frozen.tile turn
      (Tile.Construction.Passes.Lift.ChainStock.faces r) ∧
    turnJ turn (inF r) = d

end Tile.Construction.Prefix.SealReceivers

#print axioms Tile.Construction.Prefix.SealReceivers.core_chain_recv
#print axioms Tile.Construction.Prefix.SealReceivers.star_chain_recv
#print axioms Tile.Construction.Prefix.SealReceivers.frame_mem_star
