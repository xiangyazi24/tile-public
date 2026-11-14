/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationChainAlias
import Tile.Section4.Round3.R5StarOrientationEvenSplice
import Tile.Section4.Round3.R5StarOrientationDelayRetained

/-!
# Orientation cone: no input of the even-splice or retained-DELAY sources is a seed port face

The `hinOK` clause of `R5StarOrientationCone.valid` for the blocks
`R5StarOrientationEvenSplice` (Q6ESTITCH roles, retained even seal) and
`R5StarOrientationDelayRetained` (idle-prefix terminals, tail forks, TRAVEL reader).

A port label has byte `7` = `n` (`R5SeedRootedNative.port_char`); a framed label keeps the byte `7`
of its base (`R5StarOrientationRaceRet.not_port_of_byte7`).

* Q6ESTITCH: the cap re-entry's input is `xp` (never `zp`); every other role is a respelled CHAIN
  role whose input carries `spellE (inW c)`, never the launch wire, so a `c43-r1-Q…` label
  (`R5StarQ6EStitchRoles.q_of_spellE`) or the literal reset entry `c43-r1-reset-start[…`.
* retained even seal: the input port is an interior seal port (`R5StarQ6ESealContact.input_port`),
  spelled `c43-r1-Q6SEAL-even[…`.
* DELAY idle terminal: the input carries the reset start `c43-r1-reset-start[…` or a prefix edge
  `c43-r1-edge[…`, rendered with a frame suffix; the tail fork's input is a turned `xp`, the TRAVEL
  reader's is `zm`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSplicePort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedFrame (turnJ tile_face)
open P5TRouteChainWire (W)
open R5StarOrientationRaceRet (byte7OK not_port_of_byte7)
open R5StarOrientationCone (PortFace)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- A literal prefix fixes byte `7`. -/
theorem byte7_append (a b : String) (ha : 7 < a.toList.length) :
    byte7OK (a ++ b) = byte7OK a := by
  unfold byte7OK
  rw [String.toList_append, List.getElem?_append_left ha]

/-- Byte `7` survives a right suffix. -/
theorem b7 (a b : String) (ha : byte7OK a = true) : byte7OK (a ++ b) = true := by
  unfold byte7OK at ha ⊢
  cases hx : a.toList[7]? with
  | none => rw [hx] at ha; cases ha
  | some c =>
    have hlt : 7 < a.toList.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    rw [String.toList_append, List.getElem?_append_left hlt, hx]
    rw [hx] at ha
    exact ha

theorem not_port_framed (j : Fin 4) (a : String) (ha : byte7OK a = true) :
    ¬ R5SeedRootedNative.portP (FrozenFrames.label j a) := by
  have h := not_port_of_byte7 j a "" ha
  rwa [String.append_empty] at h

theorem turnJ_ne_zp_of (turn : Fin 4) (d : Direction 3) (hd : d ≠ zp) : turnJ turn d ≠ zp := by
  intro h
  apply hd
  apply (turnJ turn).injective
  rw [h]
  fin_cases turn <;> rfl

/-! ## 1. Q6ESTITCH and the retained even seal -/

theorem spellE_byte7 (w : W) (hw : w ≠ .launch) :
    byte7OK (R5StarQ6EvenWire.spellE w) = true := by
  by_cases hr : w = .resetEntry
  · subst hr
    decide +kernel
  · obtain ⟨tail, ht⟩ := R5StarQ6EStitchRoles.q_of_spellE w hr hw
    rw [ht, byte7_append] <;> decide +kernel

theorem hinOK_stitch (turn : Fin 4) (r : Q6StructuralStitch.StitchRole) :
    ¬ PortFace (R5StarOrientationEvenSplice.tileRaw (.stitch turn r))
      (R5StarOrientationEvenSplice.input (.stitch turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [R5StarOrientationEvenSplice.input_stitch] at hz
  rw [← hz, R5StarOrientationEvenSplice.tileRaw_stitch, R5StarQ6EStitchRoles.frameRole,
    tile_face] at hl
  cases hc : R5StarQ6EvenWire.toChain r with
  | none =>
    have hin : R5StarQ6EStitchContact.roleIn r = xp := by
      simp only [R5StarQ6EStitchContact.roleIn, hc]; rfl
    rw [hin] at hz
    exact turnJ_ne_zp_of turn xp (by decide) hz
  | some c =>
    have hin : R5StarQ6EStitchContact.roleIn r = P5TRouteChainTyped.inF c := by
      simp only [R5StarQ6EStitchContact.roleIn, hc]
    rw [hin, R5StarQ6EvenWire.faces_eq r c hc] at hl
    change ((P5TRouteChainTyped.TW c (P5TRouteChainTyped.inF c)).map
      R5StarQ6EvenWire.spellE).map (FrozenFrames.label turn) = some l at hl
    rw [show P5TRouteChainTyped.TW c (P5TRouteChainTyped.inF c) =
      some (P5TRouteChainTyped.inW c) from P5TRouteChainTyped.ioT_in _ _ _] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    exact not_port_framed turn _ (spellE_byte7 _ (R5StarOrientationChainAlias.inW_ne_launch c))
      hport

theorem sealSpell_byte7 (p : Q6StructuralSealLN.Port) (hp : R5StarQ6ESealContact.SealPort p) :
    byte7OK (R5Q6Lo3Q6EStructural.sealSpell p) = true := by
  rcases R5StarQ6ESealContact.sealPort_cases hp with ⟨ph, i, rfl⟩ | rfl | rfl | rfl
  · exact b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
      (by decide +kernel : byte7OK "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," = true))))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem hinOK_eseal (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole) :
    ¬ PortFace (R5StarOrientationEvenSplice.tileRaw (.eseal turn r))
      (R5StarOrientationEvenSplice.input (.eseal turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [R5StarOrientationEvenSplice.input_eseal] at hz
  rw [← hz, R5StarOrientationEvenSplice.tileRaw_eseal, R5StarQ6ESealContact.frameSeal,
    tile_face, R5StarQ6ESealContact.sealTile_apply] at hl
  obtain ⟨p, hp, hs⟩ := R5StarQ6ESealContact.input_port r
  rw [hp] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  subst hl
  exact not_port_framed turn _ (sealSpell_byte7 p hs) hport

/-! ## 2. The retained DELAY sources -/

theorem boundary_eq (g : DelayStructuralCore.Label) (j : Fin 4)
    (hg : FamilyF0DelayTagged.taggedSpell g = (DelayStructuralSpelling.spell g, 0)) :
    DelayDepositRepairLabels.boundaryRendered g j =
      FrozenFrames.label j (DelayStructuralSpelling.spell g) := by
  unfold DelayDepositRepairLabels.boundaryRendered
  rw [hg]
  change (if ((0 : Fin 4) + j).val = 0 then DelayStructuralSpelling.spell g
      else DelayStructuralSpelling.spell g ++ "@F" ++ toString ((0 : Fin 4) + j).val) =
    DelayStructuralSpelling.spell g ++
      (if j.val = 0 then "" else "@F" ++ toString j.val)
  rw [zero_add]
  by_cases h : j.val = 0 <;> simp only [h, ↓reduceIte, String.append_empty, String.append_assoc]

theorem resetStart_b7 (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (t : DelayStructuralCore.ResetToken) :
    byte7OK (DelayStructuralSpelling.spell (.resetStart μ p t)) = true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-reset-start[" = true)))))

theorem tailEdge_b7 (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (k : DelayStructuralControl.DKey) (i : ℕ) :
    byte7OK (DelayStructuralSpelling.spell (.route μ p k (.tailEdge i))) = true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-edge[tail," = true))))))))

theorem excursionEdge_b7 (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (k : DelayStructuralControl.DKey) (i : ℕ) :
    byte7OK (DelayStructuralSpelling.spell (.route μ p k (.excursionEdge i))) = true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-edge[dlyx," = true))))))))

theorem boundary_resetStart (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (t : DelayStructuralCore.ResetToken) (j : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      FrozenFrames.label j (DelayStructuralSpelling.spell (.resetStart μ p t)) :=
  boundary_eq _ _ rfl

theorem boundary_route (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (k : DelayStructuralControl.DKey) (port : DelayStructuralCore.RoutePort) (j : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered (.route μ p k port) j =
      FrozenFrames.label j (DelayStructuralSpelling.spell (.route μ p k port)) :=
  boundary_eq _ _ rfl

theorem hinOK_idle (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (a : R5StarOrientationDelayIdleTerminal.IdleState) (j : Fin 4) :
    ¬ PortFace (R5StarOrientationDelayRetained.tileRaw (.idle μ p a j))
      (R5StarOrientationDelayRetained.input (.idle μ p a j)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz, R5StarOrientationDelayRetained.tileRaw_idle, R5StarOrientationDelayRetained.input_idle,
    R5StarOrientationDelayIdleTerminal.source, R5StarOrientationDelayIdleTerminal.pred,
    DelayDepositFBoundary.dlyRenderedTile_face, Equiv.symm_apply_apply,
    R5StarOrientationDelayIdleTerminal.raw_input] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  subst hl
  split_ifs at hport
  · rw [boundary_resetStart] at hport
    exact not_port_framed j _ (resetStart_b7 _ _ _) hport
  · unfold DelayStructuralRoutePrefix.prefixEdge at hport
    split at hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (tailEdge_b7 _ _ _ _) hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (excursionEdge_b7 _ _ _ _) hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (tailEdge_b7 _ _ _ _) hport

theorem hinOK_tailFork (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState)
    (hs : DelayStructuralWest.continuing (DelayStructuralControl.keyOf s) = true) (j : Fin 4) :
    ¬ PortFace (R5StarOrientationDelayRetained.tileRaw (.tailFork μ p s hs j))
      (R5StarOrientationDelayRetained.input (.tailFork μ p s hs j)) := by
  rintro ⟨hz, -⟩
  rw [R5StarOrientationDelayRetained.input_tailFork] at hz
  revert hz
  fin_cases j <;> decide

theorem hinOK_travelLU (r : Fin 4) (μ : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) :
    ¬ PortFace (R5StarOrientationDelayRetained.tileRaw (.travelLU r μ p))
      (R5StarOrientationDelayRetained.input (.travelLU r μ p)) := by
  rintro ⟨hz, -⟩
  rw [R5StarOrientationDelayRetained.input_travelLU] at hz
  exact absurd hz (by decide)

end Tile.Section4.Round3.R5StarOrientationSplicePort

#print axioms Tile.Section4.Round3.R5StarOrientationSplicePort.hinOK_stitch
#print axioms Tile.Section4.Round3.R5StarOrientationSplicePort.hinOK_eseal
#print axioms Tile.Section4.Round3.R5StarOrientationSplicePort.hinOK_idle
#print axioms Tile.Section4.Round3.R5StarOrientationSplicePort.hinOK_tailFork
#print axioms Tile.Section4.Round3.R5StarOrientationSplicePort.hinOK_travelLU
