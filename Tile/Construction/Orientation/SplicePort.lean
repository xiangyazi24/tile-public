/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.ChainAlias
import Tile.Construction.Orientation.EvenSplice
import Tile.Construction.Orientation.DelayRetained

/-!
# Orientation cone: no input of the even-splice or retained-DELAY sources is a seed port face

The `hinOK` clause of `Tile.Construction.Orientation.Cone.valid` for the blocks
`Tile.Construction.Orientation.EvenSplice` (Q6ESTITCH roles, retained even seal) and
`Tile.Construction.Orientation.DelayRetained` (idle-prefix terminals, tail forks, TRAVEL reader).

A port label has byte `7` = `n` (`Tile.Construction.Seed.RootedNative.port_char`); a framed label
keeps the byte `7` of its base (`Tile.Construction.Orientation.RaceRet.not_port_of_byte7`).

* Q6ESTITCH: the cap re-entry's input is `xp` (never `zp`); every other role is a respelled CHAIN
  role whose input carries `spellE (inW c)`, never the launch wire, so a `c43-r1-Q…` label
  (`Tile.Construction.Prefix.EvenStitchRoles.q_of_spellE`) or the literal reset entry
  `c43-r1-reset-start[…`.
* retained even seal: the input port is an interior seal port
  (`Tile.Construction.Prefix.EvenSealContact.input_port`), spelled `c43-r1-Q6SEAL-even[…`.
* DELAY idle terminal: the input carries the reset start `c43-r1-reset-start[…` or a prefix edge
  `c43-r1-edge[…`, rendered with a frame suffix; the tail fork's input is a turned `xp`, the TRAVEL
  reader's is `zm`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.SplicePort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedFrame (turnJ tile_face)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W)
open Tile.Construction.Orientation.RaceRet (byte7OK not_port_of_byte7)
open Tile.Construction.Orientation.Cone (PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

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
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label j a) := by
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
    byte7OK (Tile.Construction.Prefix.EvenWire.spellE w) = true := by
  by_cases hr : w = .resetEntry
  · subst hr
    decide +kernel
  · obtain ⟨tail, ht⟩ := Tile.Construction.Prefix.EvenStitchRoles.q_of_spellE w hr hw
    rw [ht, byte7_append] <;> decide +kernel

theorem hinOK_stitch (turn : Fin 4) (r : Tile.Construction.Prefix.Stitch.StitchRole) :
    ¬ PortFace (Tile.Construction.Orientation.EvenSplice.tileRaw (.stitch turn r))
      (Tile.Construction.Orientation.EvenSplice.input (.stitch turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [Tile.Construction.Orientation.EvenSplice.input_stitch] at hz
  rw [← hz, Tile.Construction.Orientation.EvenSplice.tileRaw_stitch,
      Tile.Construction.Prefix.EvenStitchRoles.frameRole,
    tile_face] at hl
  cases hc : Tile.Construction.Prefix.EvenWire.toChain r with
  | none =>
    have hin : Tile.Construction.Prefix.EvenStitchContact.roleIn r = xp := by
      simp only [Tile.Construction.Prefix.EvenStitchContact.roleIn, hc]; rfl
    rw [hin] at hz
    exact turnJ_ne_zp_of turn xp (by decide) hz
  | some c =>
    have hin : Tile.Construction.Prefix.EvenStitchContact.roleIn r =
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF c := by
      simp only [Tile.Construction.Prefix.EvenStitchContact.roleIn, hc]
    rw [hin, Tile.Construction.Prefix.EvenWire.faces_eq r c hc] at hl
    change ((Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c
        (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF c)).map
      Tile.Construction.Prefix.EvenWire.spellE).map (Tile.Construction.Frames.Frozen.label turn) =
          some l at hl
    rw [show Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c
        (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF c) =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inW c) from
          Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_in _ _ _] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    exact not_port_framed turn _
        (spellE_byte7 _ (Tile.Construction.Orientation.ChainAlias.inW_ne_launch c))
      hport

theorem sealSpell_byte7 (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : Tile.Construction.Prefix.EvenSealContact.SealPort p) :
    byte7OK (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) = true := by
  rcases Tile.Construction.Prefix.EvenSealContact.sealPort_cases hp with
      ⟨ph, i, rfl⟩ | rfl | rfl | rfl
  · exact b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
      (by decide +kernel : byte7OK "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," = true))))
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem hinOK_eseal (turn : Fin 4) (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) :
    ¬ PortFace (Tile.Construction.Orientation.EvenSplice.tileRaw (.eseal turn r))
      (Tile.Construction.Orientation.EvenSplice.input (.eseal turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [Tile.Construction.Orientation.EvenSplice.input_eseal] at hz
  rw [← hz, Tile.Construction.Orientation.EvenSplice.tileRaw_eseal,
      Tile.Construction.Prefix.EvenSealContact.frameSeal,
    tile_face, Tile.Construction.Prefix.EvenSealContact.sealTile_apply] at hl
  obtain ⟨p, hp, hs⟩ := Tile.Construction.Prefix.EvenSealContact.input_port r
  rw [hp] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  subst hl
  exact not_port_framed turn _ (sealSpell_byte7 p hs) hport

/-! ## 2. The retained DELAY sources -/

theorem boundary_eq (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (hg : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
        (Tile.Construction.Passes.Delay.Spelling.spell g, 0)) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
  rw [hg]
  change (if ((0 : Fin 4) + j).val = 0 then Tile.Construction.Passes.Delay.Spelling.spell g
      else Tile.Construction.Passes.Delay.Spelling.spell g ++ "@F" ++
              toString ((0 : Fin 4) + j).val) =
    Tile.Construction.Passes.Delay.Spelling.spell g ++
      (if j.val = 0 then "" else "@F" ++ toString j.val)
  rw [zero_add]
  by_cases h : j.val = 0 <;> simp only [h, ↓reduceIte, String.append_empty, String.append_assoc]

theorem resetStart_b7 (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    byte7OK (Tile.Construction.Passes.Delay.Spelling.spell (.resetStart μ p t)) = true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-reset-start[" = true)))))

theorem tailEdge_b7 (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (i : ℕ) :
    byte7OK (Tile.Construction.Passes.Delay.Spelling.spell (.route μ p k (.tailEdge i))) = true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-edge[tail," = true))))))))

theorem excursionEdge_b7 (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (i : ℕ) :
    byte7OK (Tile.Construction.Passes.Delay.Spelling.spell (.route μ p k (.excursionEdge i))) =
        true :=
  b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _ (b7 _ _
    (by decide +kernel : byte7OK "c43-r1-edge[dlyx," = true))))))))

theorem boundary_resetStart (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          (.resetStart μ p t)) :=
  boundary_eq _ _ rfl

theorem boundary_route (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (port :
        Tile.Construction.Passes.Delay.Core.RoutePort) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k port) j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          (.route μ p k port)) :=
  boundary_eq _ _ rfl

theorem hinOK_idle (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (a : Tile.Construction.Orientation.DelayIdleTerminal.IdleState) (j : Fin 4) :
    ¬ PortFace (Tile.Construction.Orientation.DelayRetained.tileRaw (.idle μ p a j))
      (Tile.Construction.Orientation.DelayRetained.input (.idle μ p a j)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz, Tile.Construction.Orientation.DelayRetained.tileRaw_idle,
      Tile.Construction.Orientation.DelayRetained.input_idle,
    Tile.Construction.Orientation.DelayIdleTerminal.source,
        Tile.Construction.Orientation.DelayIdleTerminal.pred,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face, Equiv.symm_apply_apply,
    Tile.Construction.Orientation.DelayIdleTerminal.raw_input] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  subst hl
  split_ifs at hport
  · rw [boundary_resetStart] at hport
    exact not_port_framed j _ (resetStart_b7 _ _ _) hport
  · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge at hport
    split at hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (tailEdge_b7 _ _ _ _) hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (excursionEdge_b7 _ _ _ _) hport
    · rw [boundary_route] at hport
      exact not_port_framed j _ (tailEdge_b7 _ _ _ _) hport

theorem hinOK_tailFork (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing
        (Tile.Construction.Passes.Delay.Control.keyOf s) = true) (j : Fin 4) :
    ¬ PortFace (Tile.Construction.Orientation.DelayRetained.tileRaw (.tailFork μ p s hs j))
      (Tile.Construction.Orientation.DelayRetained.input (.tailFork μ p s hs j)) := by
  rintro ⟨hz, -⟩
  rw [Tile.Construction.Orientation.DelayRetained.input_tailFork] at hz
  revert hz
  fin_cases j <;> decide

theorem hinOK_travelLU (r : Fin 4) (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    ¬ PortFace (Tile.Construction.Orientation.DelayRetained.tileRaw (.travelLU r μ p))
      (Tile.Construction.Orientation.DelayRetained.input (.travelLU r μ p)) := by
  rintro ⟨hz, -⟩
  rw [Tile.Construction.Orientation.DelayRetained.input_travelLU] at hz
  exact absurd hz (by decide)

end Tile.Construction.Orientation.SplicePort

#print axioms Tile.Construction.Orientation.SplicePort.hinOK_stitch
#print axioms Tile.Construction.Orientation.SplicePort.hinOK_eseal
#print axioms Tile.Construction.Orientation.SplicePort.hinOK_idle
#print axioms Tile.Construction.Orientation.SplicePort.hinOK_tailFork
#print axioms Tile.Construction.Orientation.SplicePort.hinOK_travelLU
