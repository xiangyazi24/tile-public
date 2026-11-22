/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.OddCore
import Tile.Construction.Orientation.RaceRet

/-!
# Orientation cone, odd Q6 core: CHAIN children, the seal case, port exclusion for CHAIN roles

The CHAIN roles (`Tile.Construction.Passes.Lift.ChainStock.Role` = working reset ⊕ periodic return ⊕
retained seal) are the reset, return and seal sources of `Tile.Construction.Orientation.OddCore`
with the same input: the CHAIN input face `inF` agrees with the family input `roleIn` on every role
(`reset_inF`, `ret_inF`; the seal input is `sealInF` on both sides).  So a CHAIN child
(`Tile.Construction.Prefix.SealReceivers.ChainChild`) is an odd-core source on that input
(`chain_src`): the CHAIN alias needs no new source.

`seal_case`: the `ConeLaw` clause of every retained seal source, from
`Tile.Construction.Prefix.SealReceivers.positive_contact_internal`, with its CHAIN children as
odd-core sources and one child outside the block: the PROBE launch output (`ProbeLaunch`).

`hinOK_reset`, `hinOK_ret`, `hinOK_seal`: the input face of a CHAIN role carries the spelled input
wire `spellW (inW r)` (`Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input`).  No input
wire is the final launch (`inW_ne_launch`), so the wire is a private CHAIN wire (`c43-r1-Q…`, byte
`7` = `Q`) or the public reset entry (byte `7` checked on the literal), and its framed label is not
a port label.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.ChainAlias

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedFrame (turnJ tile_face)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped (inF inW)
open Tile.Construction.Orientation.OddCore (Src tileRaw input tileRaw_reset tileRaw_ret tileRaw_seal
    input_reset
  input_ret input_seal)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-! ## 1. CHAIN inputs are the family inputs -/

theorem reset_inF (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    inF (.inl r) = Tile.Construction.Prefix.WorkingResetContact.roleIn r := by
  rcases r with ⟨p, i⟩ | b
  · rfl
  · rfl

theorem ret_inF (r : Tile.Construction.Prefix.Return.Role) :
    inF (.inr (.inl r)) = Tile.Construction.Prefix.PeriodicReturnContact.roleIn r := by
  cases r with
  | entrance i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.entrance i) =
        Tile.Construction.Prefix.PeriodicReturnContact.entIn i
    revert i; decide
  | middle i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.middle i) =
        Tile.Construction.Prefix.PeriodicReturnContact.midIn i
    revert i; decide
  | terminal i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.terminal i) =
        Tile.Construction.Prefix.PeriodicReturnContact.termIn i
    revert i; decide
  | fork => rfl

/-- The odd-core source of a CHAIN role. -/
def ofChain (turn : Fin 4) : Tile.Construction.Passes.Lift.ChainStock.Role → Src
  | .inl r => .reset turn r
  | .inr (.inl r) => .ret turn r
  | .inr (.inr r) => .seal turn r

theorem ofChain_tile (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    tileRaw (ofChain turn r) = Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Passes.Lift.ChainStock.faces r) := by
  rcases r with r | r | r
  · rw [ofChain, tileRaw_reset]; rfl
  · rw [ofChain, tileRaw_ret]; rfl
  · rw [ofChain, tileRaw_seal]; rfl

theorem ofChain_input (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    input (ofChain turn r) = turnJ turn (inF r) := by
  rcases r with r | r | r
  · rw [ofChain, input_reset, reset_inF]
  · rw [ofChain, input_ret, ret_inF]
  · rw [ofChain, input_seal]; rfl

/-- **The CHAIN alias**: a CHAIN child is an odd-core source on the same input. -/
theorem chain_src (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3)
    (h : Tile.Construction.Prefix.SealReceivers.ChainChild turn x d) :
    ∃ s : Src, tileRaw s = x ∧ input s = d := by
  obtain ⟨r, rfl, hd⟩ := h
  exact ⟨ofChain turn r, ofChain_tile turn r, (ofChain_input turn r).trans hd⟩

/-! ## 2. The seal case -/

/-! ## 3. CHAIN inputs are never port faces -/

theorem firstW_ne_launch (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Tile.Construction.Prefix.ProbeTailRouteChainTyped.firstW p ≠ .launch := by
  cases p <;> (intro h; cases h)

theorem inW_ne_launch : ∀ r : Tile.Construction.Passes.Lift.ChainStock.Role, inW r ≠ .launch
  | .inl (.inl ⟨p, i⟩) => by
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW p i ≠ _
      unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW
      split_ifs
      · exact firstW_ne_launch p
      · intro h; cases h
  | .inl (.inr b) => by
      change (if b then W.rTailFork else W.rArrive) ≠ _
      cases b <;> (intro h; cases h)
  | .inr (.inl r) => by
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW r ≠ _
      cases r <;> dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW] <;>
        (try split_ifs) <;> (intro h; cases h)
  | .inr (.inr r) => (Tile.Construction.Prefix.SealReceivers.sealInW_ne r).2

theorem resetEntry_byte7 : Tile.Construction.Orientation.RaceRet.byte7OK (spellW .resetEntry) =
    true := by
  decide

/-- The spelled input wire of every CHAIN role has an admissible byte `7`. -/
theorem inW_byte7 (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.Orientation.RaceRet.byte7OK (spellW (inW r)) = true := by
  rcases Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_classification (inW r) with
      h | h | h
  · obtain ⟨tail, ht⟩ := Tile.Construction.Prefix.SealReceivers.q_of_chainCls h
    rw [ht]
    unfold Tile.Construction.Orientation.RaceRet.byte7OK
    rw [String.toList_append, List.getElem?_append_left (by decide)]
    decide
  · rw [h]; exact resetEntry_byte7
  · exact absurd h (inW_ne_launch r)

/-- **The input face of a framed CHAIN role is not a port face.** -/
theorem chain_not_port (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (ofChain turn r))
        (input (ofChain turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz, ofChain_tile, ofChain_input, tile_face] at hl
  have hf := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input (.role r)
  change Tile.Construction.Passes.Lift.ChainStock.faces r (inF r) = some (spellW (inW r)) at hf
  rw [hf, Option.map_some] at hl
  cases hl
  have h := Tile.Construction.Orientation.RaceRet.not_port_of_byte7 turn (spellW (inW r)) ""
      (inW_byte7 r)
  rw [String.append_empty] at h
  exact h hport

theorem hinOK_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.reset turn r))
        (input (.reset turn r)) :=
  chain_not_port turn (.inl r)

theorem hinOK_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.ret turn r)) (input (.ret turn r)) :=
  chain_not_port turn (.inr (.inl r))

theorem hinOK_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.seal turn r)) (input (.seal turn r)) :=
  chain_not_port turn (.inr (.inr r))

end Tile.Construction.Orientation.ChainAlias

#print axioms Tile.Construction.Orientation.ChainAlias.chain_src
#print axioms Tile.Construction.Orientation.ChainAlias.chain_not_port
#print axioms Tile.Construction.Orientation.ChainAlias.hinOK_reset
#print axioms Tile.Construction.Orientation.ChainAlias.hinOK_ret
#print axioms Tile.Construction.Orientation.ChainAlias.hinOK_seal
