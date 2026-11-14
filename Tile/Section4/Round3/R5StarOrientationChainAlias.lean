/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationOddCore
import Tile.Section4.Round3.R5StarOrientationRaceRet

/-!
# Orientation cone, odd Q6 core: CHAIN children, the seal case, port exclusion for CHAIN roles

The CHAIN roles (`G1P5ChainStock.Role` = working reset ⊕ periodic return ⊕ retained seal) are
the reset, return and seal sources of `R5StarOrientationOddCore` with the same input: the CHAIN
input face `inF` agrees with the family input `roleIn` on every role (`reset_inF`, `ret_inF`; the
seal input is `sealInF` on both sides).  So a CHAIN child (`R5StarQ6SealReceivers.ChainChild`) is
an odd-core source on that input (`chain_src`): the CHAIN alias needs no new source.

`seal_case`: the `ConeLaw` clause of every retained seal source, from
`R5StarQ6SealReceivers.positive_contact_internal`, with its CHAIN children as odd-core sources and
one child outside the block: the PROBE launch output (`ProbeLaunch`).

`hinOK_reset`, `hinOK_ret`, `hinOK_seal`: the input face of a CHAIN role carries the spelled input
wire `spellW (inW r)` (`P5TRouteChainReceiver.node_input`).  No input wire is the final
launch (`inW_ne_launch`), so the wire is a private CHAIN wire (`c43-r1-Q…`, byte `7` = `Q`) or the
public reset entry (byte `7` checked on the literal), and its framed label is not a port label.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationChainAlias

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedFrame (turnJ tile_face)
open DelayDepositRepairStock (starInventory)
open P5TRouteChainWire (W spellW)
open P5TRouteChainTyped (inF inW)
open R5StarOrientationOddCore (Src tileRaw input tileRaw_reset tileRaw_ret tileRaw_seal input_reset
  input_ret input_seal)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-! ## 1. CHAIN inputs are the family inputs -/

theorem reset_inF (r : Q6StructuralWorkingReset.ResetRole) :
    inF (.inl r) = R5StarQ6WorkingResetContact.roleIn r := by
  rcases r with ⟨p, i⟩ | b
  · rfl
  · rfl

theorem ret_inF (r : Q6StructuralReturn.Role) :
    inF (.inr (.inl r)) = R5StarQ6PeriodicReturnContact.roleIn r := by
  cases r with
  | entrance i =>
    change P5TRouteChainTyped.retInF (.entrance i) = R5StarQ6PeriodicReturnContact.entIn i
    revert i; decide
  | middle i =>
    change P5TRouteChainTyped.retInF (.middle i) = R5StarQ6PeriodicReturnContact.midIn i
    revert i; decide
  | terminal i =>
    change P5TRouteChainTyped.retInF (.terminal i) = R5StarQ6PeriodicReturnContact.termIn i
    revert i; decide
  | fork => rfl

/-- The odd-core source of a CHAIN role. -/
def ofChain (turn : Fin 4) : G1P5ChainStock.Role → Src
  | .inl r => .reset turn r
  | .inr (.inl r) => .ret turn r
  | .inr (.inr r) => .seal turn r

theorem ofChain_tile (turn : Fin 4) (r : G1P5ChainStock.Role) :
    tileRaw (ofChain turn r) = FrozenFrames.tile turn (G1P5ChainStock.faces r) := by
  rcases r with r | r | r
  · rw [ofChain, tileRaw_reset]; rfl
  · rw [ofChain, tileRaw_ret]; rfl
  · rw [ofChain, tileRaw_seal]; rfl

theorem ofChain_input (turn : Fin 4) (r : G1P5ChainStock.Role) :
    input (ofChain turn r) = turnJ turn (inF r) := by
  rcases r with r | r | r
  · rw [ofChain, input_reset, reset_inF]
  · rw [ofChain, input_ret, ret_inF]
  · rw [ofChain, input_seal]; rfl

/-- **The CHAIN alias**: a CHAIN child is an odd-core source on the same input. -/
theorem chain_src (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3)
    (h : R5StarQ6SealReceivers.ChainChild turn x d) :
    ∃ s : Src, tileRaw s = x ∧ input s = d := by
  obtain ⟨r, rfl, hd⟩ := h
  exact ⟨ofChain turn r, ofChain_tile turn r, (ofChain_input turn r).trans hd⟩

/-! ## 2. The seal case -/

/-- The child outside the block: the PROBE launch output of a seal role. -/
def ProbeLaunch (turn : Fin 4) (r : Q6StructuralSealLN.Role) (e : Direction 3) : Prop :=
  ∃ d, e = turnJ turn d ∧ (d, W.launch) ∈ P5TRouteChainTyped.sealOuts r

/-- **Retained seal roles**: a positive U* bond is on the input, with an odd-core CHAIN source on
its input, or across the PROBE launch output. -/
theorem seal_case (turn : Fin 4) (r : Q6StructuralSealLN.Role) (u : PhysicalTile 3 String)
    (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (.seal turn r)) u e) :
    e = input (.seal turn r) ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      ProbeLaunch turn r e := by
  rw [tileRaw_seal] at hpos
  rcases R5StarQ6SealReceivers.positive_contact_internal turn r u e hu hpos with h | h | h
  · exact Or.inl (by rw [input_seal]; exact h)
  · obtain ⟨s, hs, hd⟩ := chain_src turn u e.opposite h
    exact Or.inr (Or.inl ⟨s, hs, hd.symm⟩)
  · exact Or.inr (Or.inr h)

/-! ## 3. CHAIN inputs are never port faces -/

theorem firstW_ne_launch (p : Q6StructuralStitch.ResetPhase) :
    P5TRouteChainTyped.firstW p ≠ .launch := by
  cases p <;> (intro h; cases h)

theorem inW_ne_launch : ∀ r : G1P5ChainStock.Role, inW r ≠ .launch
  | .inl (.inl ⟨p, i⟩) => by
      change P5TRouteChainTyped.rInW p i ≠ _
      unfold P5TRouteChainTyped.rInW
      split_ifs
      · exact firstW_ne_launch p
      · intro h; cases h
  | .inl (.inr b) => by
      change (if b then W.rTailFork else W.rArrive) ≠ _
      cases b <;> (intro h; cases h)
  | .inr (.inl r) => by
      change P5TRouteChainTyped.retInW r ≠ _
      cases r <;> dsimp only [P5TRouteChainTyped.retInW] <;>
        (try split_ifs) <;> (intro h; cases h)
  | .inr (.inr r) => (R5StarQ6SealReceivers.sealInW_ne r).2

theorem resetEntry_byte7 : R5StarOrientationRaceRet.byte7OK (spellW .resetEntry) = true := by
  decide

/-- The spelled input wire of every CHAIN role has an admissible byte `7`. -/
theorem inW_byte7 (r : G1P5ChainStock.Role) :
    R5StarOrientationRaceRet.byte7OK (spellW (inW r)) = true := by
  rcases P5TChainPrivateWire.wire_classification (inW r) with h | h | h
  · obtain ⟨tail, ht⟩ := R5StarQ6SealReceivers.q_of_chainCls h
    rw [ht]
    unfold R5StarOrientationRaceRet.byte7OK
    rw [String.toList_append, List.getElem?_append_left (by decide)]
    decide
  · rw [h]; exact resetEntry_byte7
  · exact absurd h (inW_ne_launch r)

/-- **The input face of a framed CHAIN role is not a port face.** -/
theorem chain_not_port (turn : Fin 4) (r : G1P5ChainStock.Role) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (ofChain turn r)) (input (ofChain turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz, ofChain_tile, ofChain_input, tile_face] at hl
  have hf := P5TRouteChainReceiver.node_input (.role r)
  change G1P5ChainStock.faces r (inF r) = some (spellW (inW r)) at hf
  rw [hf, Option.map_some] at hl
  cases hl
  have h := R5StarOrientationRaceRet.not_port_of_byte7 turn (spellW (inW r)) "" (inW_byte7 r)
  rw [String.append_empty] at h
  exact h hport

theorem hinOK_reset (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.reset turn r)) (input (.reset turn r)) :=
  chain_not_port turn (.inl r)

theorem hinOK_ret (turn : Fin 4) (r : Q6StructuralReturn.Role) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.ret turn r)) (input (.ret turn r)) :=
  chain_not_port turn (.inr (.inl r))

theorem hinOK_seal (turn : Fin 4) (r : Q6StructuralSealLN.Role) :
    ¬ R5StarOrientationCone.PortFace (tileRaw (.seal turn r)) (input (.seal turn r)) :=
  chain_not_port turn (.inr (.inr r))

end Tile.Section4.Round3.R5StarOrientationChainAlias

#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.chain_src
#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.seal_case
#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.chain_not_port
#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.hinOK_reset
#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.hinOK_ret
#print axioms Tile.Section4.Round3.R5StarOrientationChainAlias.hinOK_seal
