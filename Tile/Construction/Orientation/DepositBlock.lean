/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Deposit
import Tile.Construction.Orientation.Delay
import Tile.Construction.Orientation.ResidueGate

/-!
# Orientation cone block for the inserted N deposit generator

Source pin: 3dfddbdf809f7a87057e4ea5c363f7287407f5ec.

The source carrier retains every original deposit parameter, frame, and index.
The existing whole-star positive_contact theorem supplies the exact successor.
Internal successors remain in this block; tail and travel successors are exact
sources of the committed full DELAY block. The input cannot be a seed port,
by the committed all-face exclusion of the original N labels.

This module does not import the joined orientation certificate.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.DepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

/-- Every source is an actual inserted N generator occurrence. -/
structure Src where
  a : Tile.Construction.Passes.Delay.DepositRepairStock.Params
  turn : Fin 4
  i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length

def tileRaw (s : Src) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Delay.DepositRepairStock.newTile s.a s.turn s.i

def input (s : Src) : Direction 3 :=
  Tile.Construction.Orientation.Deposit.input s.a s.turn s.i

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  exact congrArg Option.isSome
    (Tile.Construction.Orientation.Deposit.input_face s.a s.turn s.i)

theorem tile_mem (s : Src) :
    tileRaw s ∈ Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblankStock :=
  (Tile.Construction.Orientation.Deposit.paperTile s.a s.turn s.i).property

/-- The designated input is not a seed-port face. -/
theorem hinOK : ∀ s : Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  intro s hportFace
  obtain ⟨_, l, hl, hport⟩ := hportFace
  obtain ⟨k, rfl⟩ := hport
  have hN : tileRaw s ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff _).mpr ⟨s.a, s.turn, s.i, rfl⟩
  refine Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) k
    (Tile.Construction.Prefix.NativeSpell.readerTile k)
        (Tile.Construction.Prefix.NativeSpell.readerTile_installed k) zm
    (Tile.Construction.Orientation.ResidueGate.reader_zm k) (tileRaw s) hN zp ?_
  rw [hl, Tile.Construction.Orientation.ResidueGate.port_eq,
      Tile.Construction.Family.OwnedBaseRecv.spell_portLabel]

/-- The exact block clause: input, an inserted-N child, or a full-DELAY child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (∃ s' : Tile.Construction.Orientation.Delay.Src,
        Tile.Construction.Orientation.Delay.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.Delay.input s')

/-- Preserve the original complete child tile and designated input for each
of the three source-specified exit constructors. -/
private theorem exit_src (s : Src)
    (child : Tile.Construction.Orientation.Deposit.Exit s.a s.turn s.i) :
    (∃ s' : Src, tileRaw s' = child.tile ∧ input s' = child.input) ∨
    (∃ s' : Tile.Construction.Orientation.Delay.Src,
      Tile.Construction.Orientation.Delay.tileRaw s' = child.tile ∧
      Tile.Construction.Orientation.Delay.input s' = child.input) := by
  cases child with
  | internal next =>
      exact Or.inl
        ⟨⟨s.a, s.turn, ⟨s.i.val + 1, next⟩⟩, rfl, rfl⟩
  | tail ph bit first hk last =>
      have hc :
          Tile.Construction.Passes.Delay.West.continuing (keyOf s.a.2.2.val) = true := by
        change Tile.Construction.Passes.Delay.West.continuing (key s.a) = true
        simp only [hk, Tile.Construction.Passes.Delay.West.continuing]
      refine Or.inr
        ⟨Tile.Construction.Orientation.Delay.ofRetained
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn), ?_, ?_⟩
      · exact Tile.Construction.Orientation.Delay.ofRetained_tile
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
      · exact Tile.Construction.Orientation.Delay.ofRetained_input
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
  | travel ph bit first hk last =>
      exact Or.inr
        ⟨.travelLU ((1 : Fin 4) + s.turn) s.a.1
          (uniformLaunch s.a.2.1 ph), rfl, rfl⟩

theorem case : ∀ s : Src, Case s := by
  intro s u e hu hpos
  rcases Tile.Construction.Orientation.Deposit.positive_contact
      s.a s.turn s.i u e hu hpos with hback | ⟨child, ht, hi⟩
  · exact Or.inl hback.1
  · rcases exit_src s child with ⟨s', htile, hinput⟩ |
        ⟨s', htile, hinput⟩
    · exact Or.inr (Or.inl
        ⟨s', htile.trans ht.symm, hi.trans hinput.symm⟩)
    · exact Or.inr (Or.inr
        ⟨s', htile.trans ht.symm, hi.trans hinput.symm⟩)

/-- The full DELAY block's exact first-N child is a source of this block. -/
theorem nChild_src :
    ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      Tile.Construction.Orientation.Delay.NChild u e →
        ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  rintro u e ⟨a, turn, ht, hi⟩
  refine ⟨⟨a, turn, Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a⟩, ht, ?_⟩
  change e.opposite = (Tile.Construction.Family.FrameAction.standard String).rotDir turn
    (Tile.Construction.Passes.Delay.DepositRepairStock.newInputFace a
        (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a))
  exact hi

end Tile.Construction.Orientation.DepositBlock

#check @Tile.Construction.Orientation.DepositBlock.hin
#check @Tile.Construction.Orientation.DepositBlock.tile_mem
#check @Tile.Construction.Orientation.DepositBlock.case
#check @Tile.Construction.Orientation.DepositBlock.nChild_src
#print axioms Tile.Construction.Orientation.DepositBlock.case
#print axioms Tile.Construction.Orientation.DepositBlock.nChild_src
#print axioms Tile.Construction.Orientation.DepositBlock.hinOK
