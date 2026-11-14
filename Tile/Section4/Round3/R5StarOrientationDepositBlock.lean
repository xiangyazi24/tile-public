/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationDeposit
import Tile.Section4.Round3.R5StarOrientationDelay
import Tile.Section4.Round3.R5StarOrientationResidueGate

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

namespace Tile.Section4.Round3.R5StarOrientationDepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl DelayDepositRepairStock

attribute [local irreducible] Inventory.stock Family.stock starInventory E N
  P5SeamRepair.r5InventorySeam R5StarConstruction.simulator

/-- Every source is an actual inserted N generator occurrence. -/
structure Src where
  a : DelayDepositRepairStock.Params
  turn : Fin 4
  i : Fin (DelayDepositRepairStock.newPoints a).length

def tileRaw (s : Src) : PhysicalTile 3 String :=
  DelayDepositRepairStock.newTile s.a s.turn s.i

def input (s : Src) : Direction 3 :=
  R5StarOrientationDeposit.input s.a s.turn s.i

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  exact congrArg Option.isSome
    (R5StarOrientationDeposit.input_face s.a s.turn s.i)

theorem star_mem (s : Src) :
    tileRaw s ∈ DelayDepositRepairStock.starInventory.stock :=
  DelayDepositRepairStock.new_mem_star s.a s.turn s.i

theorem tile_mem (s : Src) :
    tileRaw s ∈ R5StarOutgoingSource.PaperStatic.nonblankStock :=
  (R5StarOrientationDeposit.paperTile s.a s.turn s.i).property

noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- The designated input is not a seed-port face. -/
theorem hinOK : ∀ s : Src,
    ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s) := by
  intro s hportFace
  obtain ⟨_, l, hl, hport⟩ := hportFace
  obtain ⟨k, rfl⟩ := hport
  have hN : tileRaw s ∈ DelayDepositRepairStock.N :=
    (DelayDepositRepairStock.mem_N_iff _).mpr ⟨s.a, s.turn, s.i, rfl⟩
  refine R5StarQ6StationContact.N_no_label (.north (.lo true .head 3)) k
    (R5Q6NativeSpell.readerTile k) (R5Q6NativeSpell.readerTile_installed k) zm
    (R5StarOrientationResidueGate.reader_zm k) (tileRaw s) hN zp ?_
  rw [hl, R5StarOrientationResidueGate.port_eq, OwnedBaseRecv.spell_portLabel]

/-- The exact block clause: input, an inserted-N child, or a full-DELAY child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3),
    u ∈ DelayDepositRepairStock.starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (∃ s' : R5StarOrientationDelay.Src,
        R5StarOrientationDelay.tileRaw s' = u ∧
        e.opposite = R5StarOrientationDelay.input s')

/-- Preserve the original complete child tile and designated input for each
of the three source-specified exit constructors. -/
private theorem exit_src (s : Src)
    (child : R5StarOrientationDeposit.Exit s.a s.turn s.i) :
    (∃ s' : Src, tileRaw s' = child.tile ∧ input s' = child.input) ∨
    (∃ s' : R5StarOrientationDelay.Src,
      R5StarOrientationDelay.tileRaw s' = child.tile ∧
      R5StarOrientationDelay.input s' = child.input) := by
  cases child with
  | internal next =>
      exact Or.inl
        ⟨⟨s.a, s.turn, ⟨s.i.val + 1, next⟩⟩, rfl, rfl⟩
  | tail ph bit first hk last =>
      have hc :
          DelayStructuralWest.continuing (keyOf s.a.2.2.val) = true := by
        change DelayStructuralWest.continuing (key s.a) = true
        simp only [hk, DelayStructuralWest.continuing]
      refine Or.inr
        ⟨R5StarOrientationDelay.ofRetained
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn), ?_, ?_⟩
      · exact R5StarOrientationDelay.ofRetained_tile
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
      · exact R5StarOrientationDelay.ofRetained_input
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
  | travel ph bit first hk last =>
      exact Or.inr
        ⟨.travelLU ((1 : Fin 4) + s.turn) s.a.1
          (uniformLaunch s.a.2.1 ph), rfl, rfl⟩

theorem case : ∀ s : Src, Case s := by
  intro s u e hu hpos
  rcases R5StarOrientationDeposit.positive_contact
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
      R5StarOrientationDelay.NChild u e →
        ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  rintro u e ⟨a, turn, ht, hi⟩
  refine ⟨⟨a, turn, DelayDepositRepairInternal.firstIndex a⟩, ht, ?_⟩
  change e.opposite = (FrameAction.standard String).rotDir turn
    (DelayDepositRepairStock.newInputFace a (DelayDepositRepairInternal.firstIndex a))
  exact hi

end Tile.Section4.Round3.R5StarOrientationDepositBlock

#check @Tile.Section4.Round3.R5StarOrientationDepositBlock.hin
#check @Tile.Section4.Round3.R5StarOrientationDepositBlock.tile_mem
#check @Tile.Section4.Round3.R5StarOrientationDepositBlock.case
#check @Tile.Section4.Round3.R5StarOrientationDepositBlock.nChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationDepositBlock.case
#print axioms Tile.Section4.Round3.R5StarOrientationDepositBlock.nChild_src
#print axioms Tile.Section4.Round3.R5StarOrientationDepositBlock.hinOK
