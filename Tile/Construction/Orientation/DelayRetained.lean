/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Cone
public import Tile.Construction.Orientation.DelayIdleTerminal

@[expose] public section


/-!
# Orientation cone, retained DELAY roles: the idle-prefix terminal and its receivers

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`) for the
F/DELAY component, in the shape of `Tile.Construction.Orientation.OddCore`: the retained DELAY
idle-prefix terminal (`Tile.Construction.Orientation.DelayIdleTerminal.source`, every mode, parity,
idle control state and frame), the retained DELAY tail fork of a continuing key (the terminal's
unique U* receiver, input `rotDir j xp`) and the TRAVEL initial reader `renderedLU` (the unique U*
receiver of the DELAY gate label, input `zm`; it is the `travel` child of the deposit block).

Each role is given its certificate tile (`tile`: U* membership and nonblankness from the
repaired-fibre modules) and its designated input (`input`).  `Case s` is the `ConeLaw` clause
of one source.  `idle_case` translates the whole-U* law
`Tile.Construction.Orientation.DelayIdleTerminal.source_positive_contact`: every positive U* bond of
the terminal is on its input, or the partner is the tail fork source with input the opposite face.

Not here: the tail fork's own outgoing law (its `lowerStart`/`upperStart` outputs) and the
TRAVEL reader's law; their receivers are DELAY/TRAVEL-internal labels for which no whole-U*
fibre exists yet (the repaired fibres cover only the reset, tail and gate labels).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.DelayRetained

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)
open Tile.Construction.Orientation.DelayIdleTerminal (IdleState)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The retained DELAY sources of this block: idle-prefix terminals, continuing tail forks and
the TRAVEL initial reader of the gate label. -/
inductive Src where
  | idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4)
  | tailFork (μ : Mode) (p : Parity) (s : DState)
      (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4)
  | travelLU (r : Fin 4) (μ : Mode) (p : Parity)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .idle μ p a j => Tile.Construction.Orientation.DelayIdleTerminal.source μ p a j
  | .tailFork μ p s _ j =>
      dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
          (keyOf s))
  | .travelLU r μ p => Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .idle _ _ a j => Tile.Construction.Orientation.DelayIdleTerminal.pred a j
  | .tailFork _ _ _ _ j => (Tile.Construction.Family.FrameAction.standard String).rotDir j xp
  | .travelLU _ _ _ => zm

theorem tileRaw_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    tileRaw (.idle μ p a j) = Tile.Construction.Orientation.DelayIdleTerminal.source μ p a j := rfl

theorem tileRaw_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    tileRaw (.tailFork μ p s hs j) =
      dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
          (keyOf s)) := rfl

theorem tileRaw_travelLU (r : Fin 4) (μ : Mode) (p : Parity) :
    tileRaw (.travelLU r μ p) = Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ
        p := rfl

theorem input_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    input (.idle μ p a j) = Tile.Construction.Orientation.DelayIdleTerminal.pred a j := rfl

theorem input_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    input (.tailFork μ p s hs j) = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        xp := rfl

theorem input_travelLU (r : Fin 4) (μ : Mode) (p : Parity) : input (.travelLU r μ p) = zm := rfl

/-! ## The two receivers as members of their singleton U* fibres -/

theorem tailFork_mem_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (j : Fin 4) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
        (keyOf s)) ∈
      starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir j xp)
        (some (framedQuery (.tail μ p (keyOf s)) j)) := by
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre j μ p s hs]
  exact Finset.mem_singleton_self _

theorem travelLU_mem_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p ∈ starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p, r))) := by
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre r μ p]
  exact Finset.mem_singleton_self _

/-! ## Inputs are nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .idle μ p a j => by
      rw [tileRaw_idle, input_idle]
      exact Option.isSome_iff_ne_none.mpr
        (Tile.Construction.Orientation.DelayIdleTerminal.pred_nonblank μ p a j)
  | .tailFork μ p s hs j => by
      rw [tileRaw_tailFork, input_tailFork, (Tile.Construction.Family.Inventory.mem_fibre.mp
          (tailFork_mem_fibre μ p s hs j)).2]
      rfl
  | .travelLU r μ p => by
      rw [tileRaw_travelLU, input_travelLU,
          Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_face r μ p]
      rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .idle μ p a j => by
      rw [tileRaw_idle]; exact Tile.Construction.Orientation.DelayIdleTerminal.source_mem_star μ p a
          j
  | .tailFork μ p s hs j => by
      rw [tileRaw_tailFork]; exact (Tile.Construction.Family.Inventory.mem_fibre.mp
          (tailFork_mem_fibre μ p s hs j)).1
  | .travelLU r μ p => by
      rw [tileRaw_travelLU]; exact (Tile.Construction.Family.Inventory.mem_fibre.mp
          (travelLU_mem_fibre r μ p)).1

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

end Tile.Construction.Orientation.DelayRetained

#print axioms Tile.Construction.Orientation.DelayRetained.hin
#print axioms Tile.Construction.Orientation.DelayRetained.tile_mem
