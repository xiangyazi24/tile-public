/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationCone
public import Tile.Section4.Round3.R5StarOrientationDelayIdleTerminal

@[expose] public section


/-!
# Orientation cone, retained DELAY roles: the idle-prefix terminal and its receivers

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`) for the F/DELAY
component, in the shape of `R5StarOrientationOddCore`: the retained DELAY idle-prefix
terminal (`R5StarOrientationDelayIdleTerminal.source`, every mode, parity, idle control state
and frame), the retained DELAY tail fork of a continuing key (the terminal's unique U*
receiver, input `rotDir j xp`) and the TRAVEL initial reader `renderedLU` (the unique U*
receiver of the DELAY gate label, input `zm`; it is the `travel` child of the deposit block).

Each role is given its certificate tile (`tile`: U* membership and nonblankness from the
repaired-fibre modules) and its designated input (`input`).  `Case s` is the `ConeLaw` clause
of one source.  `idle_case` translates the whole-U* law
`R5StarOrientationDelayIdleTerminal.source_positive_contact`: every positive U* bond of the
terminal is on its input, or the partner is the tail fork source with input the opposite face.

Not here: the tail fork's own outgoing law (its `lowerStart`/`upperStart` outputs) and the
TRAVEL reader's law; their receivers are DELAY/TRAVEL-internal labels for which no whole-U*
fibre exists yet (the repaired fibres cover only the reset, tail and gate labels).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationDelayRetained

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl
open DelayDepositP5Boundary DelayDepositFBoundary
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock nonblank)
open R5StarOrientationDelayIdleTerminal (IdleState)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The retained DELAY sources of this block: idle-prefix terminals, continuing tail forks and
the TRAVEL initial reader of the gate label. -/
inductive Src where
  | idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4)
  | tailFork (μ : Mode) (p : Parity) (s : DState)
      (hs : DelayStructuralWest.continuing (keyOf s) = true) (j : Fin 4)
  | travelLU (r : Fin 4) (μ : Mode) (p : Parity)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .idle μ p a j => R5StarOrientationDelayIdleTerminal.source μ p a j
  | .tailFork μ p s _ j =>
      dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile μ p (keyOf s))
  | .travelLU r μ p => DelayDepositTravelBoundary.renderedLU r μ p

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .idle _ _ a j => R5StarOrientationDelayIdleTerminal.pred a j
  | .tailFork _ _ _ _ j => (FrameAction.standard String).rotDir j xp
  | .travelLU _ _ _ => zm

theorem tileRaw_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    tileRaw (.idle μ p a j) = R5StarOrientationDelayIdleTerminal.source μ p a j := rfl

theorem tileRaw_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : DelayStructuralWest.continuing (keyOf s) = true) (j : Fin 4) :
    tileRaw (.tailFork μ p s hs j) =
      dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile μ p (keyOf s)) := rfl

theorem tileRaw_travelLU (r : Fin 4) (μ : Mode) (p : Parity) :
    tileRaw (.travelLU r μ p) = DelayDepositTravelBoundary.renderedLU r μ p := rfl

theorem input_idle (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    input (.idle μ p a j) = R5StarOrientationDelayIdleTerminal.pred a j := rfl

theorem input_tailFork (μ : Mode) (p : Parity) (s : DState)
    (hs : DelayStructuralWest.continuing (keyOf s) = true) (j : Fin 4) :
    input (.tailFork μ p s hs j) = (FrameAction.standard String).rotDir j xp := rfl

theorem input_travelLU (r : Fin 4) (μ : Mode) (p : Parity) : input (.travelLU r μ p) = zm := rfl

/-! ## The two receivers as members of their singleton U* fibres -/

theorem tailFork_mem_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : DelayStructuralWest.continuing (keyOf s) = true) (j : Fin 4) :
    dlyRenderedTile j (DelayStructuralRouteContinuation.tailForkTile μ p (keyOf s)) ∈
      starInventory.fibre ((FrameAction.standard String).rotDir j xp)
        (some (framedQuery (.tail μ p (keyOf s)) j)) := by
  rw [DelayDepositRepairFibres.continuing_tail_fibre j μ p s hs]
  exact Finset.mem_singleton_self _

theorem travelLU_mem_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    DelayDepositTravelBoundary.renderedLU r μ p ∈ starInventory.fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p, r))) := by
  rw [DelayDepositRepairFibres.travel_gate_fibre r μ p]
  exact Finset.mem_singleton_self _

/-! ## Inputs are nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .idle μ p a j => by
      rw [tileRaw_idle, input_idle]
      exact Option.isSome_iff_ne_none.mpr
        (R5StarOrientationDelayIdleTerminal.pred_nonblank μ p a j)
  | .tailFork μ p s hs j => by
      rw [tileRaw_tailFork, input_tailFork, (Inventory.mem_fibre.mp (tailFork_mem_fibre μ p s hs j)).2]
      rfl
  | .travelLU r μ p => by
      rw [tileRaw_travelLU, input_travelLU, DelayDepositTravelBoundary.renderedLU_face r μ p]
      rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .idle μ p a j => by
      rw [tileRaw_idle]; exact R5StarOrientationDelayIdleTerminal.source_mem_star μ p a j
  | .tailFork μ p s hs j => by
      rw [tileRaw_tailFork]; exact (Inventory.mem_fibre.mp (tailFork_mem_fibre μ p s hs j)).1
  | .travelLU r μ p => by
      rw [tileRaw_travelLU]; exact (Inventory.mem_fibre.mp (travelLU_mem_fibre r μ p)).1

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- Idle-prefix terminals: the only non-input positive contact is the retained tail fork of the
same (continuing) idle key, a source of this block with input `rotDir j xp`. -/
theorem idle_case (μ : Mode) (p : Parity) (a : IdleState) (j : Fin 4) :
    Case (.idle μ p a j) := by
  intro u e hu hpos
  rw [tileRaw_idle] at hpos
  rcases R5StarOrientationDelayIdleTerminal.source_positive_contact μ p a j u hu e hpos with
    h | ⟨hx, hd⟩
  · left; rw [input_idle]; exact h
  · right
    refine ⟨.tailFork μ p a.val (R5StarOrientationDelayIdleTerminal.idle_continuing a) j, ?_, ?_⟩
    · rw [tileRaw_tailFork, hx]; rfl
    · rw [input_tailFork]; exact hd.symm

end Tile.Section4.Round3.R5StarOrientationDelayRetained

#print axioms Tile.Section4.Round3.R5StarOrientationDelayRetained.hin
#print axioms Tile.Section4.Round3.R5StarOrientationDelayRetained.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationDelayRetained.idle_case
