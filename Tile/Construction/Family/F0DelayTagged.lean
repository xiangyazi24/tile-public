/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Frames
public import Tile.Construction.Passes.Delay.Spelling
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
The DELAY component of the R5 F0 family in the normalized frame alphabet.
The source gate to the next TRAVEL frame already carries `@F1`; every other
DELAY port is in frame zero. Keeping that one tag in `String × Fin 4` lets
`FrameAction.standard` add outer frame indices modulo four.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Control

abbrev FGlue := String × Fin 4

/-- Source frame-tag serialization, with frame zero untagged. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- The TRAVEL launch spelling before its source `@F1` tag. -/
def gateBase (μ : Mode) (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ ":kTRV.H" ++
    Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ ++ ",3]]]"

/-! The semantic DELAY gate identities are the four mode/parity pairs. Their
tagged and untagged glues share a base spelling; only the frame coordinate
distinguishes the source gate from the corresponding base port. -/

/-- A DELAY gate is identified by its mode and launch parity. -/
abbrev GateKey := Mode × Parity

/-- The source gate glue carries the frame-one tag. -/
def gateTagged (k : GateKey) : FGlue :=
  (gateBase k.1 k.2, 1)

/-- Distinct mode/parity keys have distinct TRAVEL launch base spellings. -/
theorem gateBase_injective :
    Function.Injective (fun k : GateKey => gateBase k.1 k.2) := by
  intro a b h
  have hfinite : ∀ x y : GateKey,
      gateBase x.1 x.2 = gateBase y.1 y.2 → x = y := by decide
  exact hfinite a b h

/-- The source tag retains the full semantic gate identity. -/
theorem gateTagged_injective : Function.Injective gateTagged := by
  intro a b h
  apply gateBase_injective
  exact congrArg Prod.fst h

/-- Factor the existing source spelling without parsing a String suffix. -/
def taggedSpell : Label → FGlue
  | .gate μ p => (gateBase μ p, 1)
  | g => (Tile.Construction.Passes.Delay.Spelling.spell g, 0)

/-- The structural gate constructor uses the corresponding tagged glue. -/
@[simp] theorem taggedSpell_gate (μ : Mode) (p : Parity) :
    taggedSpell (.gate μ p) = gateTagged (μ, p) := rfl

/-- The existing structural DELAY inventory, lifted into the frame alphabet. -/
def dlyTagged : Family FGlue :=
  Tile.Construction.Passes.Delay.Inventory.delayFamily.lift taggedSpell

theorem stock_dlyTagged_image :
    dlyTagged.stock =
      Tile.Construction.Passes.Delay.Inventory.delayFamily.stock.image
        (Tile.ATAM.GlueLift.liftTile taggedSpell) := by
  exact Tile.Construction.Family.Family.stock_lift taggedSpell _

theorem mem_dlyTagged_iff (t : PhysicalTile 3 FGlue) :
    t ∈ dlyTagged.stock ↔
      ∃ s ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
        Tile.ATAM.GlueLift.liftTile taggedSpell s = t := by
  rw [stock_dlyTagged_image]
  exact Finset.mem_image

#print axioms gateBase_injective
#print axioms gateTagged_injective
#print axioms taggedSpell_gate
#print axioms stock_dlyTagged_image
#print axioms mem_dlyTagged_iff
end Tile.Construction.Family.F0DelayTagged
