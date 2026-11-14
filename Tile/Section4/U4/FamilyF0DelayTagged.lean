/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Frames
public import Tile.Section4.U4.DelayStructuralSpelling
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

namespace Tile.Section4.U4.FamilyF0DelayTagged

open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralControl

abbrev FGlue := String × Fin 4

/-- Source frame-tag serialization, with frame zero untagged. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- The TRAVEL launch spelling before its source `@F1` tag. -/
def gateBase (μ : Mode) (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++
    Tile.Section4.U4.DelayStructuralWestSpelling.paritySpell p ++ "," ++
    Tile.Section4.U4.DelayStructuralWestSpelling.paritySpell p ++ ":kTRV.H" ++
    Tile.Section4.U4.DelayStructuralWestSpelling.modeSpell μ ++ ",3]]]"

/-! The semantic DELAY gate identities are the four mode/parity pairs. Their
tagged and untagged glues share a base spelling; only the frame coordinate
distinguishes the source gate from the corresponding base port. -/

/-- A DELAY gate is identified by its mode and launch parity. -/
abbrev GateKey := Mode × Parity

/-- The source gate glue carries the frame-one tag. -/
def gateTagged (k : GateKey) : FGlue :=
  (gateBase k.1 k.2, 1)

/-- The base port with the same spelling remains in frame zero. -/
def gateUntagged (k : GateKey) : FGlue :=
  (gateBase k.1 k.2, 0)

/-- Pair each source gate with its untagged base port. -/
def gatePair (k : GateKey) : FGlue × FGlue :=
  (gateTagged k, gateUntagged k)

/-- The four semantic gate/base pairs, independent of packed label indices. -/
def gatePairs : Finset (FGlue × FGlue) :=
  Finset.univ.image gatePair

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

/-- Equality of gate/base pairs implies equality of their semantic keys. -/
theorem gatePair_injective : Function.Injective gatePair := by
  intro a b h
  apply gateBase_injective
  exact congrArg (fun z => z.1.1) h

/-- There is one gate/base pair for each of the four mode/parity keys. -/
theorem gatePairs_card : gatePairs.card = 4 := by
  rw [gatePairs, Finset.card_image_of_injective _ gatePair_injective]
  decide

/-- Factor the existing source spelling without parsing a String suffix. -/
def taggedSpell : Label → FGlue
  | .gate μ p => (gateBase μ p, 1)
  | g => (Tile.Section4.U4.DelayStructuralSpelling.spell g, 0)

/-- The structural gate constructor uses the corresponding tagged glue. -/
@[simp] theorem taggedSpell_gate (μ : Mode) (p : Parity) :
    taggedSpell (.gate μ p) = gateTagged (μ, p) := rfl

/-- Rendering a tagged semantic gate recovers its source gate spelling. -/
theorem render_gateTagged (k : GateKey) :
    render (gateTagged k) =
      Tile.Section4.U4.DelayStructuralSpelling.gateSpell k.1 k.2 := by
  rcases k with ⟨μ, p⟩
  cases μ <;> cases p <;> decide

theorem render_taggedSpell (g : Label) :
    render (taggedSpell g) = Tile.Section4.U4.DelayStructuralSpelling.spell g := by
  cases g <;> try rfl
  case gate μ p => exact render_gateTagged (μ, p)

/-- The existing structural DELAY inventory, lifted into the frame alphabet. -/
def dlyTagged : Family FGlue :=
  Tile.Section4.U4.DelayStructuralInventory.delayFamily.lift taggedSpell

theorem stock_dlyTagged_image :
    dlyTagged.stock =
      Tile.Section4.U4.DelayStructuralInventory.delayFamily.stock.image
        (Tile.ATAM.GlueLift.liftTile taggedSpell) := by
  exact Family.stock_lift taggedSpell _

theorem mem_dlyTagged_iff (t : PhysicalTile 3 FGlue) :
    t ∈ dlyTagged.stock ↔
      ∃ s ∈ Tile.Section4.U4.DelayStructuralInventory.delayFamily.stock,
        Tile.ATAM.GlueLift.liftTile taggedSpell s = t := by
  rw [stock_dlyTagged_image]
  exact Finset.mem_image

#print axioms render_taggedSpell
#print axioms gateBase_injective
#print axioms gateTagged_injective
#print axioms gatePair_injective
#print axioms gatePairs_card
#print axioms taggedSpell_gate
#print axioms render_gateTagged
#print axioms stock_dlyTagged_image
#print axioms mem_dlyTagged_iff
end Tile.Section4.U4.FamilyF0DelayTagged
