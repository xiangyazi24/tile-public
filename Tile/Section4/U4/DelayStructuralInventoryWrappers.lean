/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralSpellingFields
public import Tile.Section4.U4.R5PartialCatalog
public import Tile.Section4.U4.DelayStructuralFrameExclusion

@[expose] public section


/-! A semantic wrapper view of the installed inventory, followed by an exact
DELAY receiver-fibre reduction. Classification follows family constructors and
physical frame definitions; it never inspects stock rows or family-name strings.
The residual includes frame-zero sources and nonuniform boundary families. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralInventoryWrappers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.DelayStructuralCore DelayStructuralSpelling

/-- Physical wrapper constructors whose receiver exclusions are uniform. -/
inductive WrapperView where
  | frozen (frame : Fin 4) (source : Family String)
  | tagged (frame : Fin 4)
  | residual

/-- Read actual wrapper structure, retaining the source and the physical frame.
BGATE_SIDE, CBP, origin boundary families and seed remain outside this view. -/
def wrapperView : Fam → WrapperView
  | .cdprime j => .frozen j CDprimeString.base
  | .drp j => .frozen j DRPString.base
  | .f j => .tagged j
  | .fan s => .frozen (FanString.outerFrame s) (FanString.sourceFamily s)
  | .fup s => .frozen (FupString.outerFrame s) (FupString.sourceFamily s)
  | .leg j => .frozen j (FrozenFrameFamilies.source .leg)
  | .q6d j => .frozen j (FrozenFrameFamilies.source .q6d)
  | .q6eStitch j => .frozen j (FrozenFrameFamilies.source .q6estitch)
  | .q6e j => .frozen j R5Q6Lo3Q6EStructural.sourceBase
  | .race55 j => .frozen j Race55Source.stringFamily
  | .ret j => .frozen j ReturnStructural.base
  | .retSide s j => .frozen j (ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s))
  | .z10b j => .frozen j Z10BStructural.base
  | _ => .residual

/-- Every recognized nonzero frozen wrapper is the actual installed family. -/
theorem frozen_view_sound (f : Fam) (j : Fin 4) (F : Family String)
    (hv : wrapperView f = .frozen j F) (hj : j ≠ 0) :
    r5Inventory.family f = FrozenFrames.family j F := by
  cases f <;> cases hv
  all_goals
    have hn := fun h => hj (Fin.ext h)
    simp only [Fin.val_zero] at hn
    simp only [r5Inventory,PartialCatalog.finalInventory,PartialCatalog.family,
      partialCatalog,Option.get_some,CDprimeString.family,DRPString.frame,
      FanString.family,FupString.family,FrozenFrameFamilies.frame,
      R5Q6Lo3Q6EStructural.sourceFamily,ReturnSideStructural.retFamily,ReturnSideStructural.sideFamily,
      z10bFamily,if_neg hn]
  all_goals rfl

/-- The tagged view is the actual five-component F0 source action. -/
theorem tagged_view_sound (f : Fam) (j : Fin 4)
    (hv : wrapperView f = .tagged j) :
    r5Inventory.family f = FamilyF0Structural.family j := by
  cases f <;> cases hv
  rfl

/-- Retain exactly the wrappers at frame zero and the nonuniform sources. -/
def Remaining (f : Fam) : Prop :=
  match wrapperView f with
  | .frozen j _ | .tagged j => j = 0
  | .residual => True

instance : DecidablePred Remaining := fun f => by
  unfold Remaining
  cases wrapperView f <;> infer_instance

/-- The side-dependent FAN wrapper remains exactly at source side zero. -/
theorem remaining_fan (s : Fin 4) : Remaining (.fan s) ↔ s = 0 := by
  change FanString.outerFrame s = 0 ↔ s = 0
  simp only [FanString.outerFrame,Fin.ext_iff,Fin.val_mk,Fin.val_zero]
  omega

/-- FUP uses the same inverse-side physical frame as FAN. -/
theorem remaining_fup (s : Fin 4) : Remaining (.fup s) ↔ s = 0 :=
  remaining_fan s

/-- The receiver union over only the remaining actual installed families. -/
def residualFibre (e : Direction 3) (p : GluePort String) :
    Finset (PhysicalTile 3 String) :=
  (Finset.univ.filter Remaining).biUnion fun f => (r5Inventory.family f).fibre e p

#print axioms remaining_fan
#print axioms remaining_fup
#print axioms frozen_view_sound
#print axioms tagged_view_sound
end Tile.Section4.U4.DelayStructuralInventoryWrappers
