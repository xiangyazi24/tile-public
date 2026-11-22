/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.SpellingFields
public import Tile.Construction.Labels.PartialCatalog
public import Tile.Construction.Passes.Delay.FrameExclusion

@[expose] public section


/-! A semantic wrapper view of the installed inventory, followed by an exact
DELAY receiver-fibre reduction. Classification follows family constructors and
physical frame definitions; it never inspects stock rows or family-name strings.
The residual includes frame-zero sources and nonuniform boundary families. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.InventoryWrappers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

/-- Physical wrapper constructors whose receiver exclusions are uniform. -/
inductive WrapperView where
  | frozen (frame : Fin 4) (source : Tile.Construction.Family.Family String)
  | tagged (frame : Fin 4)
  | residual

/-- Read actual wrapper structure, retaining the source and the physical frame.
BGATE_SIDE, CBP, origin boundary families and seed remain outside this view. -/
def wrapperView : Fam → WrapperView
  | .cdprime j => .frozen j Tile.Construction.Labels.CDprimeString.base
  | .drp j => .frozen j Tile.Construction.Labels.DRPString.base
  | .f j => .tagged j
  | .fan s => .frozen (Tile.Construction.Passes.Fan.String.outerFrame s)
                  (Tile.Construction.Passes.Fan.String.sourceFamily s)
  | .fup s => .frozen (Tile.Construction.Passes.Fup.String.outerFrame s)
                  (Tile.Construction.Passes.Fup.String.sourceFamily s)
  | .leg j => .frozen j (Tile.Construction.Frames.FrozenFamilies.source .leg)
  | .q6d j => .frozen j (Tile.Construction.Frames.FrozenFamilies.source .q6d)
  | .q6eStitch j => .frozen j (Tile.Construction.Frames.FrozenFamilies.source .q6estitch)
  | .q6e j => .frozen j Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
  | .race55 j => .frozen j Tile.Construction.Race.Race55Source.stringFamily
  | .ret j => .frozen j Tile.Construction.Return.SourceDecomposition.base
  | .retSide s j => .frozen j (Tile.Construction.Return.Side.sideBase
      (Tile.Construction.Return.Side.sideOfId s))
  | .z10b j => .frozen j Tile.Construction.FrameZero.Z10BStructural.base
  | _ => .residual

/-- Retain exactly the wrappers at frame zero and the nonuniform sources. -/
def Remaining (f : Fam) : Prop :=
  match wrapperView f with
  | .frozen j _ | .tagged j => j = 0
  | .residual => True

instance : DecidablePred Remaining := fun f => by
  unfold Remaining
  cases wrapperView f <;> infer_instance

end Tile.Construction.Passes.Delay.InventoryWrappers
