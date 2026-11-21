/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
All-frame label exclusion for the actual even periodic-return source family.
The checked map uses production Family.map and actual Tile.Construction.Labels.SourceSpell.frame.
The final Tile.Construction.Frames.Frozen/seamRepairAll installation adapter is a separate obligation.
-/
module
public import Tile.Construction.Return.PeriodicReturnEvenExclusion
public import Tile.Construction.Labels.SourceLabelGrammar

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Index
open Tile.Construction.Prefix.Return
open Tile.Construction.Labels.SourceLabelGrammar

/-- Closed is proved from the final literal; no restriction on the decimal index. -/
theorem lab_closed (phase : String) (n : Nat) : Closed (lab phase n) :=
  lastChar_append ("c43-r1-Q6SER-periodic-return[" ++ phase ++ "," ++ toString n)
    (b := "]") (by decide)

theorem spell_closed (p : Port) : Closed (spell p) := by
  cases p with
  | entrance n => exact lab_closed _ _
  | middle n => exact lab_closed _ _
  | terminal n => exact lab_closed _ _
  | forkIn => rfl
  | continuePort => rfl
  | stopPort => rfl
  | fromHead => rfl
  | toQ0 => rfl

end Tile.Construction.Return.PeriodicReturnFibres
