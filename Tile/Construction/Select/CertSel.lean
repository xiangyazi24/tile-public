/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Choice
public import Tile.Construction.Select.SelectTable
public import Tile.Construction.Labels.PartialCatalog

@[expose] public section


/-!
# A source certificate for the native SELECT choice pass

The certificate retains the source driver's obligations and states how receiver
sets transport into a joint system away from exceptional faces. Its fibre lemma
turns a source two-choice receiver equation into an equation about the installed
inventory, without inspecting the inventory's families.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.CertSel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Choice
open Tile.Construction.Select.Select

/-- The data needed to carry a certified SELECT pass from its source system to
a joint system: temperature one, source driver obligations, and the receiver
image law on faces outside the exception predicate. -/
structure CertSel
    (T : BFSelectTable)
    (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3)
    (U : System 3 String)
    (X : PTile → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  source : T.base.data.driver.Obligations S (selIndex S)
  recv : ∀ t e, ¬ X t e →
    incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f

end Tile.Construction.Select.CertSel
