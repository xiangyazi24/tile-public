/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChoice
public import Tile.Section4.Round3.PassDriverBFSelectTable
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-!
# A source certificate for the native SELECT choice pass

The certificate retains the source driver's obligations and states how receiver
sets transport into a joint system away from exceptional faces. Its fibre lemma
turns a source two-choice receiver equation into an equation about the installed
inventory, without inspecting the inventory's families.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectCertSel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect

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

/-- At an ordinary choice face, a source receiver pair becomes exactly the
corresponding fibre of the installed String inventory, provided the joint
system uses that stock and has positive glue strengths. -/
theorem commit_fibre_of_source_pair
    {T : BFSelectTable} {S : System 3 Label}
    {f : PTile → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3}
    {U : System 3 String} {X : PTile → Direction 3 → Prop}
    (hcert : CertSel T S f σ U X)
    {current take skip : PTile} {out : Direction 3} {l : String}
    (hoff : ¬ X current out)
    (hlabel : (f current) (σ out) = some l)
    (hsrc : incomingTiles S current out = {take, skip})
    (hstockU : U.tileSet = Tile.Section4.U4.R5Inventory.r5Inventory.stock)
    (hposU : ∀ g, 0 < U.glue.strength g) :
    Tile.Section4.U4.R5Inventory.r5Inventory.fibre
        (σ out).opposite (some l) = {f take, f skip} := by
  rw [← Tile.Section4.U4.Inventory.incomingTiles_eq_fibre
    _ U hstockU hposU (f current) (σ out) l hlabel]
  rw [hcert.recv current out hoff, hsrc]
  simp

#print axioms commit_fibre_of_source_pair

end Tile.Section4.Round3.R5SelectCertSel
