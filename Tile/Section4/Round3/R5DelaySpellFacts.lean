/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralSpelling

@[expose] public section


/-!
# Spelling facts of the DELAY stock (statement only)

`SpellFacts`: the DELAY source spelling is injective on the labels that occur on faces of the
operational DELAY stock, and no stock face carries the unused excursion label.  It is proved in
`R5DelaySpellInj.spellFacts_holds` and consumed (as a hypothesis) in `R5DelayNativeLaw`.

The two cannot be imported together at this pin: every DELAY spelling-injectivity module
(`DelayStructuralNorthSupportSpelling`, `…GuideSpelling`, `…WestSpellingInj`, `…RouteSpelling`,
`…ResetSpelling`, hence `…FaceSupport`, `…LabelPartition`) and `FamilyF0DelayTagged` (hence the
whole platform) each generate `DelayStructuralSpelling.gateSpell.eq_1` locally (`simp
[gateSpell]`), and Lean refuses to import two modules that both contain it.  Realizing
`gateSpell.eq_1` once in `DelayStructuralSpelling` itself removes the clash; then
`R5DelayNativeLaw` can import `R5DelaySpellInj` and discharge the hypothesis.

This module imports only `DelayStructuralSpelling`, so both sides can import it.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5DelaySpellFacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralCore (Label)

/-- A label occurring on a face of a tile of the operational DELAY stock. -/
def StockLabel (g : Label) : Prop :=
  ∃ t ∈ Tile.Section4.U4.DelayStructuralInventory.delayFamily.stock, ∃ d, t d = some g

/-- **The spelling facts of the stock**: no excursion label occurs, and the source spelling is
injective on stock labels. -/
structure SpellFacts : Prop where
  noExcursion : ∀ μ p k x, ¬ StockLabel (.excursion μ p k x)
  inj : ∀ a b, StockLabel a → StockLabel b →
    Tile.Section4.U4.DelayStructuralSpelling.spell a =
      Tile.Section4.U4.DelayStructuralSpelling.spell b → a = b
  /-- A north spelling has only its north preimage (any label). -/
  north_pre : ∀ (g : Label) (μ : Tile.Section4.U4.DelayStructuralControl.Mode)
    (a : Tile.Section4.U4.DelayStructuralCore.NorthPort),
    Tile.Section4.U4.DelayStructuralSpelling.spell g =
      Tile.Section4.U4.DelayStructuralNorthSpelling.spell μ a → g = .north μ a

end Tile.Section4.Round3.R5DelaySpellFacts
