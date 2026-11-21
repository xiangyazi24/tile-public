/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Spelling

@[expose] public section


/-!
# Spelling facts of the DELAY stock (statement only)

`SpellFacts`: the DELAY source spelling is injective on the labels that occur on faces of the
operational DELAY stock, and no stock face carries the unused excursion label.  It is proved in
`Tile.Construction.Passes.Delay.SpellInj.spellFacts_holds` and consumed (as a hypothesis) in `Tile.Construction.Passes.Delay.NativeLaw`.

The two cannot be imported together at this pin: every DELAY spelling-injectivity module
(`Tile.Construction.Passes.Delay.NorthSupportSpelling`, `…GuideSpelling`, `…WestSpellingInj`, `…RouteSpelling`,
`…ResetSpelling`, hence `…FaceSupport`, `…LabelPartition`) and `Tile.Construction.Family.F0DelayTagged` (hence the
whole platform) each generate `Tile.Construction.Passes.Delay.Spelling.gateSpell.eq_1` locally (`simp
[gateSpell]`), and Lean refuses to import two modules that both contain it.  Realizing
`gateSpell.eq_1` once in `Tile.Construction.Passes.Delay.Spelling` itself removes the clash; then
`Tile.Construction.Passes.Delay.NativeLaw` can import `Tile.Construction.Passes.Delay.SpellInj` and discharge the hypothesis.

This module imports only `Tile.Construction.Passes.Delay.Spelling`, so both sides can import it.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Core (Label)

/-- A label occurring on a face of a tile of the operational DELAY stock. -/
def StockLabel (g : Label) : Prop :=
  ∃ t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock, ∃ d, t d = some g

/-- **The spelling facts of the stock**: no excursion label occurs, and the source spelling is
injective on stock labels. -/
structure SpellFacts : Prop where
  noExcursion : ∀ μ p k x, ¬ StockLabel (.excursion μ p k x)
  inj : ∀ a b, StockLabel a → StockLabel b →
    Tile.Construction.Passes.Delay.Spelling.spell a =
      Tile.Construction.Passes.Delay.Spelling.spell b → a = b
  /-- A north spelling has only its north preimage (any label). -/
  north_pre : ∀ (g : Label) (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (a : Tile.Construction.Passes.Delay.Core.NorthPort),
    Tile.Construction.Passes.Delay.Spelling.spell g =
      Tile.Construction.Passes.Delay.NorthSpelling.spell μ a → g = .north μ a

end Tile.Construction.Passes.Delay.SpellFacts
