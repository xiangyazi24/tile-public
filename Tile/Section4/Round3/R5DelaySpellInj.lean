/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5DelaySpellFacts
public import Tile.Section4.U4.FamilyF0DelayTagged
public import Tile.Section4.U4.DelayStructuralFaceSupport
public import Tile.Section4.U4.DelayStructuralNorthSupportSpelling
public import Tile.Section4.U4.DelayStructuralGuideSpelling
public import Tile.Section4.U4.DelayStructuralResetSupport
public import Tile.Section4.U4.DelayStructuralWestSpellingInj
public import Tile.Section4.U4.DelayStructuralRouteSpelling

@[expose] public section


/-!
# The DELAY source spelling is injective on the stock labels

`spellFacts_holds : SpellFacts`.  Every stock label is implemented (`source_implemented`), and
equal spellings determine the label class by class: north, guide, west, route by their query
preimages (`north_preimage`, `guide_preimage`, `west_preimage`, `route_preimage`), gate by
`gateSpell_injective` (after `spelling_component`), reset start by `resetStart_preimage` and the
actual stock tokens (`source_reset_support`: every stock reset token is `resetToken s`, and
`reset_state_spelling_injective`).

Restored from 19f4bd6f42889e1150bd60098411837dc4e1e998 using only the
necessary source-support and scalar inverse proofs. The aggregate imports
current `FamilyF0DelayTagged` to test the historical equation-lemma conflict.
The inverse proofs unfold long-string definitions before simplification;
no source labels, stock definitions, or resource limits are changed.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5DelaySpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralCore (Label)
open Tile.Section4.Round3.R5DelaySpellFacts (StockLabel SpellFacts)

theorem stock_implemented {g : Label} (h : StockLabel g) :
    DelayStructuralFaceSupport.Implemented g := by
  obtain ⟨t, ht, d, hd⟩ := h
  exact DelayStructuralFaceSupport.source_implemented t ht d g hd

/-- **The source spelling is injective on stock labels.** -/
theorem spell_inj_stock {a b : Label} (ha : StockLabel a) (hb : StockLabel b)
    (h : DelayStructuralSpelling.spell a = DelayStructuralSpelling.spell b) : a = b := by
  cases b with
  | north μ x => exact DelayStructuralNorthSpellingInj.north_preimage a μ x h
  | guide μ p s x => exact DelayStructuralGuideSpelling.guide_preimage a μ p s x h
  | resetStart μ p tok =>
    obtain ⟨tok', rfl, hts⟩ := DelayStructuralResetSpelling.resetStart_preimage a μ p tok h
    obtain ⟨t1, ht1, d1, hd1⟩ := ha
    obtain ⟨t2, ht2, d2, hd2⟩ := hb
    obtain ⟨s1, rfl⟩ := DelayStructuralResetLabels.source_reset_support t1 ht1 d1 μ p tok' hd1
    obtain ⟨s2, rfl⟩ := DelayStructuralResetLabels.source_reset_support t2 ht2 d2 μ p tok hd2
    rw [DelayStructuralResetSpelling.reset_state_spelling_injective hts]
  | west w => exact DelayStructuralWestSpelling.west_preimage a w h
  | route μ p k x => exact DelayStructuralRouteSpelling.route_preimage a μ p k x h
  | gate μ p =>
    cases a with
    | gate ν q =>
      have h' : DelayStructuralSpelling.gateSpell ν q = DelayStructuralSpelling.gateSpell μ p := h
      cases ν <;> cases q <;> cases μ <;> cases p <;>
        first
        | rfl
        | (exfalso; revert h'; decide)
    | north ν x =>
      exact absurd (DelayStructuralNorthSpellingInj.north_preimage _ ν x h.symm) (by simp)
    | guide ν q t x =>
      exact absurd (DelayStructuralGuideSpelling.guide_preimage _ ν q t x h.symm) (by simp)
    | resetStart ν q k =>
      obtain ⟨tok, he, -⟩ := DelayStructuralResetSpelling.resetStart_preimage _ ν q k h.symm
      cases he
    | west w =>
      exact absurd (DelayStructuralWestSpelling.west_preimage _ w h.symm) (by simp)
    | route ν q k x =>
      exact absurd (DelayStructuralRouteSpelling.route_preimage _ ν q k x h.symm) (by simp)
    | excursion ν q k x =>
      exact absurd (stock_implemented ha) (by simp [DelayStructuralFaceSupport.Implemented])
  | excursion μ p k x =>
    exact absurd (stock_implemented hb) (by simp [DelayStructuralFaceSupport.Implemented])

/-- **The spelling facts of the DELAY stock.** -/
theorem spellFacts_holds : SpellFacts where
  noExcursion μ p k x h := by
    have := stock_implemented h
    simp [DelayStructuralFaceSupport.Implemented] at this
  inj _ _ ha hb h := spell_inj_stock ha hb h
  north_pre g μ a h := DelayStructuralNorthSpellingInj.north_preimage g μ a h

end Tile.Section4.Round3.R5DelaySpellInj

#print axioms Tile.Section4.Round3.R5DelaySpellInj.spell_inj_stock
#print axioms Tile.Section4.Round3.R5DelaySpellInj.spellFacts_holds

#check @Tile.Section4.Round3.R5DelaySpellInj.spell_inj_stock
#check Tile.Section4.Round3.R5DelaySpellInj.spellFacts_holds
