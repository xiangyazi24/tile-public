/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SpellFacts
public import Tile.Construction.Family.F0DelayTagged
public import Tile.Construction.Passes.Delay.FaceSupport
public import Tile.Construction.Passes.Delay.NorthSupportSpelling
public import Tile.Construction.Passes.Delay.GuideSpelling
public import Tile.Construction.Passes.Delay.ResetSupport
public import Tile.Construction.Passes.Delay.WestSpellingInj
public import Tile.Construction.Passes.Delay.RouteSpelling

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
current `Tile.Construction.Family.F0DelayTagged` to test the historical equation-lemma conflict.
The inverse proofs unfold long-string definitions before simplification;
no source labels, stock definitions, or resource limits are changed.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Core (Label)
open Tile.Construction.Passes.Delay.SpellFacts (StockLabel SpellFacts)

theorem stock_implemented {g : Label} (h : StockLabel g) :
    Tile.Construction.Passes.Delay.FaceSupport.Implemented g := by
  obtain ⟨t, ht, d, hd⟩ := h
  exact Tile.Construction.Passes.Delay.FaceSupport.source_implemented t ht d g hd

/-- **The source spelling is injective on stock labels.** -/
theorem spell_inj_stock {a b : Label} (ha : StockLabel a) (hb : StockLabel b)
    (h : Tile.Construction.Passes.Delay.Spelling.spell a =
        Tile.Construction.Passes.Delay.Spelling.spell b) : a = b := by
  cases b with
  | north μ x => exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage a μ
                  x h
  | guide μ p s x => exact Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage a μ p s x h
  | resetStart μ p tok =>
    obtain ⟨tok', rfl, hts⟩ := Tile.Construction.Passes.Delay.ResetSpelling.resetStart_preimage a μ
        p tok h
    obtain ⟨t1, ht1, d1, hd1⟩ := ha
    obtain ⟨t2, ht2, d2, hd2⟩ := hb
    obtain ⟨s1, rfl⟩ := Tile.Construction.Passes.Delay.StructuralResetLabels.source_reset_support t1
        ht1 d1 μ p tok' hd1
    obtain ⟨s2, rfl⟩ := Tile.Construction.Passes.Delay.StructuralResetLabels.source_reset_support t2
        ht2 d2 μ p tok hd2
    rw [Tile.Construction.Passes.Delay.ResetSpelling.reset_state_spelling_injective hts]
  | west w => exact Tile.Construction.Passes.Delay.WestSpelling.west_preimage a w h
  | route μ p k x => exact Tile.Construction.Passes.Delay.RouteSpelling.route_preimage a μ p k x h
  | gate μ p =>
    cases a with
    | gate ν q =>
      have h' : Tile.Construction.Passes.Delay.Spelling.gateSpell ν q =
          Tile.Construction.Passes.Delay.Spelling.gateSpell μ p := h
      cases ν <;> cases q <;> cases μ <;> cases p <;>
        first
        | rfl
        | (exfalso; revert h'; decide)
    | north ν x =>
      exact absurd (Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage _ ν x
          h.symm) (by simp)
    | guide ν q t x =>
      exact absurd (Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage _ ν q t x h.symm)
          (by simp)
    | resetStart ν q k =>
      obtain ⟨tok, he, -⟩ := Tile.Construction.Passes.Delay.ResetSpelling.resetStart_preimage _ ν q
          k h.symm
      cases he
    | west w =>
      exact absurd (Tile.Construction.Passes.Delay.WestSpelling.west_preimage _ w h.symm) (by simp)
    | route ν q k x =>
      exact absurd (Tile.Construction.Passes.Delay.RouteSpelling.route_preimage _ ν q k x h.symm)
          (by simp)
    | excursion ν q k x =>
      exact absurd (stock_implemented ha)
          (by simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented])
  | excursion μ p k x =>
    exact absurd (stock_implemented hb)
        (by simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented])

/-- **The spelling facts of the DELAY stock.** -/
theorem spellFacts_holds : SpellFacts where
  noExcursion μ p k x h := by
    have := stock_implemented h
    simp [Tile.Construction.Passes.Delay.FaceSupport.Implemented] at this
  inj _ _ ha hb h := spell_inj_stock ha hb h
  north_pre g μ a h := Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage g μ
      a h

end Tile.Construction.Passes.Delay.SpellInj

#print axioms Tile.Construction.Passes.Delay.SpellInj.spell_inj_stock
#print axioms Tile.Construction.Passes.Delay.SpellInj.spellFacts_holds

#check @Tile.Construction.Passes.Delay.SpellInj.spell_inj_stock
#check Tile.Construction.Passes.Delay.SpellInj.spellFacts_holds
