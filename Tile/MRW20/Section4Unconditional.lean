/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Headline
import Tile.MRW20.WestGlues
import Tile.MRW20.EastSpans
import Tile.MRW20.SpanShield

/-!
# MRW20 Section 4 lemmas, unconditional

The Section 4 lemmas are proved in their source modules with the Shield lemma (Lemma 3.1) as an
explicit argument `shieldLemma : ShieldLemmaStatement Label`. Lemma 3.1 is now proved
(`Tile.MRW20.lemma_3_1`, `Headline.lean`), so each lemma holds with exactly its printed hypotheses.
This module exports those instances under the paper's numbering, in the namespace
`Tile.MRW20.Unconditional` (the unqualified names keep their conditional form for existing
consumers). Corollary 4.4 (both forms) and Theorem 4.6 are exported in `Section4Public.lean` and
`Headline.lean`. Coverage audit the source analysis (list D).
-/

namespace Tile
namespace MRW20
namespace Unconditional

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label]

/-- **MRW20 Lemma 4.2** (repaired, MRW20-S06), without the Shield parameter: `|T| + 1` glues
visible from the south and pointing west force pumpable or fragile. -/
theorem lemma_4_2 (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P) (hlast : LastUniqueEast S P)
    (W : Finset ℕ) (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a south ∧ GluePoints P a west) :
    PumpableOrFragile S P :=
  MRW20.lemma_4_2 lemma_3_1 htemp hP hlast W hW hWv

/-- **MRW20 Lemma 4.2**, the northern-visibility form, without the Shield parameter. -/
theorem lemma_4_2_north (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P) (hlast : LastUniqueEast S P)
    (W : Finset ℕ) (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a north ∧ GluePoints P a west) :
    PumpableOrFragile S P :=
  MRW20.lemma_4_2_north lemma_3_1 htemp hP hlast W hW hWv

/-- **MRW20 Lemma 4.3** (repaired, MRW20-S07/S08/S09), without the Shield parameter. -/
theorem lemma_4_3 (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P) (hlast : LastUniqueEast S P)
    {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ a : ℤ, q 0 ≤ a ∧ a ≤ q 0 + S.tileSet.card + S.seed.support.ncard ∧
        (a < P.last.1 0 → a ∉ exceptionalColumns S P) ∧
        ∀ x, a ≤ x → x < P.last.1 0 → x ∉ exceptionalColumns S P →
          ∃ s n, SpanOnColumn S P s n x ∧ SpanPointsEast P s n :=
  MRW20.lemma_4_3 lemma_3_1 htemp hP hlast hq

/-- **MRW20 Lemma 4.5**, "up" orientation, without the Shield parameter. -/
theorem lemma_4_5_up (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P) (hlast : LastUniqueEast S P)
    {s n s' n' : ℕ} (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hup : s ≤ n) (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P :=
  MRW20.lemma_4_5_up lemma_3_1 htemp hP hlast hS hS' he he' hup hcls hx hh

/-- **MRW20 Lemma 4.5** (repaired, MRW20-S11/S12), without the Shield parameter. -/
theorem lemma_4_5 (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P) (hlast : LastUniqueEast S P)
    {s n s' n' : ℕ} (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P :=
  MRW20.lemma_4_5 lemma_3_1 htemp hP hlast hS hS' he he' hcls hx hh

end Unconditional
end MRW20
end Tile
