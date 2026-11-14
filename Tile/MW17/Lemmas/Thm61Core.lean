/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CombInst
import Tile.MW17.Errata.SingletonInventory
import Tile.MW17.Lemmas.F13Records
import Tile.MW17.Lemmas.F9PUFinite
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.ShapeFactsOfEP
import Tile.MW17.Lemmas.TermShape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F22: the core on `ShapeFacts`

`MW17.Final.shapeFacts_false_of_wide_threshold` (`20 (|U| + 1)`) and
`MW17.shapeFacts_false_of_printed_threshold` (`10 |U|`) are the cores of the wide shape forms and of
`MW17.thm_6_1`; the `20 (|U| + 1)` production negation of earlier versions follows from
`MW17.not_equivalentProductions_flippedL`.

Proof (`shapeFacts_false_of_wide_threshold`, on `MW17.ShapeFacts`): get `hbelow` (F5 `SeedBelow`), `hfin` (F9 `pu_finite_instance`) and the records
(F13 `record_exists`); Theorem C (`Comb.combination`) gives a producible low `α` conflicting with
every h-successful path; `false_of_equivalentProductions_blocker` (TERM1 + TERM2) closes.
-/

namespace MW17.Final

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

/-- The combination proof needs only the shorter geometric clearance. -/
theorem shapeFacts_false_of_short_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : S.tileSet.card * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) : False := by
  obtain ⟨α, hα, hlow, hblock⟩ := MW17.Comb.combination S htemp m
    (MW17.SeedBelow.seed_lt_hHeight S N m hEP)
    (MW17.F9.pu_finite_instance_without_threshold S htemp N m hEP)
    (MW17.F13.record_exists_of_short_clearance S htemp N m hclear hEP)
  exact MW17.TermShape.shapeFacts_false_of_blocker S htemp N m hEP α hα
    (fun p hp => (hlow p hp).ne) hblock

/-- Compatibility core at the original wider clearance. -/
theorem shapeFacts_false_of_wide_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : 2 * S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) : False := by
  apply shapeFacts_false_of_short_clearance S htemp N m ?_ hEP
  nlinarith only [hclear]

/-- The core, on `ShapeFacts` only (no representation, no `EquivalentProductions`), at the
threshold `20 (|U| + 1)`.  A proof target obtained by refactoring the internal proof of Theorem 6.1
to consume `ShapeFacts`; `MW17.thm_6_1` is stated at `10 |U|` with the clean clauses and is proved from
`shapeFacts_false_of_printed_threshold`, while this statement takes the strictly weaker hypothesis
`ShapeFacts`. -/
theorem shapeFacts_false_of_wide_threshold {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) : False := by
  exact shapeFacts_false_of_wide_clearance S htemp N m
    (MW17.TenBound.old_clearance_of_twenty S.tileSet.card (m : ℕ) N m.pos hN) hEP

end MW17.Final

namespace MW17

universe v

/-- The printed threshold supplies the common core. The singleton case uses
finite west/south replay; every larger inventory uses short clearance. -/
theorem shapeFacts_false_of_printed_threshold {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (hshape : ShapeFacts S N m) : False := by
  have hKpos : 0 < S.tileSet.card := (Tile.MW17.inventory_nonempty S).2
  by_cases hKone : S.tileSet.card = 1
  · exact shapeFacts_false_of_singleton_inventory S htemp N m hKone hshape
  · have hKtwo : 2 ≤ S.tileSet.card := by omega
    exact Final.shapeFacts_false_of_short_clearance S htemp N m
      (TenBound.short_window_clearance_of_ten S.tileSet.card (m : ℕ) N hKtwo m.pos hN)
      hshape

end MW17
