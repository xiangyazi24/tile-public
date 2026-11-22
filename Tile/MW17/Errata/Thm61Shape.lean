/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Thm_MW17_shape
import Tile.Simulation.Zone

/-!
# MW17 Theorem 6.1: printed shape form versus `EquivalentProductions`

Checked 2026-11-11 (controller, realplane stage). * `EquivalentProductions` implies the printed
seed-domain and terminal-domain equalities, so refuting the
  printed shape data is the stronger negative statement.
* `printed_theorem_six_one_repaired`: the printed shape statement holds under the E3 fixed-witness
  order, one global clean-mapping premise on producible source assemblies, and the threshold `20
  (|U| + 1)`.
-/

namespace Tile.MW17.ErrataProofSteps

universe u v

section ShapeBridge

variable {Label : Type v} [DecidableEq Label]
variable (S : Tile.ATAM.System 2 Label) (N : ℕ) (m : ℕ+)
variable
  (R : Tile.Blocks.Representation 2 2 m
    (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
    (Tile.ATAM.TileType 2
      (Tile.ATAM.GluePort (_root_.MW17.FlippedL.Label.{u} N))))

/-- Full production equivalence implies the terminal-domain equality printed
in MW17 Theorem 6.1.  This forgets target tile values but not terminality. -/
theorem equivalentProductions_implies_terminal_shapes
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.EquivalentTerminalShapes S N m R := by
  unfold _root_.MW17.EquivalentTerminalShapes
  unfold _root_.MW17.RepresentedTerminalShapes
  unfold _root_.MW17.TargetTerminalShapes
  apply Set.ext
  intro D
  constructor
  · rintro ⟨a, ha, hterminal, hD⟩
    obtain ⟨b, hb, hbterminal, hvalue⟩ :=
      hEP.terminal_sound ha hterminal
    exact ⟨b, hb, hbterminal,
      (congrArg (fun c => c.support) hvalue).trans hD⟩
  · rintro ⟨b, hb, hbterminal, hD⟩
    obtain ⟨a, ha, haterminal, hvalue⟩ :=
      hEP.terminal_complete hb hbterminal
    exact ⟨a, ha, haterminal,
      (congrArg (fun c => c.support) hvalue).trans hD⟩

/-- Full production equivalence also implies the printed represented-seed
shape equality.  The stronger typed seed equality is SIM2. -/
theorem equivalentProductions_implies_seed_shape
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.SeedShapeMatches S N m R := by
  unfold _root_.MW17.SeedShapeMatches
  exact congrArg (fun c => c.support)
    (Tile.Simulation.represented_seed_eq hEP)

/-- The exact positive implication needed to compare the two negative
statements: production equivalence is stronger than the printed shape data. -/
theorem equivalentProductions_implies_printed_shape_data
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.SeedShapeMatches S N m R ∧
      _root_.MW17.EquivalentTerminalShapes S N m R := by
  exact ⟨equivalentProductions_implies_seed_shape S N m R hEP,
    equivalentProductions_implies_terminal_shapes S N m R hEP⟩

/-- Consequently, refuting the printed shape data is a strictly stronger kind
of negative conclusion than refuting `EquivalentProductions`. -/
theorem printed_shape_negation_implies_production_negation
    (hshape : ¬ (_root_.MW17.SeedShapeMatches S N m R ∧
      _root_.MW17.EquivalentTerminalShapes S N m R)) :
    ¬ Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N) := by
  intro hEP
  exact hshape
    (equivalentProductions_implies_printed_shape_data S N m R hEP)

/-- Cheapest faithful true wrapper around the landed shape theorem.

Repairs made explicit:
* E3: `N` is fixed before the target-dependent scale and representation;
* E3's omitted clean-map clause is supplied globally on producible sources;
* MW17-SEED: the threshold is the proved `20 (|U|+1)`, not printed `10|U|`
  (`MW17.thm_6_1` now proves the printed `10|U|` with the same clean clauses; this wrapper keeps the
  wider form, so at the printed threshold it is `MW17.not_printedShapeData_of_globalClean`).
-/
theorem printed_theorem_six_one_repaired
    (htemp : S.TemperatureOne)
    (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (hclean : ∀ a : S.State, S.Producible a →
      R.MapsCleanly (Tile.Blocks.SliceEmbedding.sameDimension 2) a.1) :
    ¬ (_root_.MW17.SeedShapeMatches S N m R ∧
      _root_.MW17.EquivalentTerminalShapes S N m R) := by
  rintro ⟨hseed, hshapes⟩
  exact (_root_.MW17.not_equivalentTerminalShapes_of_seed_terminal_clean_wide S htemp N hN m R hseed
    (hclean S.seedState (Tile.ATAM.System.seed_producible S))
    (fun a ha _ => hclean a ha)) hshapes

end ShapeBridge

end Tile.MW17.ErrataProofSteps
