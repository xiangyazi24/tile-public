/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ScanRight
import Tile.MW17.Thm_MW17_shape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Theorem 1.2: the derivation from the Section 7 shape reduction

`thm_1_2_of_reduction` is the proof of `thm_1_2` with `section7_shape_reduction` taken as
a hypothesis (`Section7Conclusion` is its conclusion, verbatim), via
`not_equivalentTerminalShapes_of_nonemptyDecodes_wide`;
`scanRight_satisfies_thm_1_2_hypotheses_of_reduction` is the proof of the witness
`scanRight_satisfies_thm_1_2_hypotheses`.  See `notes/THM12-613.md`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

/-- The conclusion of `section7_shape_reduction`, for one instance (verbatim, as a predicate on
`F'`). -/
def Section7Conclusion
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (F' : SimulatorFamily (Section7Label Label)) : Prop :=
  IsSection7Augmentation F H t B F' ∧
  F'.tileSet.card ≤ F.tileSet.card + 2 ∧
  ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
    ∃ N : ℕ, ∃ m : ℕ+,
    ∃ R : Representation 2 2 m
      (TTy (Section7Label Label))
      (TTy (FlippedL.Label.{u} N)),
      (m : ℕ) = 2 * B x.length ∧
      N + 1 = t x.length / 2 ∧
      ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
      SeedShapeMatches (F'.system x) N m R ∧
      EquivalentTerminalShapes (F'.system x) N m R

/-- The contradiction of Theorem 1.2, given the Section 7 shape reduction for this instance. -/
theorem thm_1_2_of_reduction
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hred : BoundedSimulation M t s B F H → (∃ x : BoundedTM.Input, M.Accepts x) →
      ∃ F' : SimulatorFamily (Section7Label Label), Section7Conclusion.{u, v, w} M t B F H F') :
    ¬ BoundedSimulation M t s B F H := by
  intro hsim
  obtain ⟨x0, hacc0, -⟩ := hlarge 0
  obtain ⟨F', -, hcard, hshape⟩ := hred hsim ⟨x0, hacc0⟩
  obtain ⟨x, hacc, hK⟩ := hlarge (40 * (F.tileSet.card + 3) + 2)
  obtain ⟨N, m, R, -, hN1, hdec, hseed, hshapes⟩ := hshape x hacc (by omega)
  have hN : 20 * ((F'.system x).tileSet.card + 1) ≤ N := by
    rw [F'.same_tileSet x]
    omega
  exact not_equivalentTerminalShapes_of_nonemptyDecodes_wide.{u} (F'.system x) (F'.temperatureOne x)
      N hN m R
    (fun c hc => ⟨_, hdec.2 c hc⟩) hseed hshapes

/-- Existential headline, given the reduction for the scanner. -/
theorem scanRight_satisfies_thm_1_2_hypotheses_of_reduction
    (hred : ∀ (Label : Type v) [DecidableEq Label] (F : SimulatorFamily Label) (B : ℕ → ℕ)
        (H : TTy Label),
      BoundedSimulation BoundedTM.scanRightMachine (fun n => n + 1) (fun n => n + 1) B F H →
      (∃ x : BoundedTM.Input, BoundedTM.scanRightMachine.Accepts x) →
      ∃ F' : SimulatorFamily (Section7Label Label),
        Section7Conclusion.{u, v, 0} BoundedTM.scanRightMachine (fun n => n + 1) B F H F') :
    ∃ M : BoundedTM.Machine BoundedTM.ScanState,
      M.HaltsWithinTimeSpace (fun n => n + 1) (fun n => n + 1) ∧
      M.AcceptingTimeUnbounded (fun n => n + 1) ∧
      ∀ (Label : Type v) [DecidableEq Label],
        ¬ ∃ (F : SimulatorFamily Label) (B : ℕ → ℕ) (H : TTy Label),
          BoundedSimulation M (fun n => n + 1) (fun n => n + 1) B F H :=
  ⟨BoundedTM.scanRightMachine, BoundedTM.scan_bounds, BoundedTM.scan_unbounded,
    fun Label _ ⟨F, B, H, hsim⟩ =>
      thm_1_2_of_reduction.{u} BoundedTM.scanRightMachine _ _ B BoundedTM.scan_unbounded F H
        (hred Label F B H) hsim⟩

end MW17
