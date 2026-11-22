/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeHeadsL
import Tile.Construction.Family.ProbeTailOwnStrings

/-!
# F source exclusion against the combined PROBE/reset/CHAIN heads: the DELAY component

`dly_source_exclusion`: every tagged face label of the operational DELAY family
(`Tile.Construction.Passes.Delay.Inventory.delayFamily`, raw base projection of
`Tile.Construction.Family.F0DelayTagged.taggedSpell`) satisfies
`Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
Tile.Construction.Family.ProbeTailFCombinedTransport.heads`, the DELAY producer of
`Tile.Construction.Family.ProbeTailFSourceExclusion.source_ok_of_components`.

The proof is on the label type alone (`tagged_ok`), so no tile constructor is walked:

* every north17, guide, reset-start, west and route spelling ends with the mode suffix
  `~D`/`~T` (`Tile.Construction.Passes.Delay.WestSpelling.modeSpell`), hence is unframed and not
  closed (`Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK`);
* the gate base `c43-r1-north[north17[base,lo[<p>,<p>:kTRV.H…` and the unused excursion literal
  begin with literals separated from every head.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

namespace FDly

open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem gateBase_stem (μ : Mode) (p : Parity) : Stem
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;>
    (unfold Tile.Construction.Family.F0DelayTagged.gateBase
     simp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
       String.reduceAppend]
     repeat (first
       | exact Stem.lit (by fpl_stem_lit)
       | apply Stem.append))

/-- **Every tagged DELAY label is `OK`.** -/
theorem tagged_ok (a : Label) : OK (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port => exact mode_ok _ μ
  | guide μ p next port =>
      cases port <;> exact mode_ok _ μ
  | excursion μ p k port =>
      exact (show Stem "UNUSED-EXCURSION-LABEL" from Stem.lit (by fpl_stem_lit)).ok
  | resetStart μ p token => exact mode_ok _ μ
  | west g => exact mode_ok _ g.mode
  | route μ p k port => exact mode_ok _ μ
  | gate μ p => exact (gateBase_stem μ p).ok

end FDly

/-- **DELAY source exclusion.** Every tagged face label of the operational DELAY family meets
the combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem dly_source_exclusion :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads
        (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => FDly.tagged_ok a

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.dly_source_exclusion
