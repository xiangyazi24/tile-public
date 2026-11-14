/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFSideHeadsL
import Tile.Section4.Round3.P5TOwnStrings

/-!
# F source exclusion against the combined PROBE/reset/CHAIN heads: the DELAY component

`dly_source_exclusion`: every tagged face label of the operational DELAY family
(`DelayStructuralInventory.delayFamily`, raw base projection of
`FamilyF0DelayTagged.taggedSpell`) satisfies
`OK`, the DELAY producer of
`P5TFSourceExclusion.source_ok_of_components`.

The proof is on the label type alone (`tagged_ok`), so no tile constructor is walked:

* every north17, guide, reset-start, west and route spelling ends with the mode suffix
  `~D`/`~T` (`DelayStructuralWestSpelling.modeSpell`), hence is unframed and not closed
  (`P5TFSourceLeaves.mode_sourceOK`);
* the gate base `c43-r1-north[north17[base,lo[<p>,<p>:kTRV.H…` and the unused excursion literal
  begin with literals separated from every head.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

/-! Copy of `R5StarFProbeDly` with the side-tag aware leaf predicate `R5StarFSide.OK`
(`R5StarFSideStems`): keyed suffixes use `suffix_okS`, mode suffixes `mode_okS`. -/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFSide

namespace FDly

open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ DelayStructuralWestSpelling.modeSpell μ) := by
  apply mode_okS
  cases μ
  · exact Or.inl (by
      rw [P5TOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [P5TOwnStrings.lastChar_append _ (by decide)]; decide)

theorem gateBase_stem (μ : Mode) (p : Parity) : Stem (FamilyF0DelayTagged.gateBase μ p) := by
  cases p <;>
    (unfold FamilyF0DelayTagged.gateBase
     simp only [DelayStructuralWestSpelling.paritySpell, ← String.append_assoc,
       String.reduceAppend]
     repeat (first
       | exact Stem.lit (by fsl_stem_lit)
       | apply Stem.append))

/-- **Every tagged DELAY label is `OK`.** -/
theorem tagged_ok (a : Label) : OK (FamilyF0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port => exact mode_ok _ μ
  | guide μ p next port =>
      cases port <;> exact mode_ok _ μ
  | excursion μ p k port =>
      exact (show Stem "UNUSED-EXCURSION-LABEL" from Stem.lit (by fsl_stem_lit)).ok
  | resetStart μ p token => exact mode_ok _ μ
  | west g => exact mode_ok _ g.mode
  | route μ p k port => exact mode_ok _ μ
  | gate μ p => exact (gateBase_stem μ p).ok

end FDly

/-- **DELAY source exclusion.** Every tagged face label of the operational DELAY family meets
the combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem dly_source_exclusion :
    Tile.Section4.U4.DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => OK
        (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => FDly.tagged_ok a

end Tile.Section4.Round3.R5StarFSide

#print axioms Tile.Section4.Round3.R5StarFSide.dly_source_exclusion
