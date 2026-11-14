/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived private CHAIN query exclusion for Z10B odd stations.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration is used.
-/
module
public import Tile.Section4.U4.OddStationLabelGrammar
public import Tile.Section4.Round3.Q6StructuralOddFamily
public import Tile.Section4.U4.R5LabelOwnershipCore

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.OddStationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling
open Tile.Section4.Round3.Q6StructuralOddFamily

#check stringFamily
#check mem_stringFamily_fibre_iff

/-- Each nonblank face of the actual source family is a production labelSpell.
No station-role or generated-stock census is needed. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

#print axioms source_faces

/-- The same extraction through the exact physical FrozenFrames tile map. -/
theorem framed_faces (j : Fin 4) :
    (FrozenFrames.family j stringFamily).FaceLabelsIn
      (fun _ s => ∃ g : Label, FrozenFrames.label j (labelSpell g) = s) := by
  intro i d s h
  change (stringFamily.gen i _).map (FrozenFrames.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, rfl⟩ := source_faces i _ s0 hs0
  exact ⟨g, he⟩

#print axioms framed_faces

/-- Actual Z10B odd-station family exclusion at every independently framed
private CHAIN head, on every direction, and with any query suffix. -/
theorem oddStation_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (FrozenFrames.family j stringFamily).fibre d
      (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn (framed_faces j)
  rintro ⟨g, he⟩
  exact labelSpell_ne_private g j k q tail he

/-- Original unwrapped source branch, without adding a physical frame map. -/
theorem oddStation_zero_fibre_empty (k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    stringFamily.fibre d (some (FrozenFrames.label k (q.text ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn source_faces
  rintro ⟨g, he⟩
  apply labelSpell_ne_private g 0 k q tail
  simpa only [FrozenFrames.label_zero] using he

#print axioms oddStation_fibre_empty
#print axioms oddStation_zero_fibre_empty

end Tile.Section4.U4.OddStationPrivateExclusion
