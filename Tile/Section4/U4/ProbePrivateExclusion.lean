/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
All-private-Q exclusion for the complete actual PROBE6 station family.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration.
-/
module
public import Tile.Section4.U4.ProbePrivateGrammar
public import Tile.Section4.Round3.Q6StructuralProbeFamily
public import Tile.Section4.U4.R5LabelOwnershipCore

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.ProbePrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.Q6StructuralProbeFamily

/-- Every nonblank face is an actual ProbeReader labelSpell. The witness is
extracted from the production physicalSpell map, without opening any role census. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

/-- Rotation changes the source direction; the frame only appends its suffix. -/
theorem framed_faces (j : Fin 4) :
    (FrozenFrames.family j stringFamily).FaceLabelsIn
      (fun _ s => ∃ g : Label, FrozenFrames.label j (labelSpell g) = s) := by
  intro i d s h
  change (stringFamily.gen i _).map (FrozenFrames.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, rfl⟩ := source_faces i _ s0 hs0
  exact ⟨g, he⟩

/-- The complete actual station source, with independent physical/query frames. -/
theorem probe_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (FrozenFrames.family j stringFamily).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn (framed_faces j)
  rintro ⟨g, he⟩
  exact labelSpell_ne_q g j k tail he

/-- The original unwrapped source branch is covered without imposing frame 0. -/
theorem probe_zero_fibre_empty (k : Fin 4) (d : Direction 3) (tail : String) :
    stringFamily.fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn source_faces
  rintro ⟨g, he⟩
  apply labelSpell_ne_q g 0 k tail
  simpa only [FrozenFrames.label_zero] using he

#print axioms source_faces
#print axioms framed_faces
#print axioms probe_fibre_empty
#print axioms probe_zero_fibre_empty

end Tile.Section4.U4.ProbePrivateExclusion
