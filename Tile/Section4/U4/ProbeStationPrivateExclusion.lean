/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
All-private-Q exclusion for the actual repaired Z10B PROBE station component.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
The actual production
Z10BStructuralProbe import also requires its broad ProbeResetLN dependency.
-/
module
public import Tile.Section4.U4.ProbePrivateExclusion
public import Tile.Section4.U4.ProbeRepairGrammar
public import Tile.Section4.U4.Z10BStructuralProbe

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.ProbePrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3

/-- Both branches of the actual repair preserve the appended-label grammar. -/
theorem repair_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Z10BStructuralProbe.repair t d = some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Z10BStructuralProbe.repair at h
  split_ifs at h
  · exact sideZeroFork_faces t ht d s h
  · exact ht d s h

/-- The actual production stationFamily is the actual ProbeFamily map repair. -/
theorem station_source_faces : Z10BStructuralProbe.stationFamily.FaceLabelsIn
    (fun _ s => ∃ (g : Label) (extra : String), labelSpell g ++ extra = s) := by
  intro i d s h
  change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) d =
    some s at h
  refine repair_faces _ ?_ d s h
  intro d0 s0 hs0
  obtain ⟨g, he⟩ := source_faces i d0 s0 hs0
  exact ⟨g, "", by simpa only [String.append_empty] using he⟩

theorem station_framed_faces (j : Fin 4) :
    (FrozenFrames.family j Z10BStructuralProbe.stationFamily).FaceLabelsIn
      (fun _ s => ∃ (g : Label) (extra : String),
        FrozenFrames.label j (labelSpell g ++ extra) = s) := by
  intro i d s h
  change (Z10BStructuralProbe.stationFamily.gen i _).map (FrozenFrames.label j) =
    some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, extra, rfl⟩ := station_source_faces i _ s0 hs0
  exact ⟨g, extra, he⟩

/-- No terminalFork classification, deleted-key census, or stock oracle is used. -/
theorem probeStation_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (FrozenFrames.family j Z10BStructuralProbe.stationFamily).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn (station_framed_faces j)
  rintro ⟨g, extra, he⟩
  exact labelSpell_append_ne_q g extra j k tail he

theorem probeStation_zero_fibre_empty (k : Fin 4) (d : Direction 3) (tail : String) :
    Z10BStructuralProbe.stationFamily.fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn station_source_faces
  rintro ⟨g, extra, he⟩
  apply labelSpell_append_ne_q g extra 0 k tail
  simpa only [FrozenFrames.label_zero] using he

#print axioms repair_faces
#print axioms station_source_faces
#print axioms station_framed_faces
#print axioms probeStation_fibre_empty
#print axioms probeStation_zero_fibre_empty

end Tile.Section4.U4.ProbePrivateExclusion
