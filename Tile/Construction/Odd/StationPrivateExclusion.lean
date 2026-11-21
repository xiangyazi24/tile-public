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
public import Tile.Construction.Odd.StationLabelGrammar
public import Tile.Construction.Prefix.OddFamily
public import Tile.Construction.Family.LabelOwnershipCore

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.OddFamily

#check stringFamily

/-- Each nonblank face of the actual source family is a production labelSpell.
No station-role or generated-stock census is needed. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

#print axioms source_faces

/-- The same extraction through the exact physical Tile.Construction.Frames.Frozen tile map. -/
theorem framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).FaceLabelsIn
      (fun _ s => ∃ g : Label, Tile.Construction.Frames.Frozen.label j (labelSpell g) = s) := by
  intro i d s h
  change (stringFamily.gen i _).map (Tile.Construction.Frames.Frozen.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, rfl⟩ := source_faces i _ s0 hs0
  exact ⟨g, he⟩

#print axioms framed_faces

/-- Actual Z10B odd-station family exclusion at every independently framed
private CHAIN head, on every direction, and with any query suffix. -/
theorem oddStation_fibre_empty (j k : Fin 4) (d : Direction 3)
    (q : QueryHead) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j stringFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (framed_faces j)
  rintro ⟨g, he⟩
  exact labelSpell_ne_private g j k q tail he

#print axioms oddStation_fibre_empty

end Tile.Construction.Odd.StationPrivateExclusion
