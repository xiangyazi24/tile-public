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
public import Tile.Construction.Probe.PrivateGrammar
public import Tile.Construction.Prefix.ProbeFamily
public import Tile.Construction.Family.LabelOwnershipCore

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeFamily

/-- Every nonblank face is an actual ProbeReader labelSpell. The witness is
extracted from the production physicalSpell map, without opening any role census. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

#print axioms source_faces

end Tile.Construction.Probe.PrivateExclusion
