/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailFSourceExclusion
import Tile.Construction.Family.ApexSeamF0GuideFree

/-! Exact seam installation of the actual F catalogue family.
The old deletion keys carry a PROBE guide-fork face. Source exclusion of that
closed guide label therefore makes every F stock tile a fixed point of the
aggregate seam repair. The source invariants remain explicit producer inputs;
this file alone does not discharge any component grammar. -/
set_option autoImplicit false
namespace Tile.Construction.Family.ProbeTailFInstalledTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedCore (Inv InstInv HeadIn)
open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe)
open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK family_face_excludes)
open Tile.Construction.Family.ApexSeamF0GuideFree (guideLabel oldFork_guide guideLabel_last)

/-- The unchanged guide face of each deletion key is in the PROBE head class. -/
theorem guide_head (p : Bool) : HeadIn HProbe (guideLabel p) := by
  change Tile.Construction.Family.ProbeTailOwnStrings.HeadIn HProbe (guideLabel p)
  cases p <;> exact Tile.Construction.Family.ProbeTailOwnStrings.headIn_of_any (by decide)

/-- Every actual F stock tile survives all deletion keys once the actual source
producers exclude the framed PROBE guide class. -/
theorem family_not_delete6
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
  intro hd
  obtain ⟨k, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp hd
  apply family_face_excludes HProbe hs j k t ht
    (Tile.Construction.Race.Race55Source.rot k xm) (guideLabel p) (guideLabel_last p) (guide_head p)
  rw [he, oldFork_guide]

/-- Aggregate seam repair is pointwise the identity on the actual F family. -/
theorem family_fixed
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t = t :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 t
      (family_not_delete6 hs j t ht)

/-- Source grammar exclusion transfers to the actual installed F schema,
including arbitrary independent catalogue and query frames. The PROBE source
invariant is used solely to establish exact seam identity. -/
theorem installed_absent (H : List String)
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (hguide : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g →
        SourceOK HProbe g.1)
    (j k : Fin 4) (l : String) (hl : Tile.Construction.Prefix.EvenSourceLabels.Closed l)
        (hc : HeadIn H l) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k l) := by
  intro x hx d he
  change x ∈
      ((Inv.family (.f j)).map Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock at hx
  rw [Tile.Construction.Family.Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [family_fixed hguide j t ht] at he
  exact family_face_excludes H hs j k t ht d l hl hc he

end Tile.Construction.Family.ProbeTailFInstalledTransport
#print axioms Tile.Construction.Family.ProbeTailFInstalledTransport.family_fixed
#print axioms Tile.Construction.Family.ProbeTailFInstalledTransport.installed_absent
