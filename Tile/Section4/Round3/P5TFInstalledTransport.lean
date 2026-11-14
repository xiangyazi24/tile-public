/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TFSourceExclusion
import Tile.Section4.U4.P5SeamF0GuideFree

/-! Exact seam installation of the actual F catalogue family.
The old deletion keys carry a PROBE guide-fork face. Source exclusion of that
closed guide label therefore makes every F stock tile a fixed point of the
aggregate seam repair. The source invariants remain explicit producer inputs;
this file alone does not discharge any component grammar. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TFInstalledTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedCore (Inv InstInv HeadIn)
open P5TOwnClass (HProbe)
open P5TFSourceExclusion (SourceOK family_face_excludes)
open P5SeamF0GuideFree (guideLabel oldFork_guide guideLabel_last)

/-- The unchanged guide face of each deletion key is in the PROBE head class. -/
theorem guide_head (p : Bool) : HeadIn HProbe (guideLabel p) := by
  change P5TOwnStrings.HeadIn HProbe (guideLabel p)
  cases p <;> exact P5TOwnStrings.headIn_of_any (by decide)

/-- Every actual F stock tile survives all deletion keys once the actual source
producers exclude the framed PROBE guide class. -/
theorem family_not_delete6
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    ¬ P5ForkReplacementDesign.Delete6 t := by
  intro hd
  obtain ⟨k, p, _, he⟩ := (P5SeamRepair.delete6_iff t).mp hd
  apply family_face_excludes HProbe hs j k t ht
    (Race55Source.rot k xm) (guideLabel p) (guideLabel_last p) (guide_head p)
  rw [he, oldFork_guide]

/-- Aggregate seam repair is pointwise the identity on the actual F family. -/
theorem family_fixed
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    P5SeamRepair.seamRepairAll t = t :=
  P5SeamRepair.seamRepairAll_of_not_delete6 t (family_not_delete6 hs j t ht)

/-- Source grammar exclusion transfers to the actual installed F schema,
including arbitrary independent catalogue and query frames. The PROBE source
invariant is used solely to establish exact seam identity. -/
theorem installed_absent (H : List String)
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (hguide : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j k : Fin 4) (l : String) (hl : Q6ESourceLabels.Closed l) (hc : HeadIn H l) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k l) := by
  intro x hx d he
  change x ∈ ((Inv.family (.f j)).map P5SeamRepair.seamRepairAll).stock at hx
  rw [Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [family_fixed hguide j t ht] at he
  exact family_face_excludes H hs j k t ht d l hl hc he

/-- The PROBE exclusion needs only its own source invariant; it also proves
that F installation cannot introduce a matching replacement label. -/
theorem probe_absent
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j k : Fin 4) (l : String) (hl : Q6ESourceLabels.Closed l) (hc : HeadIn HProbe l) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k l) :=
  installed_absent HProbe hs hs j k l hl hc

end Tile.Section4.Round3.P5TFInstalledTransport
#print axioms Tile.Section4.Round3.P5TFInstalledTransport.family_fixed
#print axioms Tile.Section4.Round3.P5TFInstalledTransport.installed_absent
#print axioms Tile.Section4.Round3.P5TFInstalledTransport.probe_absent
