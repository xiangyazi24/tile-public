/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FSideTrv
import Tile.Construction.Family.FSideDly
import Tile.Construction.Family.FSideLft
import Tile.Construction.Family.FProbeSource

/-!
# The F family never presents a framed side-tagged label of the combined head class

`f_side_ok`: every face label allowed by the F source
(`Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows`) is `Tile.Construction.Family.FSide.OK`
(a literal prefix separated from the combined heads, or unframed and not side-tagged), from the five
component walks `trv_source_exclusion`, `dly_source_exclusion`,
`Tile.Construction.Family.FSideLft.lft_source_exclusion`, `tdm_source_exclusion`,
`tdn_source_exclusion`.

`framed_side_ne`: an `OK` source spelling framed in any frame is never a framed side-tagged
spelling whose head is in the combined head class.  `side_absent`: hence no installed F frame
presents such a label (the seam repair fixes every F tile,
`Tile.Construction.Family.ProbeTailFInstalledTransport`). `seam_absent`: in particular no installed
F frame presents the RACE55 terminal seam key
`Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p`, the output of the PROBE
terminal fork.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- **The side-tag aware F source exclusion.** -/
theorem f_side_ok (d : Direction 3) (g : FGlue) (hg :
    Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g) :
    OK g.1 := by
  rcases hg with (((⟨i, s, hf, rfl⟩ | ⟨i, a, hf, rfl⟩) | ⟨i, s, hf, rfl⟩) |
    ⟨i, s, hf, rfl⟩) | ⟨i, s, hf, rfl⟩
  · exact trv_source_exclusion i d s hf
  · exact dly_source_exclusion i d a hf
  · exact Tile.Construction.Family.FSideLft.lft_source_exclusion i d s hf
  · exact tdm_source_exclusion i d s hf
  · exact tdn_source_exclusion i d s hf

theorem label_eq (j : Fin 4) (x : String) :
    Tile.Construction.Frames.Frozen.label j x = x ++ Tile.Construction.Frames.Frozen.suffix j := rfl

/-- **A framed `OK` spelling is never a framed side-tagged class spelling.** -/
theorem framed_side_ne {s : String} (hs : OK s) (m j : Fin 4) (a : String) (k : Fin 4)
    (hc : Tile.Construction.Family.OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    Tile.Construction.Frames.Frozen.label m s ≠ Tile.Construction.Frames.Frozen.label j
        (a ++ ("#side" ++ toString k.val)) := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix m)).not_headIn
    have hm : Tile.Construction.Family.OwnedCore.HeadIn H
        (Tile.Construction.Frames.Frozen.label j (a ++ ("#side" ++ toString k.val))) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix j)
    intro he
    apply hn
    change Tile.Construction.Family.OwnedCore.HeadIn H (Tile.Construction.Frames.Frozen.label m s)
    rw [he]
    exact hm
  · intro he
    by_cases hm0 : m = 0
    · subst hm0
      rw [Tile.Construction.Frames.Frozen.label_zero] at he
      by_cases hj0 : j = 0
      · subst hj0
        rw [Tile.Construction.Frames.Frozen.label_zero] at he
        exact hn a k he
      · exact hu j hj0 _ he
    · by_cases hj0 : j = 0
      · subst hj0
        rw [Tile.Construction.Frames.Frozen.label_zero] at he
        have h1 := congrArg Tile.Construction.Family.ProbeTailOwnStrings.penult he
        rw [Tile.Construction.Family.ProbeTailOwnStrings.penult_label hm0,
            Tile.Construction.Family.ProbeTailOwnStrings.penult_side] at h1
        exact absurd (Option.some.inj h1) (by decide)
      · have h1 : some (Tile.Construction.Family.ProbeTailOwnStrings.digit m) =
          some (Tile.Construction.Family.ProbeTailOwnStrings.digit j) := by
          rw [← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label
              hm0, ← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label hj0,
            he]
        have hmj := Tile.Construction.Family.ProbeTailOwnStrings.digit_injective hm0 hj0
            (Option.some.inj h1)
        subst hmj
        exact hn a k (Tile.Construction.Frames.Frozen.label_injective m he)

/-- **No installed F frame presents a framed side-tagged class label.** -/
theorem side_absent (j m : Fin 4) (a : String) (k : Fin 4)
    (hc : Tile.Construction.Family.OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label m (a ++ ("#side" ++ toString k.val))) := by
  intro x hx d he
  change x ∈ ((Tile.Construction.Family.OwnedCore.Inv.family (.f j)).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock at hx
  rw [Tile.Construction.Family.Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [Tile.Construction.Family.ProbeTailFInstalledTransport.family_fixed
    (Tile.Construction.Family.ProbeTailFCombinedTransport.guide_source
        Tile.Construction.Family.FProbe.f_source_ok) j t ht] at he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨g, hg, hr⟩ := Tile.Construction.Labels.LabelOwnershipR1F.base_sound j i d _ he
  rw [Tile.Construction.Family.ProbeTailFSourceTransport.render_rotLabel] at hr
  exact framed_side_ne (f_side_ok _ g hg) (g.2 + j) m a k hc hr

/-- The terminal seam spelling is in the combined head class. -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn H
      (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
          ("#side" ++ toString s.val)) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
    (Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append
        (Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn p) _)
    (fun q hq => List.mem_append_left _ hq)

/-- **No installed F frame presents the RACE55 terminal seam key.** -/
theorem seam_absent (j s : Fin 4) (p : Bool) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h := side_absent j 2 _ s (seam_headIn s p)
  exact h

end Tile.Construction.Family.FSide

#print axioms Tile.Construction.Family.FSide.f_side_ok
#print axioms Tile.Construction.Family.FSide.framed_side_ne
#print axioms Tile.Construction.Family.FSide.side_absent
#print axioms Tile.Construction.Family.FSide.seam_absent
