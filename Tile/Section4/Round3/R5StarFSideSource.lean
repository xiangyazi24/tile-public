/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFSideTrv
import Tile.Section4.Round3.R5StarFSideDly
import Tile.Section4.Round3.R5StarFSideLft
import Tile.Section4.Round3.R5StarFProbeSource

/-!
# The F family never presents a framed side-tagged label of the combined head class

`f_side_ok`: every face label allowed by the F source (`R5LabelOwnershipR1F.sourceAllows`) is
`R5StarFSide.OK` (a literal prefix separated from the combined heads, or unframed and not
side-tagged), from the five component walks `trv_source_exclusion`, `dly_source_exclusion`,
`R5StarFSideLft.lft_source_exclusion`, `tdm_source_exclusion`, `tdn_source_exclusion`.

`framed_side_ne`: an `OK` source spelling framed in any frame is never a framed side-tagged
spelling whose head is in the combined head class.  `side_absent`: hence no installed F frame
presents such a label (the seam repair fixes every F tile, `P5TFInstalledTransport`).
`seam_absent`: in particular no installed F frame presents the RACE55 terminal seam key
`P5ForkReplacementDesign.seamLabel s p`, the output of the PROBE terminal fork.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFSide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilyF0TaggedCore (FGlue render)

/-- **The side-tag aware F source exclusion.** -/
theorem f_side_ok (d : Direction 3) (g : FGlue) (hg : R5LabelOwnershipR1F.sourceAllows d g) :
    OK g.1 := by
  rcases hg with (((⟨i, s, hf, rfl⟩ | ⟨i, a, hf, rfl⟩) | ⟨i, s, hf, rfl⟩) |
    ⟨i, s, hf, rfl⟩) | ⟨i, s, hf, rfl⟩
  · exact trv_source_exclusion i d s hf
  · exact dly_source_exclusion i d a hf
  · exact R5StarFSideLft.lft_source_exclusion i d s hf
  · exact tdm_source_exclusion i d s hf
  · exact tdn_source_exclusion i d s hf

theorem label_eq (j : Fin 4) (x : String) :
    FrozenFrames.label j x = x ++ FrozenFrames.suffix j := rfl

/-- **A framed `OK` spelling is never a framed side-tagged class spelling.** -/
theorem framed_side_ne {s : String} (hs : OK s) (m j : Fin 4) (a : String) (k : Fin 4)
    (hc : OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    FrozenFrames.label m s ≠ FrozenFrames.label j (a ++ ("#side" ++ toString k.val)) := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (FrozenFrames.suffix m)).not_headIn
    have hm : OwnedCore.HeadIn H (FrozenFrames.label j (a ++ ("#side" ++ toString k.val))) :=
      P5TOwnStrings.HeadIn.append hc (FrozenFrames.suffix j)
    intro he
    apply hn
    change OwnedCore.HeadIn H (FrozenFrames.label m s)
    rw [he]
    exact hm
  · intro he
    by_cases hm0 : m = 0
    · subst hm0
      rw [FrozenFrames.label_zero] at he
      by_cases hj0 : j = 0
      · subst hj0
        rw [FrozenFrames.label_zero] at he
        exact hn a k he
      · exact hu j hj0 _ he
    · by_cases hj0 : j = 0
      · subst hj0
        rw [FrozenFrames.label_zero] at he
        have h1 := congrArg P5TOwnStrings.penult he
        rw [P5TOwnStrings.penult_label hm0, P5TOwnStrings.penult_side] at h1
        exact absurd (Option.some.inj h1) (by decide)
      · have h1 : some (P5TOwnStrings.digit m) = some (P5TOwnStrings.digit j) := by
          rw [← P5TOwnStrings.lastChar_label hm0, ← P5TOwnStrings.lastChar_label hj0,
            he]
        have hmj := P5TOwnStrings.digit_injective hm0 hj0 (Option.some.inj h1)
        subst hmj
        exact hn a k (FrozenFrames.label_injective m he)

/-- **No installed F frame presents a framed side-tagged class label.** -/
theorem side_absent (j m : Fin 4) (a : String) (k : Fin 4)
    (hc : OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label m (a ++ ("#side" ++ toString k.val))) := by
  intro x hx d he
  change x ∈ ((OwnedCore.Inv.family (.f j)).map P5SeamRepair.seamRepairAll).stock at hx
  rw [Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [P5TFInstalledTransport.family_fixed
    (P5TFCombinedTransport.guide_source R5StarFProbe.f_source_ok) j t ht] at he
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨g, hg, hr⟩ := R5LabelOwnershipR1F.base_sound j i d _ he
  rw [P5TFSourceTransport.render_rotLabel] at hr
  exact framed_side_ne (f_side_ok _ g hg) (g.2 + j) m a k hc hr

/-- The terminal seam spelling is in the combined head class. -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    OwnedCore.HeadIn H
      (Race55Source.baseSpell (.resetTerminal p) ++ ("#side" ++ toString s.val)) :=
  P5TOwnStrings.headIn_mono
    (P5TOwnStrings.HeadIn.append (P5TOwnClass.resetTerminal_headIn p) _)
    (fun q hq => List.mem_append_left _ hq)

/-- **No installed F frame presents the RACE55 terminal seam key.** -/
theorem seam_absent (j s : Fin 4) (p : Bool) :
    P5TOwnPlatform.Absent (.f j) (P5ForkReplacementDesign.seamLabel s p) := by
  have h := side_absent j 2 _ s (seam_headIn s p)
  exact h

end Tile.Section4.Round3.R5StarFSide

#print axioms Tile.Section4.Round3.R5StarFSide.f_side_ok
#print axioms Tile.Section4.Round3.R5StarFSide.framed_side_ne
#print axioms Tile.Section4.Round3.R5StarFSide.side_absent
#print axioms Tile.Section4.Round3.R5StarFSide.seam_absent
