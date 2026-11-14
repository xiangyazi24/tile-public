/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenFLft
import Tile.Section4.Round3.R5StarQ6EvenFTdm
import Tile.Section4.Round3.R5StarQ6EvenFTdn
import Tile.Section4.Round3.R5StarQ6EvenStationForeign

/-!
# The installed F family presents no even-station head

Every present label of the actual `.f j` grammar (TRV, DELAY, LIFT, TDM, TDN sources and the
TDN runtime images) has a leading literal separated from every head of
`R5StarQ6EvenStationHeads.heads` (`f_label_stem`, the assembly of the earlier draft's
`R5StarHeadEvenFExclusion.f_label_stem` with the finer leaf predicate). Hence no installed F tile
carries an `EvenNs` label on any face (`f_free`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.FamilyF0TaggedCore
open Tile.Section4.Round3.OwnedCore (Free free_installed_of_old not_headIn_of_stemIn Inv InstInv)
open Tile.Section4.Round3.R5StarQ6EvenStationHeads (EvenNs)

set_option backward.isDefEq.respectTransparency false in
/-- Every present label in the actual installed `.f j` grammar has a leading literal separated
from the even-station heads. -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index)
    (e : Direction 3) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases R5LabelOwnershipR1F.installed_sound j i e l hl with
    ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨a, s, hs, rfl⟩ | ⟨a, s, hs, rfl⟩) |
        ⟨a, s, hs, rfl⟩) | ⟨a, s, hs, rfl⟩) | ⟨a, s, hs, rfl⟩)
    · exact FTrv.trv_stem a _ s hs
    · exact FTrv.delay_stem a _ s hs
    · exact FLft.lft_stem a _ s hs
    · exact FTdm.tdm_stem a _ s hs
    · exact FTdn.tdn_stem a _ s hs
  · simp only [FamilyF0Structural.seedRuntimeImage, GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Family.mem_stock.mp
      (FamilySeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j))
      (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- No installed F tile presents an even-station head on any face. -/
theorem f_free (j : Fin 4) : Free EvenNs (InstInv.family (.f j)) :=
  free_installed_of_old EvenNs (.f j)
    (fun x hx d ℓ hℓ => by
      obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
      exact (f_label_stem j i d ℓ hℓ).not_evenNs)
    (fun j' p _ => not_headIn_of_stemIn R5StarQ6EvenStationForeign.seamStems_sep
      (OwnedFamHeads.seam_grammar (j' + 2) p))

end Tile.Section4.Round3.R5StarQ6EvenFExclusion

#print axioms Tile.Section4.Round3.R5StarQ6EvenFExclusion.f_label_stem
#print axioms Tile.Section4.Round3.R5StarQ6EvenFExclusion.f_free
