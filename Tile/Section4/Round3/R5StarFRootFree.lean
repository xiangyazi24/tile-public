/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFRootLft
import Tile.Section4.Round3.R5StarFRootTdm
import Tile.Section4.Round3.R5StarFRootTdn

/-!
# Family `f`, rooted labels: the whole v7g family `.f j` (`f_label_stem`, `f_free_of`)

Every face label here is `R5StarFRoot.Stem`: it begins with one of the six coarse F roots
(`R5StarFRootStems.fRoots`).  The structural walk is that of `R5StarFChain*` (itself the walk of
`OwnedFamF*`); only the leaf predicate changes, from "separated from the CHAIN heads" to
"begins with a root", which no longer names a target namespace.

`f_label_stem`: every face label of `.f j` (TRV, DELAY, LFT, TDM, TDN, and at odd frames the
TDN.12/e runtime image), reduced by `R5LabelOwnershipR1F.installed_sound` to a rendered tagged
component label, is `Stem`; rendering only appends a frame tag.  `f_free_of`: hence `.f j` is
free of `HeadIn H` for any head list `H` separated from the six roots.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFRoot

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.FamilyF0TaggedCore
open Tile.Section4.Round3.OwnedCore

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

set_option backward.isDefEq.respectTransparency false in
/-- **Every face label of `.f j` begins with an F root.** -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index) (e : Direction 3)
    (l : String) (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases R5LabelOwnershipR1F.installed_sound j i e l hl with ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FTrv.trv_stem k _ s hs
    · exact FTrv.delay_stem k _ a ha
    · exact FLft.lft_stem k _ s hs
    · exact FTdm.tdm_stem k _ s hs
    · exact FTdn.tdn_stem k _ s hs
  · simp only [FamilyF0Structural.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Family.mem_stock.mp (FamilySeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j)) (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- **The v7g family `.f j` is free of every namespace whose heads separate from the six F
roots.** -/
theorem f_free_of {H : List String} (hsep : ∀ p ∈ fRoots, Sep p H) (j : Fin 4) :
    Free (HeadIn H) (Inv.family (.f j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
  exact (f_label_stem j i d ℓ hℓ).not_headIn_of hsep

end Tile.Section4.Round3.R5StarFRoot

#print axioms Tile.Section4.Round3.R5StarFRoot.f_label_stem
#print axioms Tile.Section4.Round3.R5StarFRoot.f_free_of
