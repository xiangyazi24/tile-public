/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFChainLft
import Tile.Section4.Round3.R5StarFChainTdm
import Tile.Section4.Round3.R5StarFChainTdn

/-!
# Family `f` is free of the four private CHAIN heads

`f_free j`: no face label of the v7g family `.f j` (the OUT/TDN family: TRV, DELAY, LFT, TDM,
TDN, and at odd frames the TDN.12/e runtime image) lies in the namespace of `chainHeads`
(working reset, periodic return, direct return, odd seal).  `f_installed_free j`: the same for
the P5 seam-repaired family, whose replacement seam labels are again outside the namespace.

Every face label is reduced by `R5LabelOwnershipR1F.installed_sound` to a rendered tagged label
of one of the five component generators, or to a face of the runtime image of a TDN component
tile; each component label has a literal stem separated from every CHAIN head
(`FTrv.trv_stem`, `FTrv.delay_stem`, `FLft.lft_stem`, `FTdm.tdm_stem`, `FTdn.tdn_stem`), and
rendering only appends a frame tag.  This is the proof of `OwnedFamF.f_free` with the
CHAIN leaf predicate.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFChain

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
/-- **Every face label of `.f j` has a literal stem separated from the CHAIN heads.** -/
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

/-- **The v7g family `.f j` is free of the private CHAIN heads.** -/
theorem f_free (j : Fin 4) :
    Free (HeadIn P5TChainPrivateClass.chainHeads) (Inv.family (.f j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hx
  exact (f_label_stem j i d ℓ hℓ).not_headIn

/-- The two literal stems of the P5 seam label are separated from the CHAIN heads. -/
theorem seam_sep_chain :
    ∀ p ∈ OwnedFamHeads.seamStems, Sep p P5TChainPrivateClass.chainHeads := by
  decide

/-- **The installed (seam-repaired) family `.f j` is free of the private CHAIN heads.** -/
theorem f_installed_free (j : Fin 4) :
    Free (HeadIn P5TChainPrivateClass.chainHeads) (InstInv.family (.f j)) :=
  free_installed_of_old _ (.f j) (f_free j)
    (fun s p _ => not_headIn_of_stemIn seam_sep_chain (OwnedFamHeads.seam_grammar (s + 2) p))

end Tile.Section4.Round3.R5StarFChain

#print axioms Tile.Section4.Round3.R5StarFChain.f_label_stem
#print axioms Tile.Section4.Round3.R5StarFChain.f_free
#print axioms Tile.Section4.Round3.R5StarFChain.f_installed_free
