/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamFLft
import Tile.Construction.Family.OwnedFamFTdm
import Tile.Construction.Family.OwnedFamFTdn

/-!
# Family `f` is free of the odd Q6SER heads other than the launch port

`f_free j`: no face label of the v7g family `.f j` (the OUT/TDN family: TRV, DELAY, LFT, TDM,
TDN, and at odd frames the TDN.12/e runtime image) lies in the namespace of the heads
`ln0H :: Hrest` of the odd typed Q6SER station labels.

Every face label is reduced by `Tile.Construction.Labels.LabelOwnershipR1F.installed_sound` to a
rendered tagged label of one of the five component generators, or to a face of the runtime image of
a TDN component tile; each component label has a literal stem prefix-incomparable with every head
(`FTrv.trv_stem`, `FTrv.delay_stem`, `FLft.lft_stem`, `FTdm.tdm_stem`, `FTdn.tdn_stem`), and
rendering only appends a frame tag.

The launch literal `c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]` of the pass-twelve route
head (`OwnedFamFCollision`) is no obstruction: it begins with `loH`, which is itself
prefix-incomparable with every head of `ln0H :: Hrest`.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.F0TaggedCore
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedSplit

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

set_option backward.isDefEq.respectTransparency false in
/-- **Every face label of `.f j` has a literal stem separated from `ln0H :: Hrest`.** -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index) (e : Direction 3)
    (l : String) (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FTrv.trv_stem k _ s hs
    · exact FTrv.delay_stem k _ a ha
    · exact FLft.lft_stem k _ s hs
    · exact FTdm.tdm_stem k _ s hs
    · exact FTdn.tdn_stem k _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j)) (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- **The v7g family `.f j` is free of the odd Q6SER heads `ln0H :: Hrest`.** -/
theorem f_free (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.Free (Tile.Construction.Family.OwnedCore.HeadIn
        (Tile.Construction.Family.OwnedSplit.ln0H :: Tile.Construction.Family.OwnedSplit.Hrest))
      (Tile.Construction.Family.OwnedCore.Inv.family (.f j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact (f_label_stem j i d ℓ hℓ).not_headIn

end Tile.Construction.Family.OwnedFamF

#print axioms Tile.Construction.Family.OwnedFamF.f_label_stem
#print axioms Tile.Construction.Family.OwnedFamF.f_free
