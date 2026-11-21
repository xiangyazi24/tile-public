/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Head.EvenFTrvDelay
public import Tile.Construction.Head.EvenFLft
public import Tile.Construction.Head.EvenFTdm
public import Tile.Construction.Head.EvenFTdn

@[expose] public section


/-!
# Every actual F-family face excludes the even ordinary HEAD output


The installed family is reduced through its actual structural source grammar.
Each component retains a character differing from the actual even HEAD spelling.
The outer family frame and the queried label frame are independent. The runtime
source-role branch is handled through its actual TDN component membership.
-/

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.F0TaggedCore

set_option backward.isDefEq.respectTransparency false in
/-- Every present label in the actual installed `.f j` grammar has a fixed
character distinguishing it from the even ordinary HEAD output. -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index)
    (e : Direction 3) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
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
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
      (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j))
      (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- Family frame `j`, queried label frame `k`, and face `e` are independent. -/
theorem f_face_ne_evenHead (j k : Fin 4)
    (i : (r5Inventory.family (.f j)).Index) (e : Direction 3) :
    (r5Inventory.family (.f j)).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label k evenHead) := by
  intro h
  exact (f_label_stem j i e _ h).ne_frozen k rfl

/-- All faces of every actual family tile exclude the framed even HEAD output. -/
theorem f_stock_face_ne_evenHead (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.f j)).stock) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label k
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)))) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact f_face_ne_evenHead j k i e

end Tile.Construction.Head.EvenFExclusion

#print axioms Tile.Construction.Head.EvenFExclusion.f_label_stem
#print axioms Tile.Construction.Head.EvenFExclusion.f_face_ne_evenHead
#print axioms Tile.Construction.Head.EvenFExclusion.f_stock_face_ne_evenHead
