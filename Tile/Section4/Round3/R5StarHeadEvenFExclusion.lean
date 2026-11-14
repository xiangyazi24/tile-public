/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarHeadEvenFTrvDelay
public import Tile.Section4.Round3.R5StarHeadEvenFLft
public import Tile.Section4.Round3.R5StarHeadEvenFTdm
public import Tile.Section4.Round3.R5StarHeadEvenFTdn

@[expose] public section


/-!
# Every actual F-family face excludes the even ordinary HEAD output


The installed family is reduced through its actual structural source grammar.
Each component retains a character differing from the actual even HEAD spelling.
The outer family frame and the queried label frame are independent. The runtime
source-role branch is handled through its actual TDN component membership.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadEvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.FamilyF0TaggedCore

set_option backward.isDefEq.respectTransparency false in
/-- Every present label in the actual installed `.f j` grammar has a fixed
character distinguishing it from the even ordinary HEAD output. -/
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

/-- Family frame `j`, queried label frame `k`, and face `e` are independent. -/
theorem f_face_ne_evenHead (j k : Fin 4)
    (i : (r5Inventory.family (.f j)).Index) (e : Direction 3) :
    (r5Inventory.family (.f j)).gen i e ≠
      some (FrozenFrames.label k evenHead) := by
  intro h
  exact (f_label_stem j i e _ h).ne_frozen k rfl

/-- All faces of every actual family tile exclude the framed even HEAD output. -/
theorem f_stock_face_ne_evenHead (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.f j)).stock) (e : Direction 3) :
    t e ≠ some (FrozenFrames.label k
      (Q6StructuralSpelling.labelSpell (.north (.ln false .head 0)))) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact f_face_ne_evenHead j k i e

/-- The actual runtime images are excluded on every face, not only downward. -/
theorem seedRuntimeImage_face_ne_evenHead (j k : Fin 4)
    (r : FamilySeedTdn12Runtime.SourceRole) (e : Direction 3) :
    FamilyF0Structural.seedRuntimeImage j (FamilySeedTdn12Runtime.sourceTile r) e ≠
      some (FrozenFrames.label k evenHead) := by
  intro h
  simp only [FamilyF0Structural.seedRuntimeImage, GlueLift.liftTile_apply,
    Tile.ATAM.rotateTile] at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i, hi⟩ := Family.mem_stock.mp
    (FamilySeedTdn12Runtime.sourceTile_mem_component r)
  have hs : Stem a := FTdn.tdn_stem i _ a (by rw [hi]; exact ha)
  exact (render_stem (g := (a, j)) hs).ne_frozen k he

end Tile.Section4.Round3.R5StarHeadEvenFExclusion

#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.f_label_stem
#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.f_face_ne_evenHead
#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.f_stock_face_ne_evenHead
#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.seedRuntimeImage_face_ne_evenHead
