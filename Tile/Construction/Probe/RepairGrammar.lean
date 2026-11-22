/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Appended-label closure for the actual production side-zero face repair.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
-/
module
public import Tile.Construction.Probe.PrivateGrammar
public import Tile.Construction.Prefix.InventoryRepair

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp)
open Tile.Construction.Prefix.ProbeReader

/-- Side-zero repair can only append to an existing label. This contract
does not require any correctness assumption about the terminalFork detector. -/
theorem sideZeroFork_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d =
        some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, extra, hg⟩ := ht yp s0 hs0
    refine ⟨g, extra ++ "#side0", ?_⟩
    rw [← String.append_assoc, hg]
    exact he
  · exact ht d s h

#print axioms sideZeroFork_faces

end Tile.Construction.Probe.PrivateExclusion
