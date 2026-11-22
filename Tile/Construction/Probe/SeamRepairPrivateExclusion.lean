/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Q-query preservation through the exact three production seam replacements.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No installed-key census is assumed.
-/
module
public import Tile.Construction.Race.Race55PrivateExclusion
public import Tile.Construction.Probe.SeamRepairTransport

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign
open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Race.Race55PrivateExclusion

/-- A source fork label remains outside Q after an arbitrary extra suffix. -/
theorem sourceFork_framed_suffix_ne_q (p : Bool) (d : Direction 3)
    (extra : String) (j k : Fin 4) (tail : String) :
    (sourceFork p d).map (fun l => Tile.Construction.Frames.Frozen.label j (l ++ extra)) ≠
      some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Race.Race55Source.nativeTile (.fork p) d).map
      Tile.Construction.Race.Race55Source.baseSpell = some a at ha
  obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact baseSpell_append_ne_q b extra j k tail he

/-- Exact side-zero patch and outer frame of every old deletion key. -/
theorem oldFork_ne_q (j : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    oldFork j p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  rw [oldFork, Tile.Construction.Frames.Frozen.tile_apply] at h
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · apply sourceFork_framed_suffix_ne_q p _ "#side0" j k tail
    simpa only [Option.map_map, Function.comp_def] using h
  · apply sourceFork_framed_suffix_ne_q p _ "" j k tail
    simpa only [String.append_empty] using h

/-- The actual replacement seam label is a side-tagged resetTerminal label. -/
theorem seamLabel_ne_q (s : Fin 4) (p : Bool) (k : Fin 4) (tail : String) :
    seamLabel s p ≠ Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact framed_spell_ne_q (s, .resetTerminal p) 2 k tail

/-- Each newFork retains old non-output faces and writes one non-Q seam face. -/
theorem newFork_ne_q (j s : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    newFork j s p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  unfold newFork at h
  split_ifs at h
  · exact seamLabel_ne_q s p k tail (Option.some.inj h)
  · exact oldFork_ne_q j p k d tail h

/-- Exact query-face equivalence for one actual replacement step. -/
theorem seamRepair_q_iff (j : Fin 4) (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepair j t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  by_cases h1 : t = oldFork j true
  · rw [seamRepair, if_pos h1, h1]
    exact iff_of_false (newFork_ne_q j (j + 2) true k d tail)
      (oldFork_ne_q j true k d tail)
  · by_cases h2 : t = oldFork j false
    · rw [seamRepair, if_neg h1, if_pos h2, h2]
      exact iff_of_false (newFork_ne_q j (j + 2) false k d tail)
        (oldFork_ne_q j false k d tail)
    · rw [seamRepair, if_neg h1, if_neg h2]

/-- The actual aggregate has precisely the steps 3, 1, then 0. -/
theorem seamRepairAll_q_iff (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepairAll t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  simp only [seamRepairAll, seamRepair_q_iff]

/-- A tile actually carrying the queried face cannot be a replacement key. -/
theorem seamRepairAll_fixed_of_q (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String)
    (h : t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :
    seamRepairAll t = t := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro j p he
  exact oldFork_ne_q j p k d tail (he ▸ h)

/-- Exact physical Q-fibre equality holds for every input family, even when
other family members change under seam repair. -/
theorem repaired_q_fibre_eq (F : Tile.Construction.Family.Family String) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    (F.map seamRepairAll).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) =
    F.fibre d (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, he⟩
    have huq := (seamRepairAll_q_iff u k d tail).mp he
    have hfix := seamRepairAll_fixed_of_q u k d tail huq
    rw [hfix]
    exact ⟨hu, huq⟩
  · rintro ⟨ht, he⟩
    exact ⟨⟨t, ht, seamRepairAll_fixed_of_q t k d tail he⟩, he⟩

end Tile.Construction.Probe.SeamRepairPrivateExclusion

#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.sourceFork_framed_suffix_ne_q
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.oldFork_ne_q
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.seamLabel_ne_q
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.newFork_ne_q
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepair_q_iff
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_q_iff
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q
#print axioms Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq
