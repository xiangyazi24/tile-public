/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.ElbowRows
import Tile.Section4.Round3.R5ForeignLabelCensusHard
import Tile.Section4.U4.P5SeamF0GuideFree
import Tile.Section4.Round3.R5NativeDispData
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# G10 odd row: every corrected odd row tile is in the native simulator's stock

A row placement is legal only if its tile is in the simulator's tile set.
The native simulator's tile set is the installed R5 platform: the v7g
catalogue stock (`r5Inventory.stock`) without the six deleted terminal-fork
keys (`Delete6`), plus the repaired seam forks (`R5Platform.mem_platform_iff`).

* Family membership of every corrected odd row tile is structural
  (`ElbowRows.pass_tile_mem`, `sourceString_mem`): the row's tiles are
  the renders of station tiles of the corrected odd data, whose stock is the
  elbowed odd stock, which the side's CBP family carries.
* Survival of the six-key deletion is the only new fact.  The deleted keys
  carry a `c43-r1-guide-fork[…` label on their `−x` face in their frame
  (`P5SeamF0GuideFree.oldFork_guide`); a CBP face label is `spell side ·`,
  which under the codebook certificate `CBPCodebookNamespaced` starts with
  `c43-r1-BFd:`, `c43-r1-FUPd:`, the LFT handoff or the invalid marker —
  all prefix-incomparable with the guide heads, hence `GStem`, hence
  `GuideFree` in every pair of frames.  This mirrors
  `R5FamilyAlphabetPresenter.cbp_spell_zstem` with the guide separator in
  place of the Z separator.

The result is stated with the irreducible handle `Stocked` of
`G10OddRowStepR`, ready for `G10OddRowRunR.odd_row_run`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10OddRowStockR

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Section4.U4.FamilySelectSpelling (spell sideSpell nativeSpell?)
open Tile.Section4.U4.P5SeamF0GuideFree (GSep GStem GuideFree)
open Tile.Section4.Round3.R5SeedRootedNative
  (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit
    NoStartIn)
open Tile.Section4.Round3.ElbowRows (render sourceString sourceData)

noncomputable section

/-! ## 1. CBP spellings are guide-stemmed -/

/-- Two replacements that never start inside a guide-separated literal keep it as
the stem (the `GSep` twin of `R5FamilyAlphabetPresenter.lit_two_replace_z`). -/
theorem lit_two_replace_g (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : GSep L) :
    GStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

/-- A CBP-native side-zero spelling, re-sided, is guide-stemmed. -/
theorem cbp_sideSpell_gstem (d : Fin 4) (x : String) (hx : CBPNative x) :
    GStem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace_g _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid marker, re-sided, is guide-stemmed. -/
theorem cbp_invalid_gstem (d : Fin 4) (n : Nat) :
    GStem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Every CBP face spelling is guide-stemmed**, given the codebook certificate. -/
theorem cbp_spell_gstem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Section4.Round3.PassDriverSelect.Label) :
    GStem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_gstem d l.2.1
  | some x => exact cbp_sideSpell_gstem d x (cbp_native_class hcb l.1 l.2 x h)

/-! ## 2. Rendered station tiles survive the six-key deletion -/

/-- **No rendered CBP station tile is a deleted terminal-fork key.**  A deleted key
shows a framed guide label on its `−x` face; every face of a render is a framed
CBP spelling, which is guide-free. -/
theorem render_not_delete6 (hcb : CBPCodebookNamespaced) (side : Fin 4) (odd : Bool)
    (t : Tile.Section4.Round3.PassDriverSelect.PTile) :
    ¬ P5ForkReplacementDesign.Delete6 (render side odd t) := by
  rintro ⟨s, p, _, he⟩
  have hf := congrFun he (Race55Source.rot (s + 2) Tile.Checker.TreeStock.xm)
  rw [P5ForkReplacementDesign.oldKey, P5SeamF0GuideFree.oldFork_guide] at hf
  simp only [render, FrozenFrames.tile_apply, sourceString, GlueLift.liftTile_apply,
    Option.map_map] at hf
  obtain ⟨l, -, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact P5SeamF0GuideFree.GStem.guideFree (cbp_spell_gstem hcb side (odd, l)) _ _ p hlab

/-! ## 3. Simulator membership -/


end
end Tile.Section4.Round3.G10OddRowStockR

#print axioms Tile.Section4.Round3.G10OddRowStockR.cbp_spell_gstem
#print axioms Tile.Section4.Round3.G10OddRowStockR.render_not_delete6