/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.RouteExposedReceiverTransport
import Tile.Section4.Round3.R5Q6NativeSpell
import Tile.Section4.Round3.R5StarFChainLft
import Tile.Section4.Round3.R5StarFChainTdm
import Tile.Section4.Round3.R5StarFChainTdn
import Tile.Section4.U4.OddStationLabelGrammar
import Tile.Section4.U4.ProbeComponentsRepairedFibres
import Tile.Section4.Round3.OwnedBaseAtWalk
import Tile.Section4.U4.SeamRepairPrivateExclusion
import Tile.Section4.Round3.R5StarFChainFree
import Tile.Section4.Round3.P5TChainPrivatePlatform
import Tile.Section4.Round3.Q6EPrivateFibres

/-!
# Installed receivers of a private CHAIN label lie in a frozen frame of the Z10B core

The odd CHAIN script (working reset, periodic return, direct return, odd seal) spells its
labels in four private namespaces (`P5TChainPrivateClass.chainHeads`).  This module
locates every installed platform tile presenting such a label, in any query frame `k`:

* `platform_core`: **a platform tile `x` (the whole installed U5 stock
  `P5SeamRepair.r5InventorySeam.stock`) presenting `label k L` with `L` in a CHAIN namespace, on any face `D`, is a
  frozen-frame image of a tile of the six-component Z10B core
  `Z10BStructuralCore.coreFamily` in some frame `j`, presenting the same label on `D`.**

The proof is by catalogue family.  The eighteen non-residual families carry no CHAIN label
(`P5TChainPrivateClass.foreign_installed_free`); the F family neither
(`R5StarFChain.f_installed_free`); the structural Q6E source has an empty fibre at every CHAIN
query (`Q6EPrivateExclusion.repaired_q6e_fibre_empty`).  In a Z10B frame the P5 seam repair
fixes every tile presenting a `c43-r1-Q…` label (`SeamRepairPrivateExclusion.repaired_q_fibre_eq`);
the seed and DROP blocks of `Z10BStructural.base` spell every face label after a literal stem
separated from the CHAIN heads (`seed_stem`, `drop_stem`; the structural walk of
`OwnedBaseAtWalk` with the stem leaf), so only the core remains.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarChainPlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedBaseAtWalk (stemIn_of_any)
open Tile.Section4.Round3.P5TChainPrivateClass (chainHeads ChainCls Residual
  foreign_installed_free)
open Tile.Section4.U4.OddStationPrivateExclusion (QueryHead)

attribute [local irreducible] Tile.Section4.U4.Inventory.stock

/-! ## 1. The seed and DROP stems -/

/-- The literal stems of the seed and DROP blocks of the Z10B source base. -/
def SD : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:", "c43-r1-north["]

/-- Every seed/DROP stem is prefix-incomparable with every CHAIN head. -/
theorem SD_sep : ∀ p ∈ SD, Sep p chainHeads := by decide

open Lean Elab Tactic in
/-- Succeeds exactly when the last argument of the main goal is syntactically an append. -/
elab "sd_is_append" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp && t.appArg!.isAppOf ``HAppend.hAppend do
    throwError "sd_is_append: the argument is not an append"

open Lean Elab Tactic in
/-- Succeeds exactly when the goal has no free or meta variables. -/
elab "sd_closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then throwError "sd_closed_goal: the goal is not closed"

/-- Fold the literal prefix of an unfolded spelling, peel trailing appends, and find the stem
of the closed literal prefix. -/
macro "sd_tac" : tactic =>
  `(tactic| ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             repeat (first
               | (sd_is_append; apply StemIn.append)
               | (sd_closed_goal; exact stemIn_of_any (by decide)))
             done))

theorem leg_stem (l : LegStructuralSource.Label) : StemIn SD (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only [LegStructuralSource.spell] <;> sd_tac

theorem root_stem : StemIn SD Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  sd_tac

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Z10BStructuralSeed.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SD l := by
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      StemIn SD l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_stem m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Section4.Round3.Q6StructuralDropSource

theorem prefix_stem (g : String) : StemIn SD (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · sd_tac
  · sd_tac

theorem bridge_stem (g : String) (k : Nat) : StemIn SD (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sd_tac

theorem oldLaunch_stem : StemIn SD (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sd_tac

theorem portLabel_stem : StemIn SD DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  sd_tac

theorem private_prefix_stem (g : String) : StemIn SD ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sd_tac

theorem old_stem : ∀ τ ∈ Z10BStructuralDrop.oldFamily.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Z10BStructuralDrop.privateFamily.stock, ∀ (e : Direction 3)
    (l : String), τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Z10BStructuralDrop.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

/-- A framed stemmed label is outside the CHAIN namespaces, in every frame. -/
theorem framed_not_chain {m : String} (h : StemIn SD m) (j : Fin 4) :
    ¬ ChainCls (FrozenFrames.label j m) :=
  not_headIn_of_stemIn SD_sep (h.append _)

/-! ## 2. A CHAIN label is a query head followed by a tail -/

theorem chain_query {L : String} (h : ChainCls L) :
    ∃ (q : QueryHead) (tail : String), L = q.text ++ tail := by
  obtain ⟨hd, hh, t, ht⟩ := h
  have hL : L = hd ++ String.ofList t := by
    apply String.toList_injective
    rw [String.toList_append, String.toList_ofList, ht]
  simp only [chainHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨.workingReset, _, hL⟩
  · exact ⟨.periodicReturn, _, hL⟩
  · exact ⟨.directReturn, _, hL⟩
  · exact ⟨.oddSeal, _, hL⟩

/-! ## 3. The platform receivers -/

/-- Family decomposition of an inventory stock, at an abstract inventory (no concrete
catalogue is unified). -/
private theorem fam_of_mem (I : Tile.Section4.U4.Inventory String) (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Section4.U4.Inventory.mem_stock.mp hx

set_option linter.constructorNameAsVariable false in
/-- The installed-family case analysis of `platform_core`. -/
private theorem family_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String) (hxD : x D = some (FrozenFrames.label k L))
    (fam : R5Inventory.r5Inventory.Fam)
    (hfam : x ∈ (R5Platform.installedInventory.family fam).stock) :
    ∃ j : Fin 4, x ∈ (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre D
      (some (FrozenFrames.label k L)) := by
  have hcf : ChainCls (FrozenFrames.label k L) :=
    P5TChainPrivatePlatform.framed_class k L hc
  by_cases hr : Residual fam
  · obtain ⟨q, tail, rfl⟩ := chain_query hc
    cases fam with
    | z10b j =>
      have hmem : x ∈ ((FrozenFrames.family j Z10BStructural.base).map
          P5SeamRepair.seamRepairAll).fibre D
          (some (FrozenFrames.label k (q.text ++ tail))) :=
        Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [QueryHead.text_eq_qprefix, String.append_assoc,
        SeamRepairPrivateExclusion.repaired_q_fibre_eq, ← String.append_assoc,
        ← QueryHead.text_eq_qprefix] at hmem
      obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hmem
      rw [FrozenFrames.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [FrozenFrames.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Z10BStructural.mem_base_stock y).mp hy with hy' | hy' | hy'
      · exact (framed_not_chain (seed_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · exact (framed_not_chain (drop_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · refine ⟨j, Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [FrozenFrames.stock_family]
        exact Finset.mem_image_of_mem _ hy'
    | q6e j =>
      have hmem : x ∈ ((R5Q6Lo3Q6EStructural.sourceFamily j).map
          P5SeamRepair.seamRepairAll).fibre D
          (some (FrozenFrames.label k (q.text ++ tail))) :=
        Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Q6EPrivateExclusion.repaired_q6e_fibre_empty] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | f j =>
      exact (R5StarFChain.f_installed_free j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_installed_free fam hr x hfam D _ hxD hcf).elim

set_option linter.constructorNameAsVariable false in
/-- **Installed receivers of a CHAIN label are frozen-frame images of Z10B core tiles.**
Every tile of the installed platform presenting `label k L` (`L` in a CHAIN namespace) on a face
`D` is a tile of `FrozenFrames.family j coreFamily` for some frame `j`, with the same face. -/
theorem platform_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String) (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (FrozenFrames.label k L)) :
    ∃ j : Fin 4, x ∈ (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre D
      (some (FrozenFrames.label k L)) := by
  obtain ⟨fam, hfam⟩ := fam_of_mem P5SeamRepair.r5InventorySeam x hx
  exact family_core k L hc D x hxD fam hfam

end Tile.Section4.Round3.R5StarChainPlatform

#print axioms Tile.Section4.Round3.R5StarChainPlatform.seed_stem
#print axioms Tile.Section4.Round3.R5StarChainPlatform.drop_stem
#print axioms Tile.Section4.Round3.R5StarChainPlatform.platform_core
