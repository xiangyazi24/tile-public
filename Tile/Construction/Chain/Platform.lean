/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.RouteExposedReceiverTransport
import Tile.Construction.Prefix.NativeSpell
import Tile.Construction.Family.FChainLft
import Tile.Construction.Family.FChainTdm
import Tile.Construction.Family.FChainTdn
import Tile.Construction.Odd.StationLabelGrammar
import Tile.Construction.Probe.ComponentsRepairedFibres
import Tile.Construction.Family.OwnedBaseAtWalk
import Tile.Construction.Probe.SeamRepairPrivateExclusion
import Tile.Construction.Family.FChainFree
import Tile.Construction.Probe.TailChainPrivatePlatform
import Tile.Construction.Prefix.EvenPrivateFibres

/-!
# Installed receivers of a private CHAIN label lie in a frozen frame of the Z10B core

The odd CHAIN script (working reset, periodic return, direct return, odd seal) spells its
labels in four private namespaces
(`Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads`).  This module locates every
installed platform tile presenting such a label, in any query frame `k`:

* `platform_core`: **a platform tile `x` (the whole installed U5 stock
  `Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock`) presenting `label k L` with
  `L` in a CHAIN namespace, on any face `D`, is a frozen-frame image of a tile of the six-component
  Z10B core `Tile.Construction.FrameZero.Core.coreFamily` in some frame `j`, presenting the same
  label on `D`.**

The proof is by catalogue family.  The eighteen non-residual families carry no CHAIN label
(`Tile.Construction.Family.ProbeTailChainPrivateClass.foreign_installed_free`); the F family neither
(`Tile.Construction.Family.FChain.f_installed_free`); the structural Q6E source has an empty fibre
at every CHAIN query (`Q6EPrivateExclusion.repaired_q6e_fibre_empty`).  In a Z10B frame the P5 seam
repair fixes every tile presenting a `c43-r1-Q…` label
(`Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq`); the seed and DROP blocks
of `Z10BStructural.base` spell every face label after a literal stem separated from the CHAIN heads
(`seed_stem`, `drop_stem`; the structural walk of `Tile.Construction.Family.OwnedBaseAtWalk` with
the stem leaf), so only the core remains.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedBaseAtWalk (stemIn_of_any)
open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls Residual
  foreign_installed_free)
open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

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

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SD (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> sd_tac

theorem root_stem : StemIn SD Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  sd_tac

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SD l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn SD (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · sd_tac
  · sd_tac

theorem bridge_stem (g : String) (k : Nat) : StemIn SD (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sd_tac

theorem oldLaunch_stem : StemIn SD (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sd_tac

theorem portLabel_stem : StemIn SD Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  sd_tac

theorem private_prefix_stem (g : String) : StemIn SD ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sd_tac

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

/-- A framed stemmed label is outside the CHAIN namespaces, in every frame. -/
theorem framed_not_chain {m : String} (h : StemIn SD m) (j : Fin 4) :
    ¬ ChainCls (Tile.Construction.Frames.Frozen.label j m) :=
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
private theorem fam_of_mem (I : Tile.Construction.Family.Inventory String)
    (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Construction.Family.Inventory.mem_stock.mp hx

set_option linter.constructorNameAsVariable false in
/-- The installed-family case analysis of `platform_core`. -/
private theorem family_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String) (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L))
    (fam : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (hfam : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family fam).stock) :
    ∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L)) := by
  have hcf : ChainCls (Tile.Construction.Frames.Frozen.label k L) :=
    Tile.Construction.Probe.TailChainPrivatePlatform.framed_class k L hc
  by_cases hr : Residual fam
  · obtain ⟨q, tail, rfl⟩ := chain_query hc
    cases fam with
    | z10b j =>
      have hmem : x ∈ ((Tile.Construction.Frames.Frozen.family j
          Tile.Construction.FrameZero.Z10BStructural.base).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [QueryHead.text_eq_qprefix, String.append_assoc,
        Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq, ← String.append_assoc,
        ← QueryHead.text_eq_qprefix] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mp hy with
          hy' | hy' | hy'
      · exact (framed_not_chain (seed_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · exact (framed_not_chain (drop_stem y hy' _ m hm) j (hml ▸ hcf)).elim
      · refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [Tile.Construction.Frames.Frozen.stock_family]
        exact Finset.mem_image_of_mem _ hy'
    | q6e j =>
      have hmem : x ∈ ((Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k (q.text ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Prefix.Q6EPrivateExclusion.repaired_q6e_fibre_empty] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | f j =>
      exact (Tile.Construction.Family.FChain.f_installed_free j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_installed_free fam hr x hfam D _ hxD hcf).elim

set_option linter.constructorNameAsVariable false in
/-- **Installed receivers of a CHAIN label are frozen-frame images of Z10B core tiles.**
Every tile of the installed platform presenting `label k L` (`L` in a CHAIN namespace) on a face
`D` is a tile of `Tile.Construction.Frames.Frozen.family j coreFamily` for some frame `j`, with the
same face. -/
theorem platform_core (k : Fin 4) (L : String) (hc : ChainCls L) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L)) :
    ∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L)) := by
  obtain ⟨fam, hfam⟩ := fam_of_mem Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam x hx
  exact family_core k L hc D x hxD fam hfam

end Tile.Construction.Chain.Platform

#print axioms Tile.Construction.Chain.Platform.seed_stem
#print axioms Tile.Construction.Chain.Platform.drop_stem
#print axioms Tile.Construction.Chain.Platform.platform_core
