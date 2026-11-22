/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositOldBoundary
public import Tile.Construction.Passes.Delay.DepositRepairInternal

@[expose] public section


/-! Repaired physical fibres: fresh internal edges, retained old boundary
receivers, and the actual reset/tail/TRAVEL handoffs. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositRepairFibres
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

theorem final_no_reset (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    l ≠ .resetStart μ p token := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp

theorem final_tail_direction (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (k : DKey) (hl : l = .route μ p k .tailFork) : d = xm := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp_all

theorem final_gate_direction (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (hl : l = .gate μ p) : d = zp := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp_all

/-- The new deposit head is the complete fresh-prefix receiver of its
live reset label. Control witnesses with the same printed key coalesce. -/
theorem N_reset_fibre (a : Params) (r : Fin 4) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
    obtain ⟨b,j,i,rfl⟩ := (mem_N_iff t).mp hs
    rcases newTile_boundary_or_fresh b j i _ _ hface with
      ⟨hi,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
    · obtain ⟨hg,hj⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        (.resetStart b.1 b.2.1 (.live (key b))) j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      have heq : b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ key b = key a := by
        simpa only [Tile.Construction.Passes.Delay.Core.Label.resetStart.injEq,
          Tile.Construction.Passes.Delay.Core.ResetToken.live.injEq] using hg
      subst j
      exact Finset.mem_singleton.mpr
        (newTile_congr b a r i (firstIndex a) heq.1 heq.2.1 heq.2.2 hi)
    · exact False.elim (fresh_ne_query (fields b n) j r
        (.reset a.1 a.2.1 (.live (key a))) hfresh.symm)
    · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        l j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      exact False.elim (final_no_reset b d l hf _ _ _ hg)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (mem_newFibre _ _ _).mpr
    exact ⟨(mem_N_iff _).mpr ⟨a,r,firstIndex a,rfl⟩,newTile_first_input a r⟩

theorem N_idle_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (ph : Nat) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (.idle ph))) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p (.idle ph) rfl hspell.symm
    have hk : key a = .idle ph :=
      Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    obtain ⟨phase,b,f,z,hdep⟩ := key_deposit a
    rw [hk] at hdep
    cases hdep
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.live (.idle ph))) hfresh.symm
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage l j r μ
      p (.idle ph) rfl hspell.symm
    exact final_no_reset a d l hf μ p (.live (.idle ph)) hg

theorem N_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
      (.resetStart a.1 a.2.1 (.live (key a))) j r (.reset μ p (.dormant s)) hspell.symm
    obtain ⟨_,_,hbad⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
      μ a.1 p a.2.1 (.dormant s) (key a) (key_live a) hb.symm
    cases hbad
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.dormant s)) hfresh.symm
  · obtain ⟨ν,q,token,hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_shape l j r
      μ p (.dormant s) hspell.symm
    exact final_no_reset a d l hf ν q token hg

theorem N_tail_empty (r : Fin 4) (μ : Mode) (p : Parity) (k : DKey) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p k) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,he,hspell⟩
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_tail_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p k hspell.symm
    cases hg
  · exact fresh_ne_query (fields a n) j r (.tail μ p k) hfresh.symm
  · obtain ⟨hg,hj⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_tail_preimage l j r μ p k
      hspell.symm
    obtain rfl := final_tail_direction a d l hf μ p k hg
    subst j
    have hdir := ((Tile.Construction.Family.FrameAction.standard String).rotDir r).injective he
    exact (by decide : xp ≠ xm) hdir

theorem N_gate_empty (r : Fin 4) (μ : Mode) (p : Parity) :
    newFibre zm (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,he,hspell⟩
  · have hg := Tile.Construction.Passes.Delay.DepositFBoundary.dly_gate_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p hspell.symm
    cases hg
  · exact fresh_ne_gate (fields a n) j r μ p hfresh.symm
  · have hg := Tile.Construction.Passes.Delay.DepositFBoundary.dly_gate_preimage l j r μ p
      hspell.symm
    obtain rfl := final_gate_direction a d l hf μ p hg
    have hdir := congrArg (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm)
        he
    have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm = zm :=
      Tile.Construction.Passes.Delay.DepositTravelBoundary.zm_frame j
    simp only [hz,Equiv.symm_apply_apply] at hdir
    exact (by decide : zm ≠ zp) hdir

theorem star_singleton_retained (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String)
    (hold : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g = {t})
        (hsurvive : t ∉ E)
    (hnew : newFibre e g = ∅) : starInventory.fibre e g = {t} := by
  rw [star_fibre,hold,hnew,Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst u
    exact ⟨rfl,hsurvive⟩

/-- A live deposit reset replaces exactly its deleted old head by the
first actual new prefix type. -/
theorem deposit_reset_fibre (a : Params) (r : Fin 4) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  have hold := Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r a.1 a.2.1
      a.2.2.val (key_live a)
  change Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
    (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} at hold
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  have hdel := Tile.Construction.Passes.Delay.DepositOldBoundary.deposit_head_deleted r a.1 a.2.1
      a.2.2.val ph b f z hk
  have he : {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} \ E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact hn hdel
  rw [star_fibre,hold,N_reset_fibre,he,Finset.empty_union]

theorem idle_reset_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r μ p s
      (by simp [hk,DKey.live])
  · exact Tile.Construction.Passes.Delay.DepositFBoundary.idle_head_survives r μ p s ph hk
  · rw [hk]
    exact N_idle_reset_empty r μ p ph

theorem dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [star_fibre,Tile.Construction.Passes.Delay.DepositOldBoundary.U5_dormant_reset_empty,
      N_dormant_reset_empty]
  simp

theorem continuing_tail_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p (keyOf s)) r)) =
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
            (keyOf s))} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_tail_fibre r μ p s hs
  · exact Tile.Construction.Passes.Delay.DepositFBoundary.tailFork_survives r μ p (keyOf s)
  · exact N_tail_empty r μ p (keyOf s)

/-- The source launch carries its already normalized frame r. A producer
in frame j uses this theorem at r=1+j through the accepted gate renderer. -/
theorem travel_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_gate_fibre r μ p
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.travel_receiver_survives r μ p
  · exact N_gate_empty r μ p

#print axioms star_fibre
#print axioms key_live
#print axioms final_no_reset
#print axioms final_tail_direction
#print axioms final_gate_direction
#print axioms N_reset_fibre
#print axioms N_idle_reset_empty
#print axioms N_dormant_reset_empty
#print axioms N_tail_empty
#print axioms N_gate_empty
#print axioms star_singleton_retained
#print axioms deposit_reset_fibre
#print axioms idle_reset_fibre
#print axioms dormant_reset_empty
#print axioms continuing_tail_fibre
#print axioms travel_gate_fibre
#check @deposit_reset_fibre
#check @idle_reset_fibre
#check @dormant_reset_empty
#check @continuing_tail_fibre
#check @travel_gate_fibre
end Tile.Construction.Passes.Delay.DepositRepairFibres
