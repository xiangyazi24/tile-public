/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Levels
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Passes.Out.OutgoingEnvelope

/-! The tower chronology (`docs/r5-m3-tower-limit-proof.md` Lemma 2.3, the source analysis §§8–10).

Every site of level `m` is read at ONE snapshot stage `snapStage m`, the last
birth stage among the finitely many sites of level at most `m`. A requirement
edge `x → y` is a stagewise need of the snapshot record of `y` (`DNeed`), or a
need of the snapshot material of a consumer whose entry is `y` (`CNeed`).
Levels never increase along an edge, and equal-level edges are rank
inequalities in one stage history. Hence `(level, snapshot rank)` strictly
decreases along edges: the requirement relation is well founded and every
site has finitely many requirement ancestors (all of level at most its own).
The registration envelope is the proved theorem of the transport lanes. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Classical
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The registration envelope, proved from the transport lanes. -/
theorem registrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope
        code hcode hseed :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))

namespace TowerData
variable (T : TowerData code hcode hseed)

theorem F_fin (m : ℕ) : (T.F m).Finite := T.F_finite (registrationEnvelope code hcode hseed) m

/-- The snapshot stage of level `m`. -/
def snapStage (m : ℕ) : ℕ := (T.F_fin m).toFinset.sup T.birth

theorem birth_le_snapStage {m : ℕ} {p : Position 3} (hp : p ∈ T.F m) :
    T.birth p ≤ T.snapStage m :=
  Finset.le_sup (f := T.birth) ((T.F_fin m).mem_toFinset.mpr hp)

/-- The snapshot stage of a site: that of its level. -/
def snap (p : Position 3) : ℕ := T.snapStage (T.M p)

theorem birth_le_snap {p : Position 3} (hp : T.Present p) : T.birth p ≤ T.snap p :=
  T.birth_le_snapStage ⟨hp,le_refl _⟩

/-- The occurrence of a site in its snapshot stage. -/
def snapOcc {p : Position 3} (hp : T.Present p) : T.Occ (T.snap p) :=
  T.occAt hp (T.birth_le_snap hp)

theorem snapOcc_pos {p : Position 3} (hp : T.Present p) : T.pos _ (T.snapOcc hp) = p :=
  T.occAt_pos hp _

theorem M_snapOcc {p : Position 3} (hp : T.Present p) :
    T.lvl (T.reg _ (T.snapOcc hp)) = T.M p := by
  rw [← T.M_pos,T.snapOcc_pos]

theorem rk_snapOcc {p : Position 3} (hp : T.Present p) {n : ℕ} (hn : T.snap p = n)
    (z : T.Occ n) (hz : T.pos n z = p) : T.rk (T.snap p) (T.snapOcc hp) = T.rk n z := by
  subst hn
  rw [T.occ_eq ((T.snapOcc_pos hp).trans hz.symm)]

/-! ## Requirement edges -/

/-- `x` must precede `y` in the limit history. -/
def Edge (x y : Position 3) : Prop :=
  ∃ hy : T.Present y,
    (∃ z : T.Occ (T.snap y), T.pos _ z = x ∧ T.DNeed _ z (T.snapOcc hy)) ∨
    ∃ (w : Position 3) (hw : T.Present w) (z e : T.Occ (T.snap w)),
      T.pos _ z = x ∧ T.pos _ e = y ∧ T.CNeed _ (T.snapOcc hw) z e

theorem edge_of_dneed {y : Position 3} (hy : T.Present y) {z : T.Occ (T.snap y)}
    (h : T.DNeed _ z (T.snapOcc hy)) : T.Edge (T.pos _ z) y :=
  ⟨hy,Or.inl ⟨z,rfl,h⟩⟩

theorem edge_of_cneed {w : Position 3} (hw : T.Present w) {z e : T.Occ (T.snap w)}
    (h : T.CNeed _ (T.snapOcc hw) z e) : T.Edge (T.pos _ z) (T.pos _ e) :=
  ⟨T.present_pos _ e,Or.inr ⟨w,hw,z,e,rfl,rfl,h⟩⟩

/-- The chronology measure: level, then rank in the snapshot of that level. -/
def mu (p : Position 3) : ℕ ×ₗ ℕ :=
  if h : T.Present p then toLex (T.M p,T.rk (T.snap p) (T.snapOcc h)) else toLex (0,0)

/-- The common comparison: an edge between occurrences of one snapshot stage. -/
theorem mu_lt_of {N : ℕ} {x y : Position 3} {z o : T.Occ N} (hz : T.pos N z = x)
    (ho : T.pos N o = y) (hN : T.snap y = N) (hle : T.M x ≤ T.M y)
    (hlt : T.rk N z < T.rk N o) : T.mu x < T.mu y := by
  have hx : T.Present x := hz ▸ T.present_pos N z
  have hy : T.Present y := ho ▸ T.present_pos N o
  unfold mu
  rw [dif_pos hx,dif_pos hy,Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    have hNx : T.snap x = N := by unfold snap; rw [h]; exact hN
    rw [T.rk_snapOcc hx hNx z hz,T.rk_snapOcc hy hN o ho]
    exact hlt

theorem edge_M {x y : Position 3} (h : T.Edge x y) : T.Present x ∧ T.M x ≤ T.M y := by
  obtain ⟨hy,⟨z,rfl,hd⟩ | ⟨w,hw,z,e,rfl,rfl,hc⟩⟩ := h
  · refine ⟨T.present_pos _ z,?_⟩
    rw [T.M_pos,← T.M_snapOcc hy]
    exact T.dneed_lvl hd
  · refine ⟨T.present_pos _ z,?_⟩
    rw [T.M_pos,T.M_pos]
    exact (T.cneed_lvl hc).1

theorem edge_mu {x y : Position 3} (h : T.Edge x y) : T.mu x < T.mu y := by
  have hM := (T.edge_M h).2
  obtain ⟨hy,⟨z,hz,hd⟩ | ⟨w,hw,z,e,hz,he,hc⟩⟩ := h
  · exact T.mu_lt_of hz (T.snapOcc_pos hy) rfl hM (T.dneed_lt hd)
  · have hlv := T.cneed_lvl hc
    have hMy : T.M y = T.M w := by
      rw [← he,T.M_pos,hlv.2,T.M_snapOcc hw]
    have hN : T.snap y = T.snap w := by unfold snap; rw [hMy]
    exact T.mu_lt_of hz he hN hM (T.cneed_lt hc)

/-- **Lemma 2.3 (tower chronology).** -/
theorem chronology_wf : WellFounded T.Edge :=
  Subrelation.wf (fun h => T.edge_mu h) (InvImage.wf T.mu wellFounded_lt)

theorem transGen_F {x y : Position 3} (h : Relation.TransGen T.Edge x y) : x ∈ T.F (T.M y) := by
  induction h with
  | single h => exact ⟨(T.edge_M h).1,(T.edge_M h).2⟩
  | tail _ hbc ih => exact ⟨ih.1,le_trans ih.2 (T.edge_M hbc).2⟩

theorem chronology_finite (y : Position 3) : Set.Finite {x | Relation.TransGen T.Edge x y} :=
  (T.F_fin (T.M y)).subset (fun _ h => T.transGen_F h)

end TowerData
end

#print axioms registrationEnvelope
#print axioms TowerData.edge_mu

end Tile.Construction.Tower.Sites
