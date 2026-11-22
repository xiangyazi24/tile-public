/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedBaseRecv
import Tile.Construction.Family.OwnedBaseAtClosed
import Tile.Construction.Family.OwnedFamAssembly
import Tile.Construction.Family.OwnedFamF
import Tile.Construction.Family.OwnedSpecial
import Tile.Construction.Prefix.StringLo3

/-!
# `ExitStep`, `G2Source` closed, and G2's forcedness on the catalogue repoint alone

* `exitStep : Tile.Construction.Family.OwnedSource.ExitStep`: the local step from the fork of a
  visited station to its exit in the Z10B source `Sz`.  Non-final: the fork launches the next LU
  across `zp`; the receivers of `lo[o,o:kQ6SER.<next>,3]` on `zm` in the whole base are exactly the
  LU of `next` (`Tile.Construction.Prefix.StringLo3.string_lo3_fibre` inside the odd family; the
  other components by their label classification: stems, PROBE names, the launch literal only for
  `next = head`, which `step_ne_head` excludes).  Final: the fork hands over to the working-reset
  head across `yp`; the receivers of `c43-r1-reset-start[o,Q6SER-complete]` on `ym` are exactly
  `headTile` (`Tile.Construction.Prefix.WorkingReset.entry_fibre`; no station tile before the fork
  carries a `resetStart`, the fork's `ym` is blank, the retained seal roles never carry the original
  reset). The remaining faces of the fork have an occupied neighbour (the last guide cell, the exit
  guard) or are blank.
* `g2Source : G2Source D Sz`, no hypothesis.
* `hroute_of_repoint`: G2 obligation 11 (`hroute` of `g2_typed_contracts_geom`) from the
  catalogue repoint of `.q6e` alone.

No `sorry`, `axiom` or `native_decide`; no stock enumeration.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSourceClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Family.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned (Sz Sz_tileSet)
open Tile.Construction.Family.OwnedFrameZero (oddHeads)
open Tile.Construction.Family.OwnedSource
open Tile.Construction.Family.OwnedBaseRecv
open Tile.Construction.Family.OwnedBaseAtWalk
open Tile.Construction.Prefix.PrefixeTypedOff (Off)
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.Transition (step)
open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)
open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)
open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece resetKey)
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver luTile nextState)
open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

/-! ## 1. Occupied sets along a route prefix -/

/-! ## 2. Positions -/

macro "pos_ne" : tactic =>
  `(tactic| (intro h; first
      | (have h0 := congrFun h 0; revert h0; decide)
      | (have h1 := congrFun h 1; revert h1; decide)
      | (have h2 := congrFun h 2; revert h2; decide)))

/-! ## 3. The spelled fork -/

/-- The spelled fork of a visited station. -/
abbrev fkS (t : State × Bool × List Bool) : PhysicalTile 3 String :=
  physicalSpell (forkTile true t.1 t.2.1)

theorem fork_fst (t : State × Bool × List Bool) : (spellMove (forkMove t)).1 = pos 31 1 0 := rfl

theorem fork_snd (t : State × Bool × List Bool) : (spellMove (forkMove t)).2 = fkS t := rfl

theorem fkS_zp (t : State × Bool × List Bool) :
    fkS t zp = some (labelSpell (.north (.lo true (step t.1 t.2.1).2 3))) := rfl

theorem fkS_yp (t : State × Bool × List Bool) :
    fkS t yp = some (labelSpell (.resetStart true (resetKey (step t.1 t.2.1).2))) := rfl

theorem fkS_xp (t : State × Bool × List Bool) : fkS t xp = none := rfl
theorem fkS_ym (t : State × Bool × List Bool) : fkS t ym = none := rfl
theorem fkS_zm (t : State × Bool × List Bool) : fkS t zm = none := rfl

theorem fork_ym (s : State) (b : Bool) : forkTile true s b ym = none := rfl

theorem mem_inc {x u : PhysicalTile 3 String} {e : Direction 3} :
    x ∈ incomingTiles Sz u e ↔
      x ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock ∧ x e.opposite = u e ∧
          (u e).isSome := by
  rw [mem_incomingTiles, Sz_bond]
  exact Iff.rfl

/-! ## 4. Label classification of the non-station components (full form) -/

/-- Seed, DROP7, return, PROBE: a stem, off the namespace, or the launch literal. -/
def Cls3 (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ ∨ ℓ =
    Tile.Construction.Labels.DRPString.portLabel

/-- Working reset: a stem or the reset entry. -/
def ClsW (ℓ : String) : Prop := StemIn P ℓ ∨ ℓ = Tile.Construction.Prefix.WorkingReset.resetEntry

/-- Seal: a stem or off the namespace. -/
def ClsS (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ

theorem not_headIn_of_stem {ℓ : String} (h : StemIn P ℓ) : ¬ HeadIn oddHeads ℓ :=
  not_headIn_of_stemIn P_sep h

theorem not_headIn_of_off {ℓ : String} (h : Off ℓ) : ¬ HeadIn oddHeads ℓ :=
  Tile.Construction.Prefix.PrefixeTypedOwned.not_headIn_of_clear h.clear

macro "stem_only" : tactic =>
  `(tactic| (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]); stem_tac; done))

macro "cls3_tac" : tactic =>
  `(tactic| first | stem_only | exact Or.inr (Or.inr rfl))

macro "clsW_tac" : tactic =>
  `(tactic| first | stem_only | exact Or.inr rfl)

/-! ### Seed -/

/-- Every LEG label begins with a literal stem of `P`. -/
theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn P (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only
                                                  [Tile.Construction.Labels.LegSource.spell] <;>
    stem_tac

theorem leg_cls (l : Tile.Construction.Labels.LegSource.Label) :
    Cls3 (Tile.Construction.Labels.LegSource.spell l) :=
  Or.inl (leg_stem l)

/-- The private root glue begins with a literal stem of `P`. -/
theorem root_stem : StemIn P Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  stem_tac

theorem root_cls : Cls3 Tile.Construction.FrameZero.Seed.privateRootGlue := Or.inl root_stem

theorem seed_cls : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Cls3 l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_cls m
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
    all_goals (subst hl; exact leg_cls .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_cls)

/-! ### DROP7 -/

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_cls (g : String) : Cls3 (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · cls3_tac
  · cls3_tac

/-- The DROP7 bridge labels begin with a literal stem of `P`. -/
theorem bridge_stem (g : String) (k : Nat) : StemIn P (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  stem_tac

theorem bridge_cls (g : String) (k : Nat) : Cls3 (bridgeLabel g k) := Or.inl (bridge_stem g k)

/-- The old launch label begins with a literal stem of `P`. -/
theorem oldLaunch_stem : StemIn P (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  stem_tac

theorem oldLaunch_cls : Cls3 (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    Or.inl oldLaunch_stem

/-- The private-prefixed labels begin with a literal stem of `P`. -/
theorem private_prefix_stem (g : String) : StemIn P ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  stem_tac

theorem private_prefix_cls (g : String) : Cls3 ("DRP7_Q6SER_PRIVATE:" ++ g) :=
  Or.inl (private_prefix_stem g)

theorem old_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_cls g))
    (fun g k hg => hn (hg ▸ bridge_cls g k))
    (fun hg => hn (hg ▸ oldLaunch_cls))] at hm
  exact Finset.notMem_empty _ hm

theorem private_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ Or.inr (Or.inr rfl)))
    (fun g hg => hn (hg ▸ private_prefix_cls g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_cls : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_cls τ h e l hl
  · exact private_cls τ h e l hl

end Drop

/-! ### Working reset -/

theorem reset_namespace_cls (l : String) :
    ClsW (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  clsW_tac

theorem reset_first_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ClsW (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> clsW_tac

theorem reset_final_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ClsW (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> clsW_tac

theorem reset_edge_cls (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    ClsW (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  clsW_tac

theorem reset_role_cls (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : ClsW l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_final_cls _
      | with_reducible exact reset_edge_cls _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_namespace_cls _

theorem reset_cls : ∀ τ ∈ Tile.Construction.Prefix.WorkingReset.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsW l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
  change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_cls r e l h

/-! ### Periodic return -/

/-- Every periodic or direct return port begins with a literal stem of `P`. -/
theorem return_port_stem (a : Tile.Construction.Prefix.Return.Port) :
    StemIn P (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;>
    ((try simp only [String.reduceAppend]); stem_tac)

theorem return_port_cls (a : Tile.Construction.Prefix.Return.Port) :
    Cls3 (Tile.Construction.Prefix.Return.spell a) :=
  Or.inl (return_port_stem a)

theorem return_cls : ∀ τ ∈ Tile.Construction.Prefix.Return.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
  change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_cls m

/-! ### Seal: the retained roles never carry the original reset -/

macro "seal_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> first
      | done
      | (intro hc; cases hc)
      | (exfalso; simp [Tile.Construction.Prefix.SealLN.capIndex] at *)))

theorem seal_face (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port) (h : Tile.Construction.Prefix.SealLN.typedFaces r e =
        some p) :
    p ≠ .originalReset := by
  cases r with
  | cap i =>
    have hne : (Tile.Construction.Prefix.SealLN.capIndex i).val ≠ 0 := by
      simp [Tile.Construction.Prefix.SealLN.capIndex]
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.capTile,
      Tile.Construction.Prefix.SealLN.serialTile, if_neg hne] at h
    split_ifs at h
    all_goals seal_close h
  | west i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h
    all_goals seal_close h
  | head i =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.serialTile] at h
    split_ifs at h
    all_goals seal_close h
  | fork =>
    simp only [Tile.Construction.Prefix.SealLN.typedFaces, Tile.Construction.Prefix.SealLN.forkTile]
        at h
    split_ifs at h
    all_goals seal_close h

theorem seal_port_cls (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .originalReset) :
    ClsS (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p with
  | launch =>
    exact Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.probe_label_off
        (.north (.lo false .head 3)))
  | originalReset => exact absurd rfl hp
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.returnExit]; stem_only

theorem seal_cls : ∀ τ ∈ Tile.Construction.Prefix.SealLN.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsS l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
  change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_cls m (seal_face r e m hm)

/-! ## 5. The two receiver fibres in the base -/

theorem lu_mem_gen (s : State) : readerTile true s false .lu ∈
    Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece]

theorem lu_zm (s : State) :
    luTile s zm = some (labelSpell (.north (.lo true s 3))) := by
  have h := Finset.mem_singleton_self (physicalSpell (readerTile true s false .lu))
  rw [← Tile.Construction.Prefix.StringLo3.string_lo3_fibre s false] at h
  exact (Tile.Construction.Family.Family.mem_fibre.mp h).2

theorem headIn_lo (s : State) : HeadIn oddHeads (labelSpell (.north (.lo true s 3))) :=
  Tile.Construction.Family.OwnedPresent.fineL_headIn_odd _ (Or.inr ⟨_, rfl, rfl⟩)

theorem headIn_resetEntry : HeadIn oddHeads Tile.Construction.Prefix.WorkingReset.resetEntry := by
  rw [← spell_resetEntry]
  exact Tile.Construction.Family.OwnedPresent.fineL_headIn_odd _ (Or.inl rfl)

theorem portLabel_ne_resetEntry : Tile.Construction.Labels.DRPString.portLabel ≠
    Tile.Construction.Prefix.WorkingReset.resetEntry := by
  rw [← spell_portLabel, ← spell_resetEntry]
  intro h
  cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h

/-- A launch label `lo[o,o:kQ6SER.<s>,3]` on a non-station component: impossible for `s ≠ head`. -/
theorem lo_not_cls3 (s : State) (hs : s ≠ .head) (h : Cls3 (labelSpell (.north (.lo true s 3)))) :
    False := by
  rcases h with h | h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · exact not_headIn_of_off h (headIn_lo s)
  · rw [← spell_portLabel] at h
    cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h
    exact hs rfl

theorem lo_not_clsW (s : State) (h : ClsW (labelSpell (.north (.lo true s 3)))) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · rw [← spell_resetEntry] at h
    cases Tile.Construction.Family.OwnedSpellInj.labelSpell_injective h

theorem lo_not_clsS (s : State) (h : ClsS (labelSpell (.north (.lo true s 3)))) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · exact not_headIn_of_off h (headIn_lo s)

theorem reset_not_cls3 (h : Cls3 Tile.Construction.Prefix.WorkingReset.resetEntry) : False := by
  rcases h with h | h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry
  · exact portLabel_ne_resetEntry h.symm

theorem reset_not_clsS (h : ClsS Tile.Construction.Prefix.WorkingReset.resetEntry) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry

/-- **The receivers of the fork's launch label are the next LU** (non-final station). -/
theorem inc_zp (t : State × Bool × List Bool) :
    incomingTiles Sz (fkS t) zp = {luTile (nextState t.1 t.2.1)} := by
  have hne : (step t.1 t.2.1).2 ≠ .head := Tile.Construction.Family.OwnedFrame.step_ne_head _ _
  ext x
  rw [mem_inc, fkS_zp, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxe, -⟩
    change x zm = some _ at hxe
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock] at hx
    rcases hx with hseed | hdrop | hcore
    · exact (lo_not_cls3 _ hne (seed_cls x hseed _ _ hxe)).elim
    · exact (lo_not_cls3 _ hne (drop_cls x hdrop _ _ hxe)).elim
    · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · have hf : x ∈ Tile.Construction.Prefix.OddFamily.stringFamily.fibre zm
            (some (labelSpell (.north (.lo true (step t.1 t.2.1).2 3)))) :=
          Tile.Construction.Family.Family.mem_fibre.mpr ⟨hodd, hxe⟩
        rw [Tile.Construction.Prefix.StringLo3.string_lo3_fibre _ false,
          Finset.mem_singleton] at hf
        exact hf
      · exact (lo_not_clsW _ (reset_cls x hreset _ _ hxe)).elim
      · exact (lo_not_cls3 _ hne (return_cls x hret _ _ hxe)).elim
      · exact (lo_not_clsS _ (seal_cls x hseal _ _ hxe)).elim
      · exact (lo_not_clsS _ (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.station_off x hps _
          _ hxe))).elim
      · exact (lo_not_clsS _ (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.reset_off x hpr _ _
          hxe))).elim
  · rintro rfl
    refine ⟨spell_mem_Sz (lu_mem_gen _), ?_, rfl⟩
    exact lu_zm _

/-- **The receivers of the final fork's reset label are the working-reset head.** -/
theorem inc_yp (t : State × Bool × List Bool) (hdone : (step t.1 t.2.1).2 = .done) :
    incomingTiles Sz (fkS t) yp = {Tile.Construction.Prefix.WorkingReset.headTile} := by
  have hlab : fkS t yp = some Tile.Construction.Prefix.WorkingReset.resetEntry := by
    rw [fkS_yp, hdone, ← spell_resetEntry]
    rfl
  ext x
  rw [mem_inc, hlab, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxe, -⟩
    change x ym = some _ at hxe
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock] at hx
    rcases hx with hseed | hdrop | hcore
    · exact (reset_not_cls3 (seed_cls x hseed _ _ hxe)).elim
    · exact (reset_not_cls3 (drop_cls x hdrop _ _ hxe)).elim
    · rw [Tile.Construction.FrameZero.Core.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · exfalso
        obtain ⟨s', b', q, a, ha, rfl⟩ :=
          (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mp hodd
        rw [← spell_resetEntry] at hxe
        obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp hxe
        have hl' : l = .resetStart true .complete :=
          Tile.Construction.Family.OwnedSpellInj.labelSpell_injective hls
        subst hl'
        have hmem : (q, a) ∈ piece (s', b', []) := ha
        rw [piece_eq] at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact xsT_noRes (s', b', []) _ hm ym _ hl true .complete rfl
        · rw [List.mem_singleton] at hm
          cases hm
          change forkTile true s' b' ym = some _ at hl
          rw [fork_ym] at hl
          cases hl
      · have hf : x ∈ Tile.Construction.Prefix.WorkingReset.family.fibre
          Tile.Construction.Prefix.Return.ym
            (some Tile.Construction.Prefix.WorkingReset.resetEntry) :=
          Tile.Construction.Family.Family.mem_fibre.mpr ⟨hreset, hxe⟩
        rw [Tile.Construction.Prefix.WorkingReset.entry_fibre, Finset.mem_singleton] at hf
        exact hf
      · exact (reset_not_cls3 (return_cls x hret _ _ hxe)).elim
      · exact (reset_not_clsS (seal_cls x hseal _ _ hxe)).elim
      · exact (reset_not_clsS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.station_off x hps
          _ _ hxe))).elim
      · exact (reset_not_clsS (Or.inr (Tile.Construction.Prefix.PrefixeTypedProbe.reset_off x hpr _
          _ hxe))).elim
  · rintro rfl
    refine ⟨?_, Tile.Construction.Prefix.WorkingReset.head_receives, rfl⟩
    rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock,
        Tile.Construction.FrameZero.Core.mem_core_stock]
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have h := Finset.mem_singleton_self Tile.Construction.Prefix.WorkingReset.headTile
    rw [← Tile.Construction.Prefix.WorkingReset.entry_fibre] at h
    exact (Tile.Construction.Family.Family.mem_fibre.mp h).1

/-! ## 6. The exit step -/

/-! ## 7. `G2Source` closed; G2's forcedness on the repoint alone -/



end
end Tile.Construction.Family.OwnedSourceClosed

#print axioms Tile.Construction.Family.OwnedSourceClosed.inc_zp
#print axioms Tile.Construction.Family.OwnedSourceClosed.inc_yp