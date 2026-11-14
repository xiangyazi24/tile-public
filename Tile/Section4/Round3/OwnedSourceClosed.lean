/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedBaseRecv
import Tile.Section4.Round3.OwnedBaseAtClosed
import Tile.Section4.Round3.OwnedFamAssembly
import Tile.Section4.Round3.OwnedFamF
import Tile.Section4.Round3.OwnedG2Special
import Tile.Section4.Round3.Q6StructuralStringLo3

/-!
# `ExitStep`, `G2Source` closed, and G2's forcedness on the catalogue repoint alone

* `exitStep : OwnedSource.ExitStep`: the local step from the fork of a visited station to
  its exit in the Z10B source `Sz`.  Non-final: the fork launches the next LU across `zp`; the
  receivers of `lo[o,o:kQ6SER.<next>,3]` on `zm` in the whole base are exactly the LU of `next`
  (`Q6StructuralStringLo3.string_lo3_fibre` inside the odd family; the other components by their
  label classification: stems, PROBE names, the launch literal only for `next = head`, which
  `step_ne_head` excludes).  Final: the fork hands over to the working-reset head across `yp`;
  the receivers of `c43-r1-reset-start[o,Q6SER-complete]` on `ym` are exactly `headTile`
  (`Q6StructuralWorkingReset.entry_fibre`; no station tile before the fork carries a
  `resetStart`, the fork's `ym` is blank, the retained seal roles never carry the original reset).
  The remaining faces of the fork have an occupied neighbour (the last guide cell, the exit
  guard) or are blank.
* `g2Source : G2Source D Sz`, no hypothesis.
* `hroute_of_repoint`: G2 obligation 11 (`hroute` of `g2_typed_contracts_geom`) from the
  catalogue repoint of `.q6e` alone.

No `sorry`, `axiom` or `native_decide`; no stock enumeration.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedSourceClosed

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.Round3.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2 (Sz Sz_tileSet)
open Tile.Section4.Round3.OwnedZ10B (oddHeads)
open Tile.Section4.Round3.OwnedSource
open Tile.Section4.Round3.OwnedBaseRecv
open Tile.Section4.Round3.OwnedBaseAtWalk
open Tile.Section4.Round3.Q6eTypedOff (Off)
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralTransition (step)
open Tile.Section4.Round3.Q6StructuralReader (Label readerTile readerPos readerPiece)
open Tile.Section4.Round3.Q6StructuralSpelling (labelSpell physicalSpell)
open Tile.Section4.Round3.Q6StructuralStation (stationPiece forkTile nativePiece resetKey)
open Tile.Section4.Round3.G2TypedDriver (typedDriver luTile nextState)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)

noncomputable section

/-! ## 1. Occupied sets along a route prefix -/

theorem mem_foldl_iff {α : Type} (L : List (PhysicalMove 3 α)) :
    ∀ (occ : Finset (Position 3)) (p : Position 3),
      p ∈ L.foldl (fun o m => insert m.1 o) occ ↔ p ∈ occ ∨ ∃ m ∈ L, m.1 = p := by
  induction L with
  | nil => intro occ p; simp
  | cons a L ih =>
    intro occ p
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro ((rfl | h) | ⟨m, hm, rfl⟩)
      · exact Or.inr ⟨a, List.mem_cons.mpr (Or.inl rfl), rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, List.mem_cons.mpr (Or.inr hm), rfl⟩
    · rintro (h | ⟨m, hm, rfl⟩)
      · exact Or.inl (Or.inr h)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨m, hm, rfl⟩

/-- The occupied set after the station before its fork. -/
def O (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  ((xsT t).map spellMove).foldl (fun o m => insert m.1 o) (srcOcc t final)

theorem mem_O_iff (t : State × Bool × List Bool) (final : Bool) (p : Position 3) :
    p ∈ O t final ↔ p ∈ srcOcc t final ∨ ∃ m ∈ (xsT t).map spellMove, m.1 = p :=
  mem_foldl_iff _ _ _

theorem mem_O_of_occ {t : State × Bool × List Bool} {final : Bool} {p : Position 3}
    (h : p ∈ srcOcc t final) : p ∈ O t final :=
  (mem_O_iff t final p).mpr (Or.inl h)

theorem mem_O_of_xsT (t : State × Bool × List Bool) (final : Bool) {m : PhysicalMove 3 Label}
    (h : m ∈ xsT t) : m.1 ∈ O t final :=
  (mem_O_iff t final _).mpr (Or.inr ⟨spellMove m, List.mem_map.mpr ⟨m, h, rfl⟩, rfl⟩)

theorem exitGuard_mem (t : State × Bool × List Bool) (final : Bool) :
    Tile.Section4.Round3.G2TypedDriver.exitGuard final ∈ srcOcc t final :=
  Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-! ## 2. Positions -/

macro "pos_ne" : tactic =>
  `(tactic| (intro h; first
      | (have h0 := congrFun h 0; revert h0; decide)
      | (have h1 := congrFun h 1; revert h1; decide)
      | (have h2 := congrFun h 2; revert h2; decide)))

theorem nbr_fork_zp : nbr (pos 31 1 0) zp = pos 31 1 1 := by
  funext i; fin_cases i <;> rfl

theorem nbr_fork_yp : nbr (pos 31 1 0) yp = pos 31 2 0 := by
  funext i; fin_cases i <;> rfl

theorem nbr_fork_xm : nbr (pos 31 1 0) xm = pos 30 1 0 := by
  funext i; fin_cases i <;> rfl

/-- The last guide cell sits west of the fork. -/
theorem guide_last (t : State × Bool × List Bool) : ∃ m ∈ xsT t, m.1 = pos 30 1 0 := by
  have hpt : Tile.Section4.Round3.Q6StructuralGuide.thisPoint ⟨62, by decide⟩ = (30, 1, 0) := by
    decide +kernel
  refine ⟨(pos 30 1 0, Tile.Section4.Round3.Q6StructuralStation.firstGuideTile true t.1 t.2.1
    (pos 30 1 0) (Tile.Section4.Round3.Q6StructuralGuide.guideTile true (step t.1 t.2.1).2
      ⟨62, by decide⟩)), ?_, rfl⟩
  unfold Tile.Section4.Round3.OwnedSource.xsT
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(pos 30 1 0, Tile.Section4.Round3.Q6StructuralGuide.guideTile true (step t.1 t.2.1).2
    ⟨62, by decide⟩), ?_, rfl⟩
  apply List.mem_map.mpr
  refine ⟨⟨62, by decide⟩, List.mem_finRange _, ?_⟩
  simp only [hpt]

/-- The last guide cell is occupied after the station before its fork. -/
theorem guide_last_mem (t : State × Bool × List Bool) (final : Bool) :
    pos 30 1 0 ∈ O t final := by
  obtain ⟨m, hm, hmp⟩ := guide_last t
  have h := mem_O_of_xsT t final hm
  rw [hmp] at h
  exact h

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

theorem indexedIncoming_none {S : System 3 String} {index : PortIndex 3 String}
    {u : PhysicalTile 3 String} {e : Direction 3} (h : u e = none) :
    indexedIncoming S index u e = ∅ := by
  unfold indexedIncoming
  rw [h]

theorem indexedIncoming_Sz (u : PhysicalTile 3 String) (e : Direction 3) :
    indexedIncoming Sz (canonicalIndex Sz.tileSet) u e = incomingTiles Sz u e :=
  indexedIncoming_eq_incomingTiles Sz _ (canonicalIndex_checkB _) u e

theorem mem_inc {x u : PhysicalTile 3 String} {e : Direction 3} :
    x ∈ incomingTiles Sz u e ↔
      x ∈ Z10BStructural.base.stock ∧ x e.opposite = u e ∧ (u e).isSome := by
  rw [mem_incomingTiles, Sz_bond]
  exact Iff.rfl

/-! ## 4. Label classification of the non-station components (full form) -/

/-- Seed, DROP7, return, PROBE: a stem, off the namespace, or the launch literal. -/
def Cls3 (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ ∨ ℓ = DRPString.portLabel

/-- Working reset: a stem or the reset entry. -/
def ClsW (ℓ : String) : Prop := StemIn P ℓ ∨ ℓ = Q6StructuralWorkingReset.resetEntry

/-- Seal: a stem or off the namespace. -/
def ClsS (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ

theorem not_headIn_of_stem {ℓ : String} (h : StemIn P ℓ) : ¬ HeadIn oddHeads ℓ :=
  not_headIn_of_stemIn P_sep h

theorem not_headIn_of_off {ℓ : String} (h : Off ℓ) : ¬ HeadIn oddHeads ℓ :=
  Q6eTypedOwned.not_headIn_of_clear h.clear

macro "stem_only" : tactic =>
  `(tactic| (apply Or.inl; (try simp only [Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]); stem_tac; done))

macro "cls3_tac" : tactic =>
  `(tactic| first | stem_only | exact Or.inr (Or.inr rfl))

macro "clsW_tac" : tactic =>
  `(tactic| first | stem_only | exact Or.inr rfl)

/-! ### Seed -/

theorem leg_cls (l : LegStructuralSource.Label) : Cls3 (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only [LegStructuralSource.spell] <;> cls3_tac

theorem root_cls : Cls3 Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  cls3_tac

theorem seed_cls : ∀ τ ∈ Z10BStructuralSeed.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Cls3 l := by
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Cls3 l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_cls m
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
    all_goals (subst hl; exact leg_cls .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_cls)

/-! ### DROP7 -/

section Drop

open Tile.Section4.Round3.Q6StructuralDropSource

theorem prefix_cls (g : String) : Cls3 (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · cls3_tac
  · cls3_tac

theorem bridge_cls (g : String) (k : Nat) : Cls3 (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  cls3_tac

theorem oldLaunch_cls : Cls3 (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  cls3_tac

theorem private_prefix_cls (g : String) : Cls3 ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  cls3_tac

theorem old_cls : ∀ τ ∈ Z10BStructuralDrop.oldFamily.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_cls g))
    (fun g k hg => hn (hg ▸ bridge_cls g k))
    (fun hg => hn (hg ▸ oldLaunch_cls))] at hm
  exact Finset.notMem_empty _ hm

theorem private_cls : ∀ τ ∈ Z10BStructuralDrop.privateFamily.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ Or.inr (Or.inr rfl)))
    (fun g hg => hn (hg ▸ private_prefix_cls g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_cls : ∀ τ ∈ Z10BStructuralDrop.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Cls3 l := by
  intro τ hτ e l hl
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_cls τ h e l hl
  · exact private_cls τ h e l hl

end Drop

/-! ### Working reset -/

theorem reset_namespace_cls (l : String) :
    ClsW (Q6StructuralWorkingReset.namespaceReset l) := by
  dsimp only [Q6StructuralWorkingReset.namespaceReset]
  clsW_tac

theorem reset_first_cls (a : Q6StructuralStitch.ResetPhase) :
    ClsW (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.namespaceReset] <;> clsW_tac

theorem reset_final_cls (a : Q6StructuralStitch.ResetPhase) :
    ClsW (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset] <;> clsW_tac

theorem reset_edge_cls (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    ClsW (Q6StructuralWorkingReset.edge a k) := by
  dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]
  clsW_tac

theorem reset_role_cls (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : ClsW l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_final_cls _
      | with_reducible exact reset_edge_cls _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_cls _
      | with_reducible exact reset_namespace_cls _

theorem reset_cls : ∀ τ ∈ Q6StructuralWorkingReset.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsW l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
  change Q6StructuralWorkingReset.recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_cls r e l h

/-! ### Periodic return -/

theorem return_port_cls (a : Q6StructuralReturn.Port) : Cls3 (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> cls3_tac

theorem return_cls : ∀ τ ∈ Q6StructuralReturn.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Cls3 l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
  change Q6StructuralReturn.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_cls m

/-! ### Seal: the retained roles never carry the original reset -/

macro "seal_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> first
      | done
      | (intro hc; cases hc)
      | (exfalso; simp [Q6StructuralSealLN.capIndex] at *)))

theorem seal_face (r : Q6StructuralSealLN.Role) (e : Direction 3)
    (p : Q6StructuralSealLN.Port) (h : Q6StructuralSealLN.typedFaces r e = some p) :
    p ≠ .originalReset := by
  cases r with
  | cap i =>
    have hne : (Q6StructuralSealLN.capIndex i).val ≠ 0 := by
      simp [Q6StructuralSealLN.capIndex]
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.capTile,
      Q6StructuralSealLN.serialTile, if_neg hne] at h
    split_ifs at h
    all_goals seal_close h
  | west i =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.serialTile] at h
    split_ifs at h
    all_goals seal_close h
  | head i =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.serialTile] at h
    split_ifs at h
    all_goals seal_close h
  | fork =>
    simp only [Q6StructuralSealLN.typedFaces, Q6StructuralSealLN.forkTile] at h
    split_ifs at h
    all_goals seal_close h

theorem seal_port_cls (p : Q6StructuralSealLN.Port) (hp : p ≠ .originalReset) :
    ClsS (Q6StructuralSealLN.spell p) := by
  cases p with
  | launch =>
    exact Or.inr (Q6eTypedProbe.probe_label_off (.north (.lo false .head 3)))
  | originalReset => exact absurd rfl hp
  | _ => dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.returnExit]; stem_only

theorem seal_cls : ∀ τ ∈ Q6StructuralSealLN.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → ClsS l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
  change Q6StructuralSealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_cls m (seal_face r e m hm)

/-! ## 5. The two receiver fibres in the base -/

theorem lu_mem_gen (s : State) : readerTile true s false .lu ∈
    Tile.Section4.Round3.Q6StructuralOddFamily.stationFamily.stock := by
  apply (Tile.Section4.Round3.Q6StructuralOddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece]

theorem lu_zm (s : State) :
    luTile s zm = some (labelSpell (.north (.lo true s 3))) := by
  have h := Finset.mem_singleton_self (physicalSpell (readerTile true s false .lu))
  rw [← Tile.Section4.Round3.Q6StructuralStringLo3.string_lo3_fibre s false] at h
  exact (Family.mem_fibre.mp h).2

theorem headIn_lo (s : State) : HeadIn oddHeads (labelSpell (.north (.lo true s 3))) :=
  OwnedG2Present.fineL_headIn_odd _ (Or.inr ⟨_, rfl, rfl⟩)

theorem headIn_resetEntry : HeadIn oddHeads Q6StructuralWorkingReset.resetEntry := by
  rw [← spell_resetEntry]
  exact OwnedG2Present.fineL_headIn_odd _ (Or.inl rfl)

theorem portLabel_ne_resetEntry : DRPString.portLabel ≠ Q6StructuralWorkingReset.resetEntry := by
  rw [← spell_portLabel, ← spell_resetEntry]
  intro h
  cases OwnedSpellInj.labelSpell_injective h

/-- A launch label `lo[o,o:kQ6SER.<s>,3]` on a non-station component: impossible for `s ≠ head`. -/
theorem lo_not_cls3 (s : State) (hs : s ≠ .head) (h : Cls3 (labelSpell (.north (.lo true s 3)))) :
    False := by
  rcases h with h | h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · exact not_headIn_of_off h (headIn_lo s)
  · rw [← spell_portLabel] at h
    cases OwnedSpellInj.labelSpell_injective h
    exact hs rfl

theorem lo_not_clsW (s : State) (h : ClsW (labelSpell (.north (.lo true s 3)))) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · rw [← spell_resetEntry] at h
    cases OwnedSpellInj.labelSpell_injective h

theorem lo_not_clsS (s : State) (h : ClsS (labelSpell (.north (.lo true s 3)))) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h (headIn_lo s)
  · exact not_headIn_of_off h (headIn_lo s)

theorem reset_not_cls3 (h : Cls3 Q6StructuralWorkingReset.resetEntry) : False := by
  rcases h with h | h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry
  · exact portLabel_ne_resetEntry h.symm

theorem reset_not_clsS (h : ClsS Q6StructuralWorkingReset.resetEntry) : False := by
  rcases h with h | h
  · exact not_headIn_of_stem h headIn_resetEntry
  · exact not_headIn_of_off h headIn_resetEntry

/-- **The receivers of the fork's launch label are the next LU** (non-final station). -/
theorem inc_zp (t : State × Bool × List Bool) :
    incomingTiles Sz (fkS t) zp = {luTile (nextState t.1 t.2.1)} := by
  have hne : (step t.1 t.2.1).2 ≠ .head := OwnedFrame.step_ne_head _ _
  ext x
  rw [mem_inc, fkS_zp, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxe, -⟩
    change x zm = some _ at hxe
    rw [Z10BStructural.mem_base_stock] at hx
    rcases hx with hseed | hdrop | hcore
    · exact (lo_not_cls3 _ hne (seed_cls x hseed _ _ hxe)).elim
    · exact (lo_not_cls3 _ hne (drop_cls x hdrop _ _ hxe)).elim
    · rw [Z10BStructuralCore.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · have hf : x ∈ Tile.Section4.Round3.Q6StructuralOddFamily.stringFamily.fibre zm
            (some (labelSpell (.north (.lo true (step t.1 t.2.1).2 3)))) :=
          Family.mem_fibre.mpr ⟨hodd, hxe⟩
        rw [Tile.Section4.Round3.Q6StructuralStringLo3.string_lo3_fibre _ false,
          Finset.mem_singleton] at hf
        exact hf
      · exact (lo_not_clsW _ (reset_cls x hreset _ _ hxe)).elim
      · exact (lo_not_cls3 _ hne (return_cls x hret _ _ hxe)).elim
      · exact (lo_not_clsS _ (seal_cls x hseal _ _ hxe)).elim
      · exact (lo_not_clsS _ (Or.inr (Q6eTypedProbe.station_off x hps _ _ hxe))).elim
      · exact (lo_not_clsS _ (Or.inr (Q6eTypedProbe.reset_off x hpr _ _ hxe))).elim
  · rintro rfl
    refine ⟨spell_mem_Sz (lu_mem_gen _), ?_, rfl⟩
    exact lu_zm _

/-- **The receivers of the final fork's reset label are the working-reset head.** -/
theorem inc_yp (t : State × Bool × List Bool) (hdone : (step t.1 t.2.1).2 = .done) :
    incomingTiles Sz (fkS t) yp = {Q6StructuralWorkingReset.headTile} := by
  have hlab : fkS t yp = some Q6StructuralWorkingReset.resetEntry := by
    rw [fkS_yp, hdone, ← spell_resetEntry]
    rfl
  ext x
  rw [mem_inc, hlab, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxe, -⟩
    change x ym = some _ at hxe
    rw [Z10BStructural.mem_base_stock] at hx
    rcases hx with hseed | hdrop | hcore
    · exact (reset_not_cls3 (seed_cls x hseed _ _ hxe)).elim
    · exact (reset_not_cls3 (drop_cls x hdrop _ _ hxe)).elim
    · rw [Z10BStructuralCore.mem_core_stock] at hcore
      rcases hcore with hodd | hreset | hret | hseal | hps | hpr
      · exfalso
        obtain ⟨s', b', q, a, ha, rfl⟩ :=
          (Tile.Section4.Round3.Q6StructuralOddFamily.mem_stringFamily_stock_iff _).mp hodd
        rw [← spell_resetEntry] at hxe
        obtain ⟨l, hl, hls⟩ := Option.map_eq_some_iff.mp hxe
        have hl' : l = .resetStart true .complete :=
          OwnedSpellInj.labelSpell_injective hls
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
      · have hf : x ∈ Q6StructuralWorkingReset.family.fibre Q6StructuralReturn.ym
            (some Q6StructuralWorkingReset.resetEntry) :=
          Family.mem_fibre.mpr ⟨hreset, hxe⟩
        rw [Q6StructuralWorkingReset.entry_fibre, Finset.mem_singleton] at hf
        exact hf
      · exact (reset_not_cls3 (return_cls x hret _ _ hxe)).elim
      · exact (reset_not_clsS (seal_cls x hseal _ _ hxe)).elim
      · exact (reset_not_clsS (Or.inr (Q6eTypedProbe.station_off x hps _ _ hxe))).elim
      · exact (reset_not_clsS (Or.inr (Q6eTypedProbe.reset_off x hpr _ _ hxe))).elim
  · rintro rfl
    refine ⟨?_, Q6StructuralWorkingReset.head_receives, rfl⟩
    rw [Z10BStructural.mem_base_stock, Z10BStructuralCore.mem_core_stock]
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have h := Finset.mem_singleton_self Q6StructuralWorkingReset.headTile
    rw [← Q6StructuralWorkingReset.entry_fibre] at h
    exact (Family.mem_fibre.mp h).1

/-! ## 6. The exit step -/

/-! ## 7. `G2Source` closed; G2's forcedness on the repoint alone -/



end
end Tile.Section4.Round3.OwnedSourceClosed

#print axioms Tile.Section4.Round3.OwnedSourceClosed.inc_zp
#print axioms Tile.Section4.Round3.OwnedSourceClosed.inc_yp