/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6WorkingResetContact
import Tile.Section4.Round3.PeriodicReturnFibres
import Tile.Section4.Round3.PeriodicReturnEvenExclusion
import Tile.Section4.Round3.SealDirectReturnFibres
import Tile.Section4.Round3.ResetReturnSealToQ0
import Tile.Section4.Round3.RepairFamilyIdentity

/-!
# Whole-U* outgoing contacts of every odd periodic-return role

The last working-reset head tile hands the direct-return head seam to the periodic return
(`R5StarQ6WorkingResetContact.positive_contact`, third alternative).  This module proves the
outgoing law of the whole periodic return (`Q6StructuralReturn.family`: 35 entrance cells, the
fork, 35 middle cells, 36 terminal cells), in every installed frame `turn`:

* `positive_contact`: **every positive contact of the framed role `tile turn (faces r)` with
  ANY tile of the actual repaired stock U* is on the role's designated input face
  `turnJ turn (roleIn r)`, or with a framed periodic-return role whose designated input is the
  opposite face (`ReturnChild`), or (last terminal cell, `xm` output) with the framed seal cap
  `Q6StructuralSealLN.faces (.cap capZero)` on its `xp` input.**

U5 step: `R5StarChainPlatform.platform_core`, then the Z10B core fibre at a periodic-return
label (`core_return_recv`: odd stations, working reset, seal and PROBE excluded by literal
prefixes, frames separated by closed labels) and at the direct-return exit (`core_exit_recv`:
only the seal cap, `SealDirectReturn.mem_frozen_direct_fibre_iff`).  N is excluded by the
DELAY query separation.  Each output fibre is one of the earlier draft's source fibres
(`PeriodicReturnFibres`).  The roles are also in U5 and U*.

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5StarQ6PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6StructuralReturn
open OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open DelayDepositRepairStock
open Tile.Section4.U4.SourceLabelGrammar (Closed)
open Tile.Section4.Round3.P5TChainPrivateClass (ChainCls)
open Tile.Section4.Round3.R5StarQ6WorkingResetContact (frozen_closed_fibre N_no_head
  frozen_not_E return_closed)
open Tile.Section4.U4.OddStationPrivateExclusion (QueryHead framed_prefix_ne)
open Q6StructuralWorkingReset (returnExit)

attribute [local irreducible] Inventory.stock Family.stock
  starInventory E N DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths
  DelayDepositRepairLabels.M P5SeamRepair.r5InventorySeam

/-! ## 0. The framed roles and their installation -/

/-- The framed periodic-return role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  FrozenFrames.tile turn (faces r)

theorem faces_mem_base (r : Role) : faces r ∈ Z10BStructural.base.stock := by
  rw [Z10BStructural.mem_base_stock]
  right; right
  rw [Z10BStructuralCore.coreFamily]
  simp only [Family.stock_union, Finset.mem_union]
  right; right; left
  have h : faces r ∈ recipe.family.stock := by
    rw [Q6StructuralIndex.Recipe.family_stock]
    exact (mem_stock_iff _).mpr ⟨r, rfl⟩
  exact h

private theorem mem_of_family (I : Tile.Section4.U4.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Section4.U4.Inventory.mem_stock.mpr ⟨f, h⟩

/-- **Every framed periodic-return role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ P5SeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((FrozenFrames.family turn Z10BStructural.base).map
      P5SeamRepair.seamRepairAll).stock := by
    rw [Family.stock_map]
    refine Finset.mem_image.mpr ⟨FrozenFrames.tile turn (faces r), ?_,
      RepairFamilyIdentity.odd_return_frozen_fixed turn r⟩
    rw [FrozenFrames.stock_family]
    exact Finset.mem_image_of_mem _ (faces_mem_base r)
  unfold P5SeamRepair.r5InventorySeam
  exact mem_of_family (P5SeamRepair.mapInventory P5SeamRepair.seamRepairAll
    R5Inventory.r5Inventory) (R5Inventory.Fam.z10b turn) _ h

/-- **Every framed periodic-return role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ starInventory.stock := by
  refine old_mem_star _ (frame_mem_U5 turn r) (frozen_not_E (faces r) ?_ turn)
  intro d l h
  change (typedFaces r d).map spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact DelayDepositQ6Foreign.return_port_head p

/-! ## 1. Internal ports and their CHAIN head -/

/-- The ports inside the periodic-return namespace (all but the two direct-return seams). -/
def Internal : Port → Prop
  | .fromHead | .toQ0 => False
  | _ => True

theorem internal_query (p : Port) (hp : Internal p) :
    ∃ tail, spell p = QueryHead.periodicReturn.text ++ tail := by
  cases p with
  | entrance n =>
    refine ⟨"entrance" ++ "," ++ toString n ++ "]", ?_⟩
    change "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ "," ++ toString n ++ "]" =
      "c43-r1-Q6SER-periodic-return[" ++ ("entrance" ++ "," ++ toString n ++ "]")
    simp only [String.append_assoc]
  | middle n =>
    refine ⟨"middle" ++ "," ++ toString n ++ "]", ?_⟩
    change "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ "," ++ toString n ++ "]" =
      "c43-r1-Q6SER-periodic-return[" ++ ("middle" ++ "," ++ toString n ++ "]")
    simp only [String.append_assoc]
  | terminal n =>
    refine ⟨"terminal" ++ "," ++ toString n ++ "]", ?_⟩
    change "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ "," ++ toString n ++ "]" =
      "c43-r1-Q6SER-periodic-return[" ++ ("terminal" ++ "," ++ toString n ++ "]")
    simp only [String.append_assoc]
  | forkIn => exact ⟨"fork-in]", by decide⟩
  | continuePort => exact ⟨"continue]", by decide⟩
  | stopPort => exact ⟨"stop]", by decide⟩
  | fromHead | toQ0 => exact hp.elim

theorem internal_chain (p : Port) (hp : Internal p) : ChainCls (spell p) := by
  obtain ⟨tail, ht⟩ := internal_query p hp
  rw [ht]
  exact P5TOwnStrings.HeadIn.append (P5TOwnStrings.headIn_of_any (by decide)) tail

/-! ## 2. Core receivers of a periodic-return label -/

private theorem frozen_union_fibre (F G : Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (FrozenFrames.family j (F.union G)).fibre d port =
      (FrozenFrames.family j F).fibre d port ∪
        (FrozenFrames.family j G).fibre d port := by
  simp only [Family.fibre, FrozenFrames.stock_family, Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) :
    (∃ m, l = Q6StructuralWorkingReset.namespaceReset m) ∨
      l = Q6StructuralWorkingReset.resetEntry ∨ l = Q6StructuralWorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases R5StarQ6WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases R5StarQ6WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

/-- A framed working-reset label is never a framed periodic-return label. -/
theorem wr_ne_periodic (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) (j k : Fin 4) (tail : String) :
    FrozenFrames.label j l ≠ FrozenFrames.label k (QueryHead.periodicReturn.text ++ tail) := by
  rcases wr_label_cases r e l h with ⟨m, rfl⟩ | rfl | rfl
  · rw [show Q6StructuralWorkingReset.namespaceReset m =
      "c43-r1-Q6SER-working-reset[" ++ (m ++ "]") from String.append_assoc]
    exact framed_prefix_ne _ _ _ _ j k 13 (by decide) (by decide) (by decide)
  · simpa only [String.append_empty] using
      framed_prefix_ne Q6StructuralWorkingReset.resetEntry QueryHead.periodicReturn.text
        "" tail j k 7 (by decide) (by decide) (by decide)
  · simpa only [String.append_empty] using
      framed_prefix_ne Q6StructuralWorkingReset.returnEntry QueryHead.periodicReturn.text
        "" tail j k 13 (by decide) (by decide) (by decide)

/-- A framed seal label is never a framed periodic-return label. -/
theorem seal_ne_periodic (p : Q6StructuralSealLN.Port) (j k : Fin 4) (tail : String) :
    FrozenFrames.label j (Q6StructuralSealLN.spell p) ≠
      FrozenFrames.label k (QueryHead.periodicReturn.text ++ tail) := by
  have hs : ∀ a, Q6StructuralSealLN.oddNamespace a = "c43-r1-Q6SEAL-odd[" ++ (a ++ "]") :=
    fun _ => String.append_assoc
  cases p with
  | edge ph i =>
      rw [show Q6StructuralSealLN.spell (.edge ph i) = _ from hs _]
      exact framed_prefix_ne _ _ _ _ j k 11 (by decide) (by decide) (by decide)
  | forkIn =>
      rw [show Q6StructuralSealLN.spell .forkIn = _ from hs _]
      exact framed_prefix_ne _ _ _ _ j k 11 (by decide) (by decide) (by decide)
  | continuePort =>
      rw [show Q6StructuralSealLN.spell .continuePort = _ from hs _]
      exact framed_prefix_ne _ _ _ _ j k 11 (by decide) (by decide) (by decide)
  | stopPort =>
      rw [show Q6StructuralSealLN.spell .stopPort = _ from hs _]
      exact framed_prefix_ne _ _ _ _ j k 11 (by decide) (by decide) (by decide)
  | originalReset =>
      simpa only [String.append_empty] using
        framed_prefix_ne (Q6StructuralSealLN.spell .originalReset)
          QueryHead.periodicReturn.text "" tail j k 7 (by decide) (by decide) (by decide)
  | directReturn =>
      simpa only [String.append_empty] using
        framed_prefix_ne (Q6StructuralSealLN.spell .directReturn)
          QueryHead.periodicReturn.text "" tail j k 13 (by decide) (by decide) (by decide)
  | launch =>
      change FrozenFrames.label j
        (Q6StructuralProbeReader.labelSpell (.north (.lo false .head 3))) ≠ _
      rw [QueryHead.text_eq_qprefix, String.append_assoc]
      exact ProbePrivateExclusion.labelSpell_ne_q _ j k _

/-- The periodic-return namespace inside a frozen frame of the Z10B core: only the periodic
return presents it, in the query frame. -/
theorem core_return_recv {j k : Fin 4} {D : Direction 3} {tail : String}
    {x : PhysicalTile 3 String}
    (hc : Closed (QueryHead.periodicReturn.text ++ tail))
    (hx : x ∈ (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre D
      (some (FrozenFrames.label k (QueryHead.periodicReturn.text ++ tail)))) :
    ∃ u ∈ family.fibre ((turnJ k).symm D) (some (QueryHead.periodicReturn.text ++ tail)),
      x = FrozenFrames.tile k u := by
  unfold Z10BStructuralCore.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [OddStationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · exfalso
    obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hx
    rw [FrozenFrames.stock_family] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [FrozenFrames.tile_apply] at hd
    obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨r, rfl, _⟩ := (Q6StructuralWorkingReset.mem_fibre_iff _ m u).mp
      (Family.mem_fibre.mpr ⟨hu, hm⟩)
    exact wr_ne_periodic r _ m hm j k tail hml
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre return_closed hc hx
    exact ⟨u, hu, rfl⟩
  · exfalso
    obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hx
    rw [FrozenFrames.stock_family] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff u).mp hu
    change ((Q6StructuralSealLN.typedFaces r _).map Q6StructuralSealLN.spell).map
      (FrozenFrames.label j) = _ at hd
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
    subst a
    exact seal_ne_periodic p j k tail he
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      ProbePrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [QueryHead.text_eq_qprefix, String.append_assoc,
      ProbePrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- The seal cap receiving the direct-return exit. -/
abbrev capTile : PhysicalTile 3 String :=
  Q6StructuralSealLN.faces (.cap SealDirectReturn.capZero)

/-- The direct-return exit inside a frozen frame of the Z10B core, received on the turned
`xp` face: only the seal cap, in the query frame. -/
theorem core_exit_recv {j k : Fin 4} {x : PhysicalTile 3 String}
    (hx : x ∈ (FrozenFrames.family j Z10BStructuralCore.coreFamily).fibre (turnJ k xp)
      (some (FrozenFrames.label k returnExit))) :
    x = FrozenFrames.tile k capTile := by
  have hq : returnExit = QueryHead.directReturn.text ++ "to-q0]" := rfl
  have hQ : returnExit = "c43-r1-Q" ++ "6SER-direct-return[to-q0]" := rfl
  unfold Z10BStructuralCore.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [hq, OddStationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, _⟩ := frozen_closed_fibre R5StarQ6WorkingResetContact.family_closed
      (R5StarQ6WorkingResetContact.closed_lit (by decide)) hx
    rw [SealDirectReturn.reset_exit_fibre_empty] at hu
    exact absurd hu (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, _⟩ := frozen_closed_fibre return_closed
      (R5StarQ6WorkingResetContact.closed_lit (by decide)) hx
    rw [Equiv.symm_apply_apply, show returnExit = spell .toQ0 from rfl,
      PeriodicReturnFibres.family_fibre_eq,
      PeriodicReturnFibres.toQ0_forward_stock_empty] at hu
    exact absurd hu (Finset.notMem_empty _)
  · obtain ⟨rfl, _, rfl⟩ := (SealDirectReturn.mem_frozen_direct_fibre_iff j k _ x).mp hx
    rfl
  · rw [hQ, ProbePrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [hQ, ProbePrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-! ## 3. Whole-U* receivers of the outputs -/

theorem frame_face (turn : Fin 4) (r : Role) (d : Direction 3) (p : Port)
    (h : typedFaces r d = some p) :
    frameRole turn r (turnJ turn d) = some (FrozenFrames.label turn (spell p)) := by
  rw [frameRole, tile_face]
  change ((typedFaces r d).map spell).map _ = _
  rw [h]; rfl

/-- Every U* receiver of a framed internal periodic-return output is the frame image of a
periodic-return source receiver on the opposite face. -/
theorem star_return_recv (turn : Fin 4) (r : Role) (d : Direction 3) (p : Port)
    (hp : Internal p) (hface : typedFaces r d = some p) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (FrozenFrames.label turn (spell p))) :
    ∃ u ∈ family.fibre d.opposite (some (spell p)), x = FrozenFrames.tile turn u := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := R5StarChainPlatform.platform_core turn _ (internal_chain p hp) _ x
      hold hf
    obtain ⟨tail, ht⟩ := internal_query p hp
    rw [ht] at hj
    have hc : Closed (QueryHead.periodicReturn.text ++ tail) :=
      ht ▸ PeriodicReturnFibres.spell_closed p
    obtain ⟨u, hu, rfl⟩ := core_return_recv hc hj
    refine ⟨u, ?_, rfl⟩
    rwa [← ht, ← turnJ_opp, Equiv.symm_apply_apply] at hu
  · exfalso
    exact N_no_head (DelayDepositQ6Foreign.return_port_head p) turn _ (frame_mem_U5 turn r) _
      (frame_face turn r d p hface) x hnew _ hf

/-- The last terminal cell. -/
abbrev terminalLast : Role := .terminal ⟨35, by decide⟩

theorem terminalLast_face : typedFaces terminalLast xm = some .toQ0 := by decide

/-- Every U* receiver of the framed direct-return exit is the framed seal cap. -/
theorem star_exit_recv (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn xm).opposite = some (FrozenFrames.label turn returnExit)) :
    x = FrozenFrames.tile turn capTile := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := R5StarChainPlatform.platform_core turn returnExit
      (P5TOwnStrings.headIn_of_any (by decide)) _ x hold hf
    rw [← turnJ_opp, show xm.opposite = xp from rfl] at hj
    exact core_exit_recv hj
  · exfalso
    exact N_no_head (DelayDepositQ6Foreign.return_port_head .toQ0) turn _
      (frame_mem_U5 turn terminalLast) _ (frame_face turn terminalLast xm .toQ0 terminalLast_face)
      x hnew _ hf

/-! ## 4. Role geometry -/

def entIn (i : Fin 35) : Direction 3 :=
  if i.val = 0 then zp else if i.val = 32 then xm else if i.val = 33 then ym else
  if i.val = 34 then xm else xm

def entOut (i : Fin 35) : Direction 3 :=
  if i.val = 0 then xp else if i.val = 32 then yp else if i.val = 33 then xp else
  if i.val = 34 then zp else xp

def midIn (i : Fin 35) : Direction 3 :=
  if i.val = 0 then yp else if i.val = 1 then zp else if i.val = 32 then xm else
  if i.val = 33 then ym else if i.val = 34 then xm else xm

def midOut (i : Fin 35) : Direction 3 :=
  if i.val = 0 then zm else if i.val = 1 then xp else if i.val = 32 then yp else
  if i.val = 33 then xp else if i.val = 34 then zp else xp

def termIn (i : Fin 36) : Direction 3 :=
  if i.val = 0 then xp else if i.val = 1 then ym else if i.val = 2 then zp else
  if i.val = 3 then xm else if i.val = 4 then xm else if i.val = 22 then yp else
  if i.val < 22 then yp else if i.val = 34 then zp else if i.val = 35 then xp else zp

def termOut (i : Fin 36) : Direction 3 :=
  if i.val = 0 then yp else if i.val = 1 then zm else if i.val = 2 then xp else
  if i.val = 3 then xp else if i.val = 4 then ym else if i.val = 22 then zm else
  if i.val < 22 then ym else if i.val = 34 then xm else if i.val = 35 then xm else zm

theorem entrance_eq (i : Fin 35) : entranceTile i =
    tile2 (entIn i) (if i.val = 0 then .fromHead else .entrance i.val) (entOut i)
      (if i.val = 34 then .forkIn else .entrance (i.val + 1)) := by
  unfold entranceTile entIn entOut
  split_ifs <;> rfl

theorem middle_eq (i : Fin 35) : middleTile i =
    tile2 (midIn i) (if i.val = 0 then .continuePort else .middle i.val) (midOut i)
      (if i.val = 34 then .forkIn else .middle (i.val + 1)) := by
  unfold middleTile midIn midOut
  split_ifs <;> rfl

theorem terminal_eq (i : Fin 36) : terminalTile i =
    tile2 (termIn i) (if i.val = 0 then .stopPort else .terminal i.val) (termOut i)
      (if i.val = 35 then .toQ0 else .terminal (i.val + 1)) := by
  unfold terminalTile termIn termOut
  split_ifs <;> first | rfl | (exfalso; omega)

theorem tile2_some {a b d : Direction 3} {ga gb q : Port} (h : tile2 a ga b gb d = some q) :
    (d = a ∧ q = ga) ∨ (d = b ∧ q = gb) := by
  unfold tile2 at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem fork_some {d : Direction 3} {q : Port} (h : forkTile d = some q) :
    (d = zm ∧ q = .forkIn) ∨ (d = ym ∧ q = .continuePort) ∨ (d = xm ∧ q = .stopPort) := by
  unfold forkTile at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)

theorem ent_succ (i : Fin 34) :
    (entOut ⟨i.val, by omega⟩).opposite = entranceNextInDir i ∧
      entIn ⟨i.val + 1, by omega⟩ = entranceNextInDir i := by
  revert i
  decide +kernel

theorem mid_succ (i : Fin 34) :
    (midOut ⟨i.val, by omega⟩).opposite = middleNextInDir i ∧
      midIn ⟨i.val + 1, by omega⟩ = middleNextInDir i := by
  revert i
  decide +kernel

theorem term_succ (i : Fin 35) :
    (termOut ⟨i.val, by omega⟩).opposite = terminalNextInDir i ∧
      termIn ⟨i.val + 1, by omega⟩ = terminalNextInDir i := by
  revert i
  decide +kernel

/-- The designated input face of a periodic-return role. -/
def roleIn : Role → Direction 3
  | .entrance i => entIn i
  | .fork => zm
  | .middle i => midIn i
  | .terminal i => termIn i

/-- A framed periodic-return role with its designated input direction. -/
def ReturnChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : Role, x = frameRole turn r ∧ turnJ turn (roleIn r) = d

theorem child_of (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String) (d : Direction 3)
    (hx : x = frameRole turn r) (hd : roleIn r = d.opposite) :
    ReturnChild turn x (turnJ turn d).opposite :=
  ⟨r, hx, by rw [hd, turnJ_opp]⟩

/-! ## 5. The family law -/

/-- The output of a serial cell at the fork merge. -/
theorem fork_child (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String)
    (hface : typedFaces r zp = some .forkIn) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn zp).opposite = some (FrozenFrames.label turn (spell .forkIn))) :
    ReturnChild turn x (turnJ turn zp).opposite := by
  obtain ⟨u, hu, rfl⟩ := star_return_recv turn r zp .forkIn trivial hface x hx hf
  rw [show zp.opposite = zm from rfl, PeriodicReturnFibres.family_fibre_eq,
    PeriodicReturnFibres.fork_stock_fibre, Finset.mem_singleton] at hu
  exact child_of turn .fork _ zp (by rw [hu]; rfl) rfl

/-- **Whole-U* outgoing law of every odd periodic-return role.** Every positive contact of a
framed periodic-return role with a tile of the actual U* stock is on its designated input face,
or with a framed periodic-return role whose designated input is the opposite face, or (last
terminal cell, `xm` output) with the framed seal cap on its `xp` input. -/
theorem positive_contact (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ ReturnChild turn x e.opposite ∨
      (x = FrozenFrames.tile turn capTile ∧ e.opposite = turnJ turn xp) := by
  obtain ⟨g, hu, hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  change (typedFaces r d).map spell = some l at hl
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hf : x (turnJ turn d).opposite = some (FrozenFrames.label turn (spell q)) := hv
  cases r with
  | entrance i =>
    have hq' := hq
    change entranceTile i d = some q at hq'
    rw [entrance_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst hi
        exact fork_child turn (.entrance ⟨34, by decide⟩) x rfl hx hf
      · rw [if_neg h34] at hq hf
        have hi : i.val < 34 := by omega
        obtain ⟨hopp, hin⟩ := ent_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.entrance i) _ (.entrance (i.val + 1)) trivial hq x hx hf
        rw [hopp, PeriodicReturnFibres.family_entrance_fibre ⟨i.val, hi⟩,
          Finset.mem_singleton] at hu'
        exact child_of turn (.entrance ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)
  | fork =>
    rcases fork_some hq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      obtain ⟨u, hu', rfl⟩ := star_return_recv turn .fork ym .continuePort trivial hq x hx hf
      rw [show ym.opposite = yp from rfl, PeriodicReturnFibres.family_fibre_eq,
        PeriodicReturnFibres.continue_stock_fibre, Finset.mem_singleton] at hu'
      exact child_of turn (.middle ⟨0, by decide⟩) _ ym (by rw [hu']; rfl) rfl
    · right; left
      obtain ⟨u, hu', rfl⟩ := star_return_recv turn .fork xm .stopPort trivial hq x hx hf
      rw [show xm.opposite = xp from rfl, PeriodicReturnFibres.family_fibre_eq,
        PeriodicReturnFibres.stop_stock_fibre, Finset.mem_singleton] at hu'
      exact child_of turn (.terminal ⟨0, by decide⟩) _ xm (by rw [hu']; rfl) rfl
  | middle i =>
    have hq' := hq
    change middleTile i d = some q at hq'
    rw [middle_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst hi
        exact fork_child turn (.middle ⟨34, by decide⟩) x rfl hx hf
      · rw [if_neg h34] at hq hf
        have hi : i.val < 34 := by omega
        obtain ⟨hopp, hin⟩ := mid_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.middle i) _ (.middle (i.val + 1)) trivial hq x hx hf
        rw [hopp, PeriodicReturnFibres.family_fibre_eq,
          PeriodicReturnFibres.middle_stock_fibre ⟨i.val, hi⟩, Finset.mem_singleton] at hu'
        exact child_of turn (.middle ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)
  | terminal i =>
    have hq' := hq
    change terminalTile i d = some q at hq'
    rw [terminal_eq] at hq'
    rcases tile2_some hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst hi
        right; right
        exact ⟨star_exit_recv turn x hx hf, by rw [← turnJ_opp]; rfl⟩
      · right; left
        rw [if_neg h35] at hq hf
        have hi : i.val < 35 := by omega
        obtain ⟨hopp, hin⟩ := term_succ ⟨i.val, hi⟩
        obtain ⟨u, hu', rfl⟩ := star_return_recv turn (.terminal i) _ (.terminal (i.val + 1)) trivial hq x hx hf
        rw [hopp, PeriodicReturnFibres.family_fibre_eq,
          PeriodicReturnFibres.terminal_stock_fibre ⟨i.val, hi⟩, Finset.mem_singleton] at hu'
        exact child_of turn (.terminal ⟨i.val + 1, by omega⟩) _ _ (by rw [hu']; rfl)
          (by rw [← hopp] at hin; exact hin)

end Tile.Section4.Round3.R5StarQ6PeriodicReturnContact

#print axioms Tile.Section4.Round3.R5StarQ6PeriodicReturnContact.positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6PeriodicReturnContact.frame_mem_star
