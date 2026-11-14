/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TOwnForeign
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.Round3.R5StarOrientationSelectFibre
import Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre
import Tile.Section4.Round3.R5StarLftCopyGrammar
import Tile.Section4.Round3.R5StarFStationCodebook
import Tile.Section4.Round3.R5StarCbpFupFace
import Tile.Section4.Round3.R5FLaunchFree
import Tile.Section4.Round3.R5StarDispatchReturnRegistration
import Tile.Section4.Round3.R5StarOutReturnRegistration
import Tile.Section4.Round3.R5StarLiftCopyHandoffSeams
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarTowerOutputs

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace Tile.Section4.U4 in
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] Tile.Section4.Round3.R5StarConstruction.simulator
  Tile.Section4.Round3.R5StarConstruction.codeData
attribute [local irreducible] Tile.Section4.Round3.R5Lift1J.stockG

/-!
Original terminal BTERM to first whole LIFT1 registration.
Source derivation: the source analysis, pinned to e3b4a84f2752e1d481d92dd719c1c03cffca9819.
The complete raw BTERM parent consumer also reuses the checked nonterminal
return producer. Actual handed word, frame, source trace and birth refs
are retained; the launch inverse returns the full original LU tile.
-/

namespace Tile.Section4.Round3.R5StarBtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4 Tile.Section4.U4.R5Inventory
open OwnedCore OwnedFamHeads OwnedFamGroupA OwnedFamGroupB
open OwnedFamRet
open P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)
open DelayDepositRepairStock

abbrev BtermHeads : List String :=
  [FamilySelectKeyedRouteStructural.launchSpell 0 true .bterm,
   FamilySelectKeyedRouteStructural.launchSpell 0 false .bterm]

def launchLabel (side : Fin 4) (odd : Bool) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex side)
    (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)

theorem launch_head (side : Fin 4) (odd : Bool) :
    HeadIn BtermHeads (launchLabel side odd) := by
  change HeadIn BtermHeads
    (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm ++
      FrozenFrames.suffix (CBPElbow.cbpFrameIndex side))
  apply HeadIn.append
  apply HeadIn.of_stemIn
  apply StemIn.lit
  fin_cases side <;> cases odd <;> decide

def BStem (l : String) : Prop :=
  ∃ p rest, Sep p BtermHeads ∧ l = p ++ rest

theorem BStem.lit {l : String} (h : Sep l BtermHeads) : BStem l :=
  ⟨l, "", h, by simp⟩

theorem BStem.append {l : String} (h : BStem l) (x : String) :
    BStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc⟩

theorem BStem.outside {l : String} (h : BStem l) :
    ¬ HeadIn BtermHeads l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

macro "bterm_lift_stem_tac" : tactic =>
  `(tactic| repeat
    (first | exact BStem.lit (by decide) | apply BStem.append))

abbrev FaceB (F : Family String) : Prop :=
  F.FaceLabelsIn (fun _ l => BStem l)

theorem faceB_union {F G : Family String} (hF : FaceB F) (hG : FaceB G) :
    FaceB (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceB_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String),
      t e = some l → BStem l) : FaceB F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

theorem free_of_fli {Ns : String → Prop} {F : Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ Ns l)) : Free Ns F := by
  intro t ht e l hl
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i e l hl

namespace BtermZ10B

theorem leg_t (l : LegStructuralSource.Label) :
    BStem (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    simp only [LegStructuralSource.spell] <;> bterm_lift_stem_tac

theorem root_t : BStem Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  bterm_lift_stem_tac

theorem seed_t : FaceB Z10BStructuralSeed.family := by
  apply faceB_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role)
      (h : LegStructuralSource.tile r e = some l) : BStem l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_t m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ :=
      (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

section Drop

open Q6StructuralDropSource

theorem prefix_t (g : String) :
    BStem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · bterm_lift_stem_tac
  · bterm_lift_stem_tac

theorem bridge_t (g : String) (k : Nat) :
    BStem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  bterm_lift_stem_tac

theorem oldLaunch_t : BStem (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact BStem.lit (by decide)

/-- The Q6SER key separates from both original LFT1.H headers. -/
theorem portLabel_t : BStem DRPString.portLabel := by
  simp only [DRPString.portLabel]
  exact BStem.lit (by decide)

theorem private_prefix_t (g : String) :
    BStem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  bterm_lift_stem_tac

theorem old_t : FaceB Z10BStructuralDrop.oldFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceB Z10BStructuralDrop.privateFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceB Z10BStructuralDrop.family :=
  faceB_union old_t private_t

end Drop

open R5FamilyAlphabetPresenter.Z10BT
  (q6_sourceName_pre probe_sourceName_pre)

/-- The lo case separates at Q6SER.; other ports separate at their tag. -/
theorem q6_north_t (g : Q6StructuralReader.NorthPort) :
    BStem (Q6StructuralSpelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := q6_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralSpelling.northPortSpell,
        Q6StructuralSpelling.northBase, Q6StructuralSpelling.stateSpell,
        Q6StructuralSpelling.paritySpell];
       try simp only [hr, Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc]) <;> bterm_lift_stem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.northPortSpell,
      Q6StructuralSpelling.northBase];
     try simp only [← String.append_assoc])
    bterm_lift_stem_tac

theorem probe_north_t (g : Q6StructuralProbeReader.NorthPort) :
    BStem (Q6StructuralProbeReader.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        Q6StructuralProbeReader.stateSpell,
        Q6StructuralProbeReader.paritySpell];
       try simp only [hr, Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc]) <;> bterm_lift_stem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.northPortSpell,
      Q6StructuralProbeReader.northBase];
     try simp only [← String.append_assoc])
    bterm_lift_stem_tac

theorem q6_label_t (l : Q6StructuralReader.Label) :
    BStem (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_t port
  | downDown l =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    bterm_lift_stem_tac
  | guide a b port =>
    cases port <;>
      (dsimp only [Q6StructuralSpelling.labelSpell,
        Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> bterm_lift_stem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    bterm_lift_stem_tac

theorem probe_label_t (l : Q6StructuralProbeReader.Label) :
    BStem (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;>
      (dsimp only [Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> bterm_lift_stem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    bterm_lift_stem_tac

theorem reset_namespace_t (l : String) :
    BStem (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  bterm_lift_stem_tac

theorem reset_first_t (a : Q6StructuralStitch.ResetPhase) :
    BStem (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.firstLabel,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> bterm_lift_stem_tac

theorem reset_final_t (a : Q6StructuralStitch.ResetPhase) :
    BStem (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.finalLabel,
      Q6StructuralWorkingReset.returnEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> bterm_lift_stem_tac

theorem reset_edge_t (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    BStem (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge,
    Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  bterm_lift_stem_tac

theorem reset_role_t (r : Q6StructuralWorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) : BStem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces,
      Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces,
        Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Q6StructuralReturn.Port) :
    BStem (Q6StructuralReturn.spell a) := by
  cases a <;>
    (dsimp only [Q6StructuralReturn.spell,
      Q6StructuralReturn.lab]; try simp only []) <;> bterm_lift_stem_tac

theorem probe_reset_port_t (a : Q6StructuralProbeResetLN.Port) :
    BStem (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ =>
    (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only [])
    bterm_lift_stem_tac

theorem seal_port_t (a : Q6StructuralSealLN.Port) :
    BStem (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ =>
    (dsimp only [Q6StructuralSealLN.spell,
      Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.returnExit]; try simp only [])
    bterm_lift_stem_tac

theorem core_t : FaceB Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map
      Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map
      Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Z10BStructuralProbe.repair
      (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase :
        ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m →
          BStem m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

theorem base_t : FaceB Z10BStructural.base :=
  faceB_union seed_t (faceB_union drop_t core_t)

end BtermZ10B

theorem z10b_free (j : Fin 4) :
    Free (HeadIn BtermHeads) (r5Inventory.family (.z10b j)) := by
  apply free_of_fli
  intro i e l h
  obtain ⟨a, ha, rfl⟩ :=
    R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hs : BStem a := by
    rcases ha with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact BtermZ10B.seed_t i _ a hi
    · exact BtermZ10B.drop_t i _ a hi
    · exact BtermZ10B.core_t i _ a hi
  exact (hs.append (FrozenFrames.suffix j)).outside

def Owner : Fam → Prop
  | .f _ | .cbp _ => True
  | _ => False

theorem foreign_free (fam : Fam) (hf : ¬ Owner fam) :
    Free (HeadIn BtermHeads) (r5Inventory.family fam) := by
  cases fam with
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide s j => exact free_of_stemGrammar (bgateSide_grammar s j) (by decide)
  | cbp s => exact (hf trivial).elim
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | f j => exact (hf trivial).elim
  | fan s => exact free_of_stemGrammar (fan_grammar s) (by decide)
  | fup s => exact free_of_stemGrammar (fup_grammar s) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j =>
    exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | q6e j =>
    apply free_of_fli
    intro i e l h
    change (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l at h
    obtain ⟨p, hp, rest, rfl⟩ := Q6ESourceLabels.family_stem j i e l h
    have hs : ∀ p ∈ Q6ESourceLabels.stemsC,
        Sep (String.ofList p) BtermHeads := by decide
    exact not_headIn_of_sep (hs p hp)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide s j => exact free_of_stemGrammar (retSide_grammar s j) (by decide)
  | seed => exact free_of_stemGrammar seed_grammar (by decide)
  | z10b j => exact z10b_free j

theorem head50_launch (side : Fin 4) (odd : Bool) :
    R5StarOrientationSelectKeyedFibre.renderKeyed
        side ⟨odd, .bterm, .head 50⟩ zp =
      some (launchLabel side odd) := by
  fin_cases side <;> rfl

theorem seamFork_zm (j : Fin 4) (p : Bool) :
    P5SeamRepair.seamFork j p zm = none := by
  fin_cases j <;> rfl

theorem star_mem_U0 (side : Fin 4) (odd : Bool)
    (t : PhysicalTile 3 String)
    (ht : t ∈ starInventory.stock)
    (hface : t zm = some (launchLabel side odd)) :
    t ∈ r5Inventory.stock := by
  let witness := R5StarOrientationSelectKeyedFibre.renderKeyed
    side ⟨odd, .bterm, .head 50⟩
  have hown : witness ∈ (FamilySelect.physicalFamily side).stock :=
    R5StarOrientationSelectKeyedFibre.keyed_owning side _
  have hn := R5StarOrientationSelectFibre.new_fibre_empty_of_cbp_owned
    side witness hown zp (launchLabel side odd)
      (head50_launch side odd) zm
  have hf : t ∈ starInventory.fibre zm (some (launchLabel side odd)) :=
    Inventory.mem_fibre.mpr ⟨ht, hface⟩
  rw [DelayDepositRepairFibres.star_fibre, hn, Finset.union_empty] at hf
  have hu5 : t ∈ P5SeamRepair.r5InventorySeam.stock :=
    (Inventory.mem_fibre.mp (Finset.mem_sdiff.mp hf).1).1
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp hu5 with
    ⟨hu0, _⟩ | ⟨j, p, _, rfl⟩
  · exact hu0
  · rw [seamFork_zm] at hface
    contradiction

theorem star_launch_owner (side : Fin 4) (odd : Bool)
    (t : PhysicalTile 3 String)
    (ht : t ∈ starInventory.stock)
    (hface : t zm = some (launchLabel side odd)) :
    ∃ fam : Fam,
      ((∃ j, fam = .f j) ∨ (∃ s, fam = .cbp s)) ∧
      t ∈ (r5Inventory.family fam).stock := by
  obtain ⟨fam, hfam⟩ := Inventory.mem_stock.mp
    (star_mem_U0 side odd t ht hface)
  have ho : Owner fam := by
    by_contra hn
    exact foreign_free fam hn t hfam zm _ hface (launch_head side odd)
  refine ⟨fam, ?_, hfam⟩
  cases fam <;> simp only [Owner] at ho
  all_goals first
    | contradiction
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, rfl⟩

end Tile.Section4.Round3.R5StarBtermLiftOwnership

namespace Tile.Section4.Round3.R5StarBtermLiftContact

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J
  (GLab LL Ent ents tag tag' relabel spellG spellC recvTile
    readerTileL allShapes mem_stockG_ctx)
open LiftLft1R5Control (initial)
open LiftLft1R5Spelling (northPortSpell)
open LiftCopyR5Family (identityState)
open R5StarLft1StationOrient (strTile strTile_eq)
open R5StarLftCopyGrammar
  (unpaint StationFace RecvCopy StationFace_canon StationFace_unpaint
    RouteFace RouteFace_shallow unpaint_route_nonlaunch unpaint_nextLaunch)

abbrev Parity := DelayStructuralControl.Parity

def initialLabel (p : Parity) : String :=
  northPortSpell (.lo p initial 3)

def initialLU (p : Parity) : PhysicalTile 3 String :=
  LiftLft1R5Reader.readerTile p initial false .lu

theorem initialLU_bit (p : Parity) (b : Bool) :
    LiftLft1R5Reader.readerTile p initial b .lu = initialLU p := rfl

theorem initialLabel_unpaint (p : Parity) :
    unpaint (initialLabel p) = initialLabel p := by
  change unpaint (spellC p initial false (.lo false 3)) =
    spellC p initial false (.lo false 3)
  exact R5StarLftCopyGrammar.OldSource.unpaint_station
    p initial false (.lo false 3)

theorem initialLabel_launch (side : Fin 4) (odd : Bool) :
    initialLabel (DelayStructuralControl.Parity.ofBool (!odd)) =
      FamilySelectKeyedRouteStructural.launchSpell side odd .bterm := by
  cases odd <;> rfl

theorem route_label_ne_initial
    (p q : Parity) (key : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (hl : R5SpellFaithful.Shallow l) :
    R5Lift1RouteJ.spellR q key l ≠ initialLabel p := by
  intro h
  have hn := R5StarLft1LabelDir.north_c7 (.lo p initial 3)
  have hb := R5StarLft1LabelDir.north_endsBr (.lo p initial 3)
  rcases R5StarLft1LabelDir.route_class q key l hl with
    hlast | ⟨hr, _⟩ | ⟨x, i, hx, _⟩
  · rw [h] at hlast
    exact R5StarTrvLabelDir.not_endsBr_notBr hb hlast
  · have hc := R5StarLft1LabelDir.rst_c7 q key
    rw [← hr, h] at hc
    exact absurd (R5StarTrvLabelDir.char7_eq hn hc) (by decide)
  · have hc := R5StarLft1LabelDir.shear_c7 x i
    rw [← hx, h] at hc
    exact absurd (R5StarTrvLabelDir.char7_eq hn hc) (by decide)

theorem identity_label_ne_initial (p q : Parity) :
    northPortSpell (.lo q identityState 3) ≠ initialLabel p := by
  intro h
  have he : GLab.rdr q identityState (.lo false 3) =
      GLab.rdr p initial (.lo false 3) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ rfl rfl h
  have hs : identityState = initial := (GLab.rdr.inj he).2.1
  have hv := congrArg Fin.val hs
  change (0 : Nat) = 3 at hv
  omega

theorem identity_tag_ne_initial
    (p q : Parity) (b : Bool) (l : LL) :
    tag q identityState b l ≠ GLab.rdr p initial (.lo false 3) := by
  have hs : identityState ≠ initial := by decide
  cases l <;> simp [tag, tag', LiftCopyR5Family.identity_step, hs]

theorem copy_station_label_ne_initial
    (p q : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (b : Bool) (gamma : GLab)
    (hg : StationFace q b gamma) :
    R5Lift1J.spellG2 j mu gamma ≠ initialLabel p := by
  intro h
  have hu := congrArg unpaint h
  rw [StationFace_unpaint j mu hg, initialLabel_unpaint] at hu
  have he : gamma = GLab.rdr p initial (.lo false 3) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ (StationFace_canon hg) rfl hu
  obtain ⟨en, hen, e, hface⟩ := hg
  change (en.t e).map (tag q identityState b) = some gamma at hface
  obtain ⟨l, _, htag⟩ := Option.map_eq_some_iff.mp hface
  exact identity_tag_ne_initial p q b l (htag.trans he)

theorem copy_route_label_ne_initial
    (p q : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (l : R5Lift1RouteJ.LR)
    (hl : RouteFace l) :
    R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase q j mu) l ≠
      initialLabel p := by
  intro h
  by_cases hlaunch : l = .launch
  · subst l
    have hu := congrArg unpaint h
    change unpaint (LiftCopyR5Family.nextLaunch q j mu) =
      unpaint (initialLabel p) at hu
    rw [unpaint_nextLaunch, initialLabel_unpaint] at hu
    exact identity_label_ne_initial p q.flip hu
  · have hu := congrArg unpaint h
    rw [unpaint_route_nonlaunch q j mu l
      (RouteFace_shallow hl) hlaunch
      (fun i he =>
        R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch i
          (he ▸ hl)), initialLabel_unpaint] at hu
    exact route_label_ne_initial p q .D l (RouteFace_shallow hl) hu

theorem not_recvCopy_initial (p : Parity) (d : Direction 3) :
    ¬ RecvCopy (initialLabel p) d := by
  rintro (⟨q, j, mu, b, gamma, hg, hs, _⟩ |
    ⟨q, j, mu, l, hl, hs, _⟩)
  · exact copy_station_label_ne_initial p q j mu b gamma hg hs
  · exact copy_route_label_ne_initial p q j mu l hl hs

theorem copy_no_initial_face
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.copyFamily.stock)
    (d : Direction 3) :
    t d ≠ some (initialLabel p) := by
  intro hf
  obtain ⟨i, hi, _⟩ := R5StarLftCopyGrammar.copyFamily_oriented t ht
  by_cases hd : d = i
  · subst d
    exact not_recvCopy_initial p i (hi.1 _ hf)
  · exact not_recvCopy_initial p d.opposite (hi.2 d _ hf hd)

theorem station_initial_receiver
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.shearedStationFamily.stock)
    (hf : t zm = some (initialLabel p)) :
    t = initialLU p := by
  obtain ⟨q, s, b, en, hen, rfl⟩ :=
    R5StarLft1StationOrient.mem_station_cases t ht
  rw [strTile_eq] at hf
  obtain ⟨gamma, hgamma, hspell⟩ := Option.map_eq_some_iff.mp hf
  have hc := R5StarLft1StationOrient.face_canon q s b en hen zm gamma hgamma
  have he : gamma = GLab.rdr p initial (.lo false 3) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ hc rfl hspell
  rw [he] at hgamma
  rcases R5Lift1J.face_spec allShapes (relabel (tag q s b) en.t)
      (mem_stockG_ctx q s b en hen) zm
      (GLab.rdr p initial (.lo false 3)) hgamma with
    ⟨hrecv, _⟩ | hback
  · have htile :
        relabel (tag q s b) en.t =
          relabel (tag p initial false) (readerTileL false .lu) := by
      change some (relabel (tag p initial false) (readerTileL false .lu)) =
        some (relabel (tag q s b) en.t) at hrecv
      exact (Option.some.inj hrecv).symm
    rw [strTile_eq, htile, R5Lift1J.relabel_relabel,
      R5Lift1J.spellG_comp_tag]
    exact (R5Lift1J.readerTile_eq p initial false .lu).symm
  · change zm = zp at hback
    exact False.elim ((by decide : zm ≠ zp) hback)

theorem lft_initial_receiver
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (hf : t zm = some (initialLabel p)) :
    t = initialLU p := by
  rw [LiftCopyR5Family.lftFamily, Family.stock_union, Finset.mem_union] at ht
  rcases ht with hlft | hcopy
  · rw [LiftLft1R5Shear.lift1Family, Family.stock_union, Finset.mem_union] at hlft
    rcases hlft with hstation | hroute
    · exact station_initial_receiver p t hstation hf
    · obtain ⟨q, key, en, hen, rfl⟩ :=
        R5StarLft1RouteOrient.mem_route_cases t hroute
      change (en.t zm).map (R5Lift1RouteJ.spellR q key) =
        some (initialLabel p) at hf
      obtain ⟨l, hl, hspell⟩ := Option.map_eq_some_iff.mp hf
      exact False.elim (route_label_ne_initial p q key l
        (R5SpellFaithful.allE_shallow en hen zm l hl) hspell)
  · exact False.elim (copy_no_initial_face p t hcopy zm hf)

theorem framed_lft_initial_receiver
    (j frame : Fin 4) (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (hf : FrozenFrames.tile frame t zm =
      some (FrozenFrames.label j (initialLabel p))) :
    frame = j ∧
      FrozenFrames.tile frame t = FrozenFrames.tile j (initialLU p) := by
  rw [FrozenFrames.tile_apply] at hf
  have hz :
      (FrameAction.dirPerm (QT.rhoPow frame.val)).symm zm = zm := by
    fin_cases frame <;> rfl
  rw [hz] at hf
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨i, hi, _⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  have hsafe := R5StarFOrientCore.oriented_fs
    R5StarLftCopyGrammar.recvLft_safe hi zm a ha
  obtain ⟨hframe, hbase⟩ :=
    R5StarTrvComponentOrient.frame_eq hsafe
      (Or.inl (R5StarLft1LabelDir.north_endsBr (.lo p initial 3))) hlabel
  rw [hbase] at ha
  have htile := lft_initial_receiver p t ht ha
  refine ⟨hframe, ?_⟩
  rw [htile, hframe]

end Tile.Section4.Round3.R5StarBtermLiftContact

namespace Tile.Section4.Round3.R5StarBtermLiftCbp

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedCore FamilySelectSpelling
open PassDriverSelect (Label)

abbrev HNorth : List String := ["c43-r1-north"]

theorem station_not_bare_north
    (side : Fin 4) (i : (CBPElbow.cbp side).Index)
    (e : Direction 3) (l : Bool × Label)
    (h : (CBPElbow.cbp side).gen i e = some l)
    (frame : Fin 4) :
    ¬ HeadIn HNorth
      (FrozenFrames.label frame (FamilySelectSpelling.spell side l)) := by
  have hlt := R5StarCbpFupFace.station_class_lt side i e l h
  unfold FamilySelectSpelling.spell FrozenFrames.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨rest, hr⟩ := R5StarCbpFupFace.sideSpell_invalid side l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨tail, rfl⟩ := R5StarCbpFupFace.template_pre l.1 l.2 hlt x hs
    obtain ⟨rest, hr⟩ := R5StarCbpFupFace.sideSpell_bf side tail
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

theorem route_bare_north_face
    (side : Fin 4) (e : Direction 3) (s : String)
    (h : FamilySelectKeyedRouteStructural.baseAllows side e s)
    (frame : Fin 4)
    (hn : HeadIn HNorth (FrozenFrames.label frame s)) :
    e = zp := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨parity, key, port, hport, hspell⟩ := h
  by_cases hp : port = FamilySelectKeyedRouteStructural.Port.launch
  · subst port
    exact hport
  · have hs : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++
          FamilySelectKeyedRouteStructural.stem parity port ++
          "#" ++ FamilySelectKeyedRouteStructural.keyName key) := by
      rw [← hspell]
      cases port with
      | launch => exact absurd rfl hp
      | _ =>
        unfold FamilySelectKeyedRouteStructural.spell
        simp [String.append_assoc, htoString]
    rw [hs, FrozenFrames.label, String.append_assoc] at hn
    exact False.elim (not_headIn_of_sep (by decide) hn)

theorem cbp_bare_north_face
    (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilySelect.physicalFamily side).stock)
    (e : Direction 3) (label : String)
    (hface : t e = some label)
    (hn : HeadIn HNorth label) :
    e = zp := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨native, hnative, rfl⟩ :=
    R5LabelOwnershipCBP.frame_sound side i e label hface
  rcases hnative with ⟨i', l, hl, rfl⟩ | hroute
  · exact False.elim (station_not_bare_north side i' _ l hl _ hn)
  · have he := route_bare_north_face side _ native hroute _ hn
    exact R5StarCbpFupFace.symm_zp _ e he

theorem bterm_launch_bare_north (side : Fin 4) (odd : Bool) :
    HeadIn HNorth
      (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
        (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) := by
  have hn : HeadIn HNorth
      (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm) := by
    fin_cases side <;> cases odd <;> decide
  exact hn.append (FrozenFrames.suffix (CBPElbow.cbpFrameIndex side))

theorem cbp_no_bterm_receiver
    (cbpSide side : Fin 4) (odd : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilySelect.physicalFamily cbpSide).stock) :
    t zm ≠ some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) := by
  intro hface
  have he := cbp_bare_north_face cbpSide t ht zm _
    hface (bterm_launch_bare_north side odd)
  exact (by decide : (zm : Direction 3) ≠ zp) he

theorem installed_cbp_no_bterm_receiver
    (cbpSide side : Fin 4) (odd : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.cbp cbpSide)).stock) :
    t zm ≠ some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) := by
  change t ∈ (FamilySelect.physicalFamily cbpSide).stock at ht
  exact cbp_no_bterm_receiver cbpSide side odd t ht

end Tile.Section4.Round3.R5StarBtermLiftCbp

namespace Tile.Section4.Round3.R5StarBtermLiftF

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open FamilyF0TaggedCore (FGlue render)
open R5StarBtermLiftContact (initialLabel initialLU initialLabel_launch)
open R5FLaunchFree.FLaunchStructuralProof

theorem bterm_launch_not_inert (side : Fin 4) (odd : Bool) :
    ¬ R5WorldAtActCensus.LabelInert
      (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
        (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) := by
  intro h
  apply h.2 side
  unfold SelectStoreSpelling.launchSet
  apply List.mem_flatMap.mpr
  refine ⟨odd, by cases odd <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨FamilySelectKeyedRouteStructural.Key.bterm, by simp, rfl⟩

private theorem encoded_face {α : Type}
    (u : PhysicalTile 3 α) (encode : α → FGlue)
    (frame : Fin 4) (e : Direction 3) (label : String)
    (face : GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile encode u)) e = some label) :
    ∃ a, u (((FrameAction.standard String).rotDir frame).symm e) = some a ∧
      render ((FrameAction.standard String).rotLabel frame (encode a)) = label := by
  change (((u (((FrameAction.standard String).rotDir frame).symm e)).map
    encode).map ((FrameAction.standard String).rotLabel frame)).map render =
      some label at face
  obtain ⟨v, hv, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hv0
  exact ⟨a, ha, hlabel⟩

theorem f_bterm_receiver
    (side : Fin 4) (odd : Bool) (frame : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.f frame)).stock)
    (hf : t zm = some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm))) :
    t = FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (initialLU (DelayStructuralControl.Parity.ofBool (!odd))) := by
  change t ∈ (FamilyF0Structural.baseFamily frame).stock at ht
  obtain ⟨u, hu, rfl⟩ :=
    (FamilyF0Structural.mem_stock_baseFamily_iff frame t).mp ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
  rcases i with (((i | i) | i) | i) | i
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (TravelTrvR5Family.trvFamily.gen i) (FrameAction.tag0 String)
      frame zm _ hf
    have h := trv_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (DelayStructuralInventory.delayFamily.gen i) FamilyF0DelayTagged.taggedSpell
      frame zm _ hf
    have h := delay_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · change GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (LiftCopyR5Family.lftFamily.gen i))) = _
    change (GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (LiftCopyR5Family.lftFamily.gen i)))) zm = _ at hf
    rw [DelayDepositTravelBoundary.plain_frame_tile] at hf ⊢
    rw [← initialLabel_launch side odd] at hf
    exact (R5StarBtermLiftContact.framed_lft_initial_receiver
      (CBPElbow.cbpFrameIndex side) frame
      (DelayStructuralControl.Parity.ofBool (!odd))
      (LiftCopyR5Family.lftFamily.gen i)
      (Family.gen_mem_stock LiftCopyR5Family.lftFamily i) hf).2
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (TdmStructuralPassFamily.componentFamily.gen i) (FrameAction.tag0 String)
      frame zm _ hf
    have h := tdm_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (FamilyF0TdnStructural.componentFamily.gen i) (FrameAction.tag0 String)
      frame zm _ hf
    have h := tdn_inert frame i _ a ha
    rw [hlabel] at h
    exact bterm_launch_not_inert side odd h

end Tile.Section4.Round3.R5StarBtermLiftF

namespace Tile.Section4.Round3.R5StarBtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
  (Occurrence SourcePiece WordVersion OutExit NativeFrame EntryRef plainTile Engine)
open FamilySelectKeyedRouteStructural (sourceFaces spell)

noncomputable section

private theorem last_two {α : Type} (xs pre : List α) (a b : α)
    (shape : xs = pre ++ [a, b]) (i : Fin xs.length)
    (last : i.val + 1 = xs.length) :
    0 < i.val ∧ xs.get i = b ∧
      xs.get ⟨i.val - 1, by have := i.isLt; omega⟩ = a := by
  have hlen : xs.length = pre.length + 2 := by
    simp only [shape, List.length_append, List.length_cons, List.length_nil]
  have hi : i.val = pre.length + 1 := by omega
  have read (j : Nat) : xs[j]? = (pre ++ [a, b])[j]? :=
    congrArg (fun ys : List α => ys[j]?) shape
  have first : xs[i.val - 1]? = some a := by
    rw [read (i.val - 1), List.getElem?_append_right (by omega)]
    rw [show i.val - 1 - pre.length = 0 by omega]
    rfl
  have second : xs[i.val]? = some b := by
    rw [read i.val, List.getElem?_append_right (by omega)]
    rw [show i.val - pre.length = 1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at second
  rw [List.getElem?_eq_getElem (by omega)] at first
  exact ⟨by omega, Option.some.inj second, Option.some.inj first⟩

theorem bterm_suffix (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd) (turn : Fin 4) :
    ∃ front : List R5StarOutgoingSource.StringMove,
      (SourcePiece.bterm word side odd exit).moves turn = front ++
        [(pos (-1) 18 (-1), FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (spell side odd .bterm) (sourceFaces (.head 49)))),
         (pos (-1) 18 0, FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (spell side odd .bterm) (sourceFaces (.head 50))))] := by
  rw [R5StarArmParents.bterm_source]
  exact R5StarDispatchReturnRegistration.return_suffix (R5StarArmPasses.toCbp exit)

theorem bterm_endpoint (before : Occurrence) (word : WordVersion)
    (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit)
    (last : before.index.val + 1 =
      (before.source.moves before.frame.turn).length) :
    before.position = before.frame.place (pos (-1) 18 0) ∧
      before.tile = FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
        (GlueLift.liftTile (spell side odd .bterm) (sourceFaces (.head 50))) ∧
      before.predecessorPosition = before.frame.place (pos (-1) 18 (-1)) := by
  rcases before with ⟨ref, parent, src, frame, frameEq, ne, index, choice, choiceEq⟩
  dsimp only at piece
  subst src
  obtain ⟨front, shape⟩ := bterm_suffix word side odd exit frame.turn
  have indexed := last_two ((SourcePiece.bterm word side odd exit).moves frame.turn)
    front _ _ shape index last
  refine ⟨?_, ?_, ?_⟩
  · change frame.place
      (((SourcePiece.bterm word side odd exit).moves frame.turn).get index).1 = _
    rw [indexed.2.1]
  · change (((SourcePiece.bterm word side odd exit).moves frame.turn).get index).2 = _
    rw [indexed.2.1]
  · change frame.place
      (if h : index.val = 0 then _
       else ((SourcePiece.bterm word side odd exit).moves frame.turn)[index.val - 1]'(by
         have := index.isLt
         omega) |>.1) = _
    rw [dif_neg (show index.val ≠ 0 by omega)]
    change frame.place
      (((SourcePiece.bterm word side odd exit).moves frame.turn).get
        ⟨index.val - 1, by have := index.isLt; omega⟩).1 = _
    rw [indexed.2.2]

theorem lift_entry (word : WordVersion) (parity : DelayStructuralControl.Parity)
    (key : LiftLft1R5Route.RouteKey)
    (live : LiftLft1R5Shear.finalRouteKey
      (Engine.finalState .lift1 word.bits) = some key)
    (frame : NativeFrame) (ref parent : EntryRef)
    (bit : Bool) (tail : List Bool) (bits : word.bits = bit :: tail) :
    ∃ after : Occurrence,
      after.ref = ref ∧ after.parent = parent ∧
      after.source = .lift1 word parity key live ∧ after.frame = frame ∧
      after.index.val = 0 ∧ after.choice = none ∧
      (after.position, after.tile) =
        (frame.place (pos (-1) 1 1),
          plainTile frame.turn
            (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu)) ∧
      after.predecessorPosition = frame.place (pos (-1) 1 0) ∧
      after.inputFace = frame.direction zm := by
  let P := SourcePiece.lift1 word parity key live
  have head : (P.moves frame.turn).head? =
      some (pos (-1) 1 1, plainTile frame.turn
        (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu)) := by
    simp only [P, SourcePiece.moves, List.head?_map, bits,
      G10PaintLiftPass.lift1_pass_head, Option.map_some]
    rfl
  obtain ⟨rest, moves⟩ := List.head?_eq_some_iff.mp head
  have length : 0 < (P.moves frame.turn).length := by
    rw [moves]
    exact Nat.zero_lt_succ _
  let after : Occurrence :=
    { ref := ref
      parent := parent
      source := P
      frame := frame
      frame_eq := by trivial
      nonemptyWord := by
        change word.bits ≠ []
        rw [bits]
        simp
      index := ⟨0, length⟩
      choice := none
      choice_eq := rfl }
  have move : after.localMove =
      (pos (-1) 1 1, plainTile frame.turn
        (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu)) := by
    change (P.moves frame.turn)[0]'length = _
    have zero : (P.moves frame.turn)[0]? =
        some (pos (-1) 1 1, plainTile frame.turn
          (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu)) := by
      rw [moves]
      rfl
    rw [List.getElem?_eq_getElem length] at zero
    exact Option.some.inj zero
  have pred : after.predecessorLocal = pos (-1) 1 0 := rfl
  refine ⟨after, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (frame.place after.localMove.1, after.localMove.2) = _
    rw [move]
  · change frame.place after.predecessorLocal = _
    rw [pred]
  · change frame.direction
      (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal) = _
    rw [move, pred]
    rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Conditional binding assembly; the raw theorem below supplies its
source successor and actual full-node identity. -/
theorem outgoing_lift (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (before after : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (successor : R5StarOutgoingSource.SourceSuccessor before after)
    (self : after.ref = .birth (history.rank child)) (pending : after.choice = none)
    (node : (after.position, after.tile) =
      ((history.placement child).position, (history.placement child).tile)) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  have href := (prevOf T child atRank parent earlier).choice_bound
  rw [source] at href
  refine R5StarSeamLifts.admit_birth raw child parent earlier
    (prevOf T child atRank) parentRef (.outgoing after) node
    (R5StarSeamLifts.outgoing_none_bound after child self pending) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank parent)
    exact successor.parent_eq.trans href.1
  · rw [source]
    exact AuthSourceEdge.outgoing before after successor
  · intro d h
    cases h

theorem tower_bterm_lift_ready (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (parent : history.NonseedOccurrence)
    (ep : history.rank parent < n) (before : Occurrence)
    (src : (T.1 parent ep).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit) :
    let handed := word.write (SourcePiece.bterm word side odd exit).output
    handed.bits ≠ [] ∧ ∃ key, LiftLft1R5Shear.finalRouteKey
      (Engine.finalState .lift1 handed.bits) = some key := by
  let handed := word.write (SourcePiece.bterm word side odd exit).output
  let parity := DelayStructuralControl.Parity.ofBool (!odd)
  let frame := before.frame.shift (pos 0 17 0)
  obtain ⟨root, bay, _, canonical, s, _, idx, i, atBefore⟩ :=
    R5StarTowerOutputs.outgoingEnvelopeB raw n T parent ep before src
  have hcb := R5StarOutgoingEnvelope.canonical_cb canonical
  have handoff : before.source.handoff before.frame =
      some (.outgoing ⟨handed, .lift1 parity⟩ frame) := by
    rw [piece]
    rfl
  obtain ⟨idx', i', _, atAfter⟩ := R5StarArmPasses.adv_at hcb atBefore handoff
  exact ⟨R5StarArmParents.at_bits_nonempty atAfter,
    R5StarLiftCopyHandoffSeams.lift1_key_of_at handed parity frame hcb atAfter⟩

private theorem frame_zm (frame : NativeFrame) :
    frame.direction zm = zm := by
  rcases frame with ⟨origin, turn⟩
  fin_cases turn <;> rfl

private theorem frame_zp (frame : NativeFrame) :
    frame.direction zp = zp := by
  rcases frame with ⟨origin, turn⟩
  fin_cases turn <;> rfl

private theorem bterm_down (frame : NativeFrame) :
    nbr (frame.place (pos (-1) 18 0)) zm =
      frame.place (pos (-1) 18 (-1)) := by
  rw [← frame_zm frame]
  change nbr (frame.place (pos (-1) 18 0)) (OwnedFrame.turnJ frame.turn zm) = _
  rw [R5StarKeyedReturnContact.place_nbr]
  congr 1
  funext axis
  fin_cases axis <;> rfl

private theorem bterm_up (frame : NativeFrame) :
    nbr (frame.place (pos (-1) 18 0)) zp =
      frame.place (pos (-1) 18 1) := by
  rw [← frame_zp frame]
  change nbr (frame.place (pos (-1) 18 0)) (OwnedFrame.turnJ frame.turn zp) = _
  rw [R5StarKeyedReturnContact.place_nbr]
  congr 1
  funext axis
  fin_cases axis <;> rfl

private theorem lift_place (frame : NativeFrame) (z : Int) :
    (frame.shift (pos 0 17 0)).place (pos (-1) 1 z) =
      frame.place (pos (-1) 18 z) := by
  rw [R5StarPredSeams.frame_shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [pos]

/-- Conditional fold, instantiated by the pure stock theorem below.
It is not the unconditional terminal raw theorem. -/
theorem raw_terminal_bterm_admitted_of_launch_inverse
    (launch_inverse :
      ∀ (side : Fin 4) (odd : Bool) (tile : PhysicalTile 3 String),
        tile ∈ DelayDepositRepairStock.starInventory.stock →
        tile zm = some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
          (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) →
        tile = plainTile (CBPElbow.cbpFrameIndex side)
          (LiftLft1R5Reader.readerTile
            (DelayStructuralControl.Parity.ofBool (!odd))
            LiftLft1R5Control.initial false .lu))
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (before : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit)
    (last : before.index.val + 1 =
      (before.source.moves before.frame.turn).length) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  have ep : history.rank parent < n := by omega
  have registered : (T.1 parent ep).source = .outgoing before := source
  let handed := word.write (SourcePiece.bterm word side odd exit).output
  let parity := DelayStructuralControl.Parity.ofBool (!odd)
  let frame := before.frame.shift (pos 0 17 0)
  obtain ⟨nonempty, key, live⟩ :=
    tower_bterm_lift_ready raw T parent ep before registered word side odd exit piece
  change handed.bits ≠ [] at nonempty
  change LiftLft1R5Shear.finalRouteKey
    (Engine.finalState .lift1 handed.bits) = some key at live
  obtain ⟨bit, tail, bits⟩ : ∃ bit tail, handed.bits = bit :: tail := by
    cases hbits : handed.bits with
    | nil => exact False.elim (nonempty hbits)
    | cons bit tail => exact ⟨bit, tail, rfl⟩
  obtain ⟨after, self, parentEq, afterSource, afterFrame, first, pending,
      firstNode, firstPred, firstInput⟩ :=
    lift_entry handed parity key live frame
      (.birth (history.rank child)) before.ref bit tail bits
  have old := bterm_endpoint before word side odd exit piece last
  have turn : before.frame.turn = CBPElbow.cbpFrameIndex side := by
    have h := before.frame_eq
    rw [piece] at h
    exact h
  obtain ⟨position, stock, positive, vacant⟩ :=
    R5StarInteriorLift.birth_contact T child atRank parent earlier parentRef
  rw [source] at position positive vacant
  let e := (raw.parent child).direction.opposite
  change (history.placement child).position = nbr before.position e at position
  change 0 < bondStrength R5Platform.glue.interactionLaw
    before.tile (history.placement child).tile e at positive
  have inputBack : nbr before.position zm = before.predecessorPosition := by
    rw [old.1, old.2.2]
    exact bterm_down before.frame
  have notInput : e ≠ zm := by
    intro h
    apply vacant
    rw [position, h, inputBack]
    exact R5StarPredCell.predCell_mem_Blk
      (AuthSource.outgoing before : AuthSource code hcode hseed)
  obtain ⟨label, parentFace, childFace⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ positive
  have headFace := parentFace
  rw [old.2.1] at headFace
  obtain ⟨direction, labelEq⟩ :=
    R5StarDispatchReturnRegistration.head50_noninput
      side odd .bterm e label headFace notInput
  have received : (history.placement child).tile zm =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
        (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm)) := by
    simpa only [direction, labelEq, show FamilySelectKeyedRouteStructural.zp.opposite = zm from rfl] using childFace
  have whole := launch_inverse side odd (history.placement child).tile stock received
  have actualPosition : (history.placement child).position =
      before.frame.place (pos (-1) 18 1) := by
    rw [position, direction, old.1]
    exact bterm_up before.frame
  have afterPosition : after.position =
      before.frame.place (pos (-1) 18 1) :=
    (congrArg Prod.fst firstNode).trans (lift_place before.frame 1)
  have afterTile : after.tile = (history.placement child).tile := by
    calc
      after.tile = plainTile frame.turn
          (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu) :=
        congrArg Prod.snd firstNode
      _ = plainTile (CBPElbow.cbpFrameIndex side)
          (LiftLft1R5Reader.readerTile
            (DelayStructuralControl.Parity.ofBool (!odd))
            LiftLft1R5Control.initial false .lu) := by
        change plainTile before.frame.turn
          (LiftLft1R5Reader.readerTile parity LiftLft1R5Control.initial bit .lu) = _
        rw [turn]
        rfl
      _ = (history.placement child).tile := whole.symm
  have input : after.inputFace = zm := firstInput.trans (frame_zm frame)
  have handoff : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame) := by
    rw [piece, afterSource, afterFrame]
    rfl
  have predecessor : before.position = after.predecessorPosition := by
    rw [old.1, firstPred]
    exact (lift_place before.frame 0).symm
  have adjacent : nbr after.position after.inputFace = before.position := by
    rw [input, afterPosition, old.1, ← bterm_up before.frame]
    exact nbr_nbr_opposite _ zp
  have successor : R5StarOutgoingSource.SourceSuccessor before after := by
    refine ⟨R5StarOutgoingSource.SourceGraph.handoff before after
        handoff last first pending, parentEq, predecessor, adjacent, label, ?_, ?_⟩
    · rw [input, afterTile]
      simpa only [direction, show FamilySelectKeyedRouteStructural.zp.opposite = zm from rfl] using childFace
    · rw [input]
      simpa only [direction, show zm.opposite = zp from rfl,
        show FamilySelectKeyedRouteStructural.zp = zp from rfl] using parentFace
  have node : (after.position, after.tile) =
      ((history.placement child).position, (history.placement child).tile) :=
    Prod.ext (afterPosition.trans actualPosition.symm) afterTile
  exact outgoing_lift raw T child atRank parent earlier parentRef
    before after source successor self pending node

end
end Tile.Section4.Round3.R5StarBtermLiftRegistration

namespace Tile.Section4.Round3.R5StarBtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource (Occurrence SourcePiece WordVersion OutExit plainTile)

theorem star_bterm_receiver (side : Fin 4) (odd : Bool)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (face : tile zm = some (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side odd .bterm))) :
    tile = plainTile (CBPElbow.cbpFrameIndex side)
      (LiftLft1R5Reader.readerTile
        (DelayStructuralControl.Parity.ofBool (!odd))
        LiftLft1R5Control.initial false .lu) := by
  obtain ⟨fam, owner, member⟩ :=
    R5StarBtermLiftOwnership.star_launch_owner side odd tile stock face
  rcases owner with ⟨frame, rfl⟩ | ⟨cbpSide, rfl⟩
  · rw [R5StarOutgoingSource.plainTile_eq]
    exact R5StarBtermLiftF.f_bterm_receiver side odd frame tile member face
  · exact False.elim
      (R5StarBtermLiftCbp.installed_cbp_no_bterm_receiver
        cbpSide side odd tile member face)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Original terminal BTERM to first LIFT1 registration.
All source readiness, contact, full-tile, and binding premises are discharged. -/
theorem raw_terminal_bterm_admitted
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (before : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit)
    (last : before.index.val + 1 =
      (before.source.moves before.frame.turn).length) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  exact raw_terminal_bterm_admitted_of_launch_inverse
    star_bterm_receiver raw T child atRank parent earlier parentRef
    before source word side odd exit piece last

/-- Every original BTERM parent is admitted: its actual index selects
an existing return step or the terminal whole-LIFT handoff. -/
theorem raw_bterm_admitted
    (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (before : Occurrence)
    (source : (prevOf T child atRank parent earlier).source = .outgoing before)
    (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd)
    (piece : before.source = .bterm word side odd exit) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  by_cases last : before.index.val+1 = (before.source.moves before.frame.turn).length
  · exact raw_terminal_bterm_admitted raw T child atRank parent earlier parentRef
      before source word side odd exit piece last
  · have interior : before.index.val+1 < (before.source.moves before.frame.turn).length := by
      have bound := before.index.isLt
      omega
    exact R5StarOutReturnRegistration.raw_outgoing_return_admitted raw T child atRank
      parent earlier parentRef before source word side odd exit (Or.inr ⟨piece,interior⟩)

end Tile.Section4.Round3.R5StarBtermLiftRegistration
#check @Tile.Section4.Round3.R5StarBtermLiftRegistration.star_bterm_receiver
#check @Tile.Section4.Round3.R5StarBtermLiftRegistration.tower_bterm_lift_ready
#check @Tile.Section4.Round3.R5StarBtermLiftRegistration.raw_terminal_bterm_admitted
#check @Tile.Section4.Round3.R5StarBtermLiftRegistration.raw_bterm_admitted
#print axioms Tile.Section4.Round3.R5StarBtermLiftRegistration.star_bterm_receiver
#print axioms Tile.Section4.Round3.R5StarBtermLiftRegistration.tower_bterm_lift_ready
#print axioms Tile.Section4.Round3.R5StarBtermLiftRegistration.raw_terminal_bterm_admitted
#print axioms Tile.Section4.Round3.R5StarBtermLiftRegistration.raw_bterm_admitted

