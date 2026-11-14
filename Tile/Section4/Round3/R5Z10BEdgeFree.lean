/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TipFibreCensus
public import Tile.Section4.Round3.R5ForeignLabelCensusZ10B

@[expose] public section


/-!
# The installed Z10B family avoids the RACE55 bridge-edge stem

`R5Z10BCentreFree` with the centre-port stem replaced by the bridge-edge stem
`edgeStem = "c43-r1-edge[R5-apex39,"`: the same source-family traversal, every leaf a
witnessed separating character at position 7 (`e`), 12 (`R`) or 0 (`c`).  Only literal
characters are evaluated; source roles are never enumerated.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.U4.R5Inventory

/-- The RACE55 bridge-edge stem (`Race55Source.baseSpell (.apexEdge p k)` up to its
parity field): every bridge edge label of every side and frame begins with it. -/
def edgeStem : String := "c43-r1-edge[R5-apex39,"

namespace Z10BEdgeProof

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3

/-- A witnessed character, before the end of the fixed edge stem, differs. -/
def Head (ℓ : String) : Prop :=
  ∃ k c, k < edgeStem.toList.length ∧ ℓ.toList[k]? = some c ∧
    some c ≠ edgeStem.toList[k]?

theorem Head.not_edge {ℓ : String} (h : Head ℓ) {L : String}
    (hL : ∃ tail, L = edgeStem ++ tail) : ℓ ≠ L := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  obtain ⟨tail, rfl⟩ := hL
  intro heq
  rw [heq, String.toList_append, List.getElem?_append_left hk] at hc
  exact hne hc.symm

/-- Appending side, frame, mode, or other suffixes preserves the same witness. -/
theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  refine ⟨k, c, hk, ?_, hne⟩
  rw [String.toList_append,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_of (ℓ : String) (k : Nat) (hk : k < edgeStem.toList.length)
    (hkn : ℓ.toList[k]? ≠ none)
    (hkd : ℓ.toList[k]? ≠ edgeStem.toList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, c, hk, hc, fun heq => hkd (hc.trans heq)⟩

/-- The edge stem has `e` at zero-based character position seven. -/
theorem head7 (ℓ : String) (h7n : ℓ.toList[7]? ≠ none)
    (h7 : ℓ.toList[7]? ≠ some 'e') : Head ℓ :=
  head_of ℓ 7 (by decide) h7n
    (by rw [show edgeStem.toList[7]? = some 'e' by decide]; exact h7)

/-- The edge stem has `R` at zero-based character position twelve. -/
theorem head12 (ℓ : String) (h12n : ℓ.toList[12]? ≠ none)
    (h12 : ℓ.toList[12]? ≠ some 'R') : Head ℓ :=
  head_of ℓ 12 (by decide) h12n
    (by rw [show edgeStem.toList[12]? = some 'R' by decide]; exact h12)

/-- The edge stem has c at zero-based character position zero. -/
theorem head0 (ℓ : String) (h0n : ℓ.toList[0]? ≠ none)
    (h0 : ℓ.toList[0]? ≠ some 'c') : Head ℓ :=
  head_of ℓ 0 (by decide) h0n
    (by rw [show edgeStem.toList[0]? = some 'c' by decide]; exact h0)

macro "zedge_head_tac" : tactic => `(tactic| first
  | (apply head7 <;> (simp [String.toList_append]; done))
  | (apply head12 <;> (simp [String.toList_append]; done))
  | (apply head0 <;> (simp [String.toList_append]; done)))

/-- Face labels of a family all have a character separating them from the centre stem. -/
abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

theorem faceHead_union {F G : Family String} (hF : FaceHead F) (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : LegStructuralSource.Label) : Head (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;> zedge_head_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  zedge_head_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Z10BStructuralSeed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_head m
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
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Q6StructuralDropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 7) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · zedge_head_tac
  · zedge_head_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  zedge_head_tac

theorem oldLaunch_head : Head (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  zedge_head_tac

theorem portLabel_head : Head DRPString.portLabel := by
  simp only [DRPString.portLabel]
  zedge_head_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  zedge_head_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Z10BStructuralDrop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Z10BStructuralDrop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Z10BStructuralDrop.family :=
  faceHead_union old_head private_head

end Drop

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

/-- Every Q6 station spelling has a separating head. -/
theorem q6_label_head (l : Q6StructuralReader.Label) :
    Head (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] <;> zedge_head_tac
  | downDown l =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    zedge_head_tac
  | guide a b port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.guidePortSpell] <;> zedge_head_tac
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    zedge_head_tac

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Q6StructuralProbeReader.Label) :
    Head (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Q6StructuralProbeReader.labelSpell,
      Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase] <;> zedge_head_tac
  | guide a b port =>
    cases port <;> dsimp only [Q6StructuralProbeReader.labelSpell,
      Q6StructuralProbeReader.guidePortSpell] <;> zedge_head_tac
  | _ =>
    dsimp only [Q6StructuralProbeReader.labelSpell]
    zedge_head_tac

theorem reset_namespace_head (l : String) :
    Head (Q6StructuralWorkingReset.namespaceReset l) := by
  dsimp only [Q6StructuralWorkingReset.namespaceReset]
  zedge_head_tac

theorem reset_first_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset] <;> zedge_head_tac

theorem reset_final_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset] <;> zedge_head_tac

theorem reset_edge_head (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Head (Q6StructuralWorkingReset.edge a k) := by
  dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]
  zedge_head_tac

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Q6StructuralReturn.Port) :
    Head (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> zedge_head_tac

theorem probe_reset_port_head (a : Q6StructuralProbeResetLN.Port) :
    Head (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | edge p ph i =>
    cases ph <;> dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeResetLN.phaseStem] <;>
      zedge_head_tac
  | _ => dsimp only [Q6StructuralProbeResetLN.spell]; zedge_head_tac

theorem seal_port_head (a : Q6StructuralSealLN.Port) :
    Head (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; zedge_head_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m → Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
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
    exact probe_reset_port_head m

/-- **The complete Z10B source base.** -/
theorem base_head : FaceHead Z10BStructural.base :=
  faceHead_union seed_head (faceHead_union drop_head core_head)


/-- The installed frame decoder keeps source provenance and appends its frame tag. -/
theorem installed_head (j : Fin 4) :
    FaceHead (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact hz.append (FrozenFrames.suffix j)

end Z10BEdgeProof

/-- **Every face of every installed Z10B family avoids every label beginning with the
bridge-edge stem.** -/
theorem z10bEdgeFree_proof : ∀ (j : Fin 4) (i : (r5Inventory.family (.z10b j)).Index)
    (e : Direction 3) (L : String), (∃ tail, L = edgeStem ++ tail) →
      (r5Inventory.family (.z10b j)).gen i e ≠ some L := by
  intro j i e L hL h
  exact (Z10BEdgeProof.installed_head j i e L h).not_edge hL rfl

end Tile.Section4.Round3.R5FamNativeCentre

#print axioms Tile.Section4.Round3.R5FamNativeCentre.z10bEdgeFree_proof
