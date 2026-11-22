/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.GateFibre2
public import Tile.Construction.Family.CensusA
public import Tile.Construction.Prefix.EvenCodebookDescriptorFacts
public import Tile.Construction.Prefix.EvenSourceLabels

@[expose] public section


/-!
# the source analysis (4/7): the RET-namespace census, part B — `.z10b`, `.seed`, `.drp`, `.cbp`,
`.q6e`

The census walk of `Tile.Construction.Family.GateFibre2` (sections 2–6) with the separator re-aimed
at the RET namespace head `c43-r1-ret[` (`Tile.Construction.Family.CensusA.Sep`/`Stem`): one
separating character at a position `< 11` for the Z10B source components (`Head`), separating stems
for the SEED bonds and the DRP relabel, the CBP side rename on the proved codebook namespace fact
(`Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced`), and the Q6E codebook
through the kernel-checked entry shape (`Q6ECodebook.codebookShape`: every entry begins with one of
26 literal 16-character heads, none of which is in the namespace).  Every literal stem check is
re-run against the new head; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.CensusB

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (replace_keep replace_hit NoStartIn)
open Tile.Construction.Return.RetLabels (RetNs)
open Tile.Construction.Family.CensusA

/-! ## 2. `.z10b`: one separating character

The `Head` machinery of `Tile.Construction.Seed.ForeignLabelCensusFrameZero` with the RET namespace
head: a label has a character, at some position `k < 11`, different from `c43-r1-ret[`'s. -/

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The target head, spelled out. -/
abbrev gList : List Char :=
  ['c','4','3','-','r','1','-','r','e','t','[']

theorem gList_eq : ("c43-r1-ret[" : String).toList = gList := by decide

/-- One separating character from the namespace head. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 11 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

theorem Head.not_retNs {ℓ : String} (h : Head ℓ) : ¬ RetNs ℓ := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  intro hR
  unfold RetNs at hR
  obtain ⟨t, ht⟩ := hR
  apply hne
  rw [← hc, ← ht, gList_eq, List.getElem?_append_left (by exact hk)]

theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  refine ⟨k, hk, c, ?_, hne⟩
  rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_at (ℓ : String) (k : Nat) (hk : k < 11)
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ gList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, hk, c, hc, fun h => hkd (by rw [hc, h])⟩

macro "ghead_tac" : tactic => `(tactic| first
  | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done)))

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
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : Tile.Construction.Labels.LegSource.Label) :
    Head (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> ghead_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  ghead_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Tile.Construction.FrameZero.Seed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_head m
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
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 10) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ghead_tac
  · ghead_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ghead_tac

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ghead_tac

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  ghead_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ghead_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Tile.Construction.FrameZero.Drop.family :=
  faceHead_union old_head private_head

end Drop

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

/-- Every Q6 station spelling has a separating head. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.northPortSpell,
                    Tile.Construction.Prefix.Spelling.northBase]; try simp only []) <;> ghead_tac
  | downDown l =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ghead_tac
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> ghead_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ghead_tac

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.northPortSpell,
                    Tile.Construction.Prefix.ProbeReader.northBase]; try simp only []) <;> ghead_tac
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> ghead_tac
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only [])
    ghead_tac

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ghead_tac

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ghead_tac

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ghead_tac

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ghead_tac

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ghead_tac

theorem probe_reset_port_head (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Head (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); ghead_tac

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); ghead_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_head m

end FLCZ10B

open FLCZ10B in
/-- **`.z10b` is free of the RET namespace**, every frame. -/
theorem z10b_free (j : Fin 4) : RetFree (.z10b j) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact (hz.append (Tile.Construction.Frames.Frozen.suffix j)).not_retNs

#print axioms z10b_free


/-! ## 3. `.seed`: `SEED:` bonds and the DRP/TDN launches -/

section Seed

open Tile.Construction.Family.Seed

theorem bond_stem (k : Nat) (v : String) (h : bond k = some v) : Stem v := by
  simp only [bond, Option.some.injEq] at h
  subst h
  exact Stem.append (Stem.lit (by decide)) _

theorem launch_stem : Stem launch := by unfold launch; gstem_tac

theorem rawLaunch_stem (t : Fin 5) : Stem (rawLaunch t) := launch_stem.append _

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; gstem_tac

theorem normalize_stem {x : String} (h : Stem x) :
    Stem (Tile.Construction.Family.Seed.normalize x) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact launch_stem
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact h

theorem tile_stem (f : Fin 6 → GluePort Label) (hf : ∀ k v, f k = some v → Stem v)
    (q : Direction 3) (v : String) (h : tile f q = some v) : Stem v := by
  unfold tile at h
  split_ifs at h <;> exact hf _ _ h

theorem lift_stem (t : PhysicalTile 3 Label) (ht : ∀ q v, t q = some v → Stem v)
    (q : Direction 3) (v : String)
    (h : Tile.ATAM.GlueLift.liftTile Tile.Construction.Family.Seed.normalize t q = some v) :
        Stem v := by
  rw [Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact normalize_stem (ht q w hw)

theorem seed_label_stem (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Seed.allows e l) :
    Stem l := by
  have hr : ∀ (p : Fin 5) (m : Fin 16) (x : String), Stem x → ∀ q v,
      Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m x q = some v → Stem v := by
    intro p m x hx
    refine tile_stem _ ?_
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact hx)
  rcases h with ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact rawLaunch_stem t)
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact hr _ _ _ tdnLaunch_stem e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h

/-- **`.seed` is free of the RET namespace.** -/
theorem seed_free : RetFree .seed := by
  intro i e l h
  exact (seed_label_stem e l (Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l
      h)).not_retNs

end Seed

#print axioms seed_free

/-! ## 4. `.drp`: the DRP relabel `c43-r1- ↦ c43-r1-DRP:` and the DRP route spellings -/

section Drp

open Tile.Construction.Labels.DRPString
open Tile.Construction.Seed.RootedNative (Pre)

/-- Every face of `t` carries a stemmed label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ d v, t d = some v → Stem v

/-- Every PROBE reader spelling is rooted at `c43-r1-`. -/
theorem probe_pre (g : Tile.Construction.Prefix.ProbeReader.Label) :
    Pre "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.northPortSpell,
                    Tile.Construction.Prefix.ProbeReader.northBase]; try simp only []) <;> pre_tac
  | guide p s port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> pre_tac
  | resetStart p key =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only []); pre_tac

/-- **The DRP relabel of a PROBE spelling begins `c43-r1-DRP:`.** -/
theorem nativeLabel_stem (g : Tile.Construction.Prefix.ProbeReader.Label) :
    Stem (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  obtain ⟨r, hr⟩ := probe_pre g
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [hr]
  obtain ⟨t1, h1⟩ := replace_keep "c43-r1-" r "PROBE6.BAD" "DRP.c" (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_hit "" t1 "c43-r1-" "c43-r1-DRP:" (by decide) (by decide)
  rw [show "c43-r1-" ++ t1 = "" ++ ("c43-r1-" ++ t1) by simp, h2, String.empty_append]
  exact Stem.append (Stem.lit (by decide)) _

theorem drp_stem (x : String) : Stem (drp x) := by
  unfold drp; exact Stem.append (Stem.lit (by decide)) _

theorem routeLabel_stem (x k : String) : Stem (routeLabel x k) := drp_stem _

theorem lift_native_TS (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    TS (Tile.ATAM.GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d v h
  rw [Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact nativeLabel_stem g

theorem serialTile_TS (points : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalFace : Direction 3 × String) (i : Fin points.length)
    (hi : Stem incoming) (he : ∀ n, Stem (edge n)) (hf : Stem finalFace.2) :
    TS (serialTile points producer incoming edge finalFace i) := by
  intro d v h
  unfold serialTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
  all_goals first | exact hi | exact he _ | exact hf | skip
  all_goals (split_ifs <;> first | exact hi | exact he _ | exact hf)

theorem serialTiles_TS (points : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalFace : Direction 3 × String)
    (hi : Stem incoming) (he : ∀ n, Stem (edge n)) (hf : Stem finalFace.2) :
    ∀ t ∈ serialTiles points producer incoming edge finalFace, TS t := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact serialTile_TS points producer incoming edge finalFace i hi he hf

theorem launch_stem' (p cont : Bool) : Stem (if cont then contLaunch p else oldLaunch p) := by
  split_ifs
  · unfold contLaunch; exact drp_stem _
  · unfold oldLaunch; split_ifs <;> gstem_tac

theorem headTile_TS (p : Bool) (key launch : String) (hl : Stem launch) :
    TS (headTile p key launch) := by
  intro d v h
  unfold headTile at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact routeLabel_stem _ _
  · exact hl

theorem routeTiles_TS (p cont : Bool) (n : Fin 5) : ∀ t ∈ routeTiles p cont n, TS t := by
  intro t ht
  unfold routeTiles at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
  rcases ht with ((ht | rfl) | ⟨j, -, ht⟩) | ht
  · exact serialTiles_TS _ _ _ _ _ (drp_stem _) (fun _ => routeLabel_stem _ _)
      (routeLabel_stem _ _) t ht
  · intro d v h
    unfold tailFork at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      exact routeLabel_stem _ _
  · rcases ht with (ht | ht) | rfl
    · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
        (routeLabel_stem _ _) t ht
    · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
        (routeLabel_stem _ _) t ht
    · intro d v h
      unfold middleFork at h
      split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        exact routeLabel_stem _ _
  · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
      (launch_stem' p cont) t ht

theorem stationTiles_TS (p b : Bool) : ∀ t ∈ stationTiles p b, TS t := by
  intro t ht
  unfold stationTiles at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (ht | ⟨x, -, rfl⟩) | rfl
  · unfold Tile.Construction.Labels.DRPSourceNative.nativeTiles
      Tile.Construction.Labels.DRPSourceNative.nativePiece at ht
    simp only [List.mem_map] at ht
    obtain ⟨y, ⟨z, -, rfl⟩, rfl⟩ := ht
    exact lift_native_TS _
  · exact lift_native_TS _
  · intro d v h
    unfold stationFork at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      exact drp_stem _

theorem rawGen_TS (i : SourceRole) : TS (rawGen i) := by
  rcases i with (⟨sp, i⟩ | ⟨rp, i⟩) | ⟨p, cont⟩
  · exact stationTiles_TS _ _ _ (List.getElem_mem _)
  · exact routeTiles_TS _ _ _ _ (List.dropLast_subset _ (List.getElem_mem _))
  · exact headTile_TS _ _ _ (launch_stem' p cont)

/-- **`.drp` is free of the RET namespace**, every frame. -/
theorem drp_free (j : Fin 4) : RetFree (.drp j) := by
  intro i e l h
  obtain ⟨x, hx, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i e l h
  have hs : Stem x := by
    rcases hx with ⟨r, -, hr⟩ | hr
    · exact rawGen_TS r _ _ hr
    · exact headTile_TS false _ _ (by unfold portLabel; gstem_tac) _ _ hr
  exact (hs.append _).not_retNs

end Drp

#print axioms drp_free

/-! ## 5. `.cbp`: the side rename on the four SELECT codebooks (one fact per codebook) -/

section CBP

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced
  cbp_native_class Pre)

theorem lit_two_replace (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : Sep L) :
    Stem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    Stem (sideSpell d x) := by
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
    exact lit_two_replace _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    Stem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

theorem cbp_spell_stem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) : Stem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x => exact cbp_sideSpell_stem d x (cbp_native_class hcb l.1 l.2 x h)

theorem cbp_route_stem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    Stem (Tile.Construction.Family.SelectKeyedRoute.spell d parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key <;> simp only [str_toString, ← String.append_assoc] <;> gstem_tac
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell, str_toString]
    gstem_tac

/-- **`.cbp` is free of the RET namespace**, given the four codebook facts. -/
theorem cbp_free (hcb : CBPCodebookNamespaced) (side : Fin 4) : RetFree (.cbp side) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  unfold Tile.Construction.Frames.Frozen.label
  apply Stem.not_retNs
  apply Stem.append
  rcases hx with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · exact cbp_spell_stem hcb side g
  · exact cbp_route_stem side parity key p

end CBP

/-! ## 6. `.q6e`: one fact on the Q6E codebook -/

section Q6E

/-- The literal stems of the structural Q6E source
(`Tile.Construction.Prefix.EvenSourceLabels.stemsC`) separate from the RET namespace. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) := by decide

/-- **`.q6e` is free of the RET namespace**, every frame.  The installed family is the
structural `Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j`; every face label begins with one
of its stems (`Tile.Construction.Prefix.EvenSourceLabels.family_stem`), and every stem separates
(`q6eStems_sep`). -/
theorem q6e_free (j : Fin 4) : RetFree (.q6e j) := by
  intro i e l h
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
  exact ((Stem.lit (q6eStems_sep p hp)).append rest).not_retNs

end Q6E

end Tile.Construction.Family.CensusB

#print axioms Tile.Construction.Family.CensusB.z10b_free
#print axioms Tile.Construction.Family.CensusB.seed_free
#print axioms Tile.Construction.Family.CensusB.drp_free
#print axioms Tile.Construction.Family.CensusB.cbp_free
#print axioms Tile.Construction.Family.CensusB.q6e_free
