/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ForeignLabelCensusHard
public import Tile.Section4.U4.R5LabelOwnershipR1Z10B
public import Tile.Section4.U4.Z10BStructuralReaderDrop

@[expose] public section


/-!
# The foreign label census: `.z10b`, and the assembled census

Companion of `R5ForeignLabelCensus.lean` and `R5ForeignLabelCensusHard.lean`
for the last census field (`ForeignLabelCensus`, `R5SeedRootedNative.lean`).

## `.z10b`

The installed Z10B frame `j` is `FrozenFrames.family j Z10BStructural.base`,
and the source base is the union

  `Z10BStructuralSeed.family ∪ (Z10BStructuralDrop.family ∪ Z10BStructuralCore.coreFamily)`

with the core a six-component union (odd stations, working reset, periodic
return, seal, and the two repaired PROBE components). No component routes
through the generated `Z10BLabelData` codebook. Every face label of every
component is a literal source stem followed by arbitrary content, and two of
the stem's characters already separate it from both excluded namespaces:

* its first character is not `'S'` (every `SEED:` bond begins with `'S'`), and
* one character at a position `k < 11` differs from `"c43-r1-DRP:"` there
  (position 7 for the `c43-r1-<x>` / `c43-word-` namespaces with `x ≠ 'D'`,
  position 0 for the `DRP7:`, `DRP7_Q6SER_PRIVATE:` and `z9-down[` stems, and
  position 10 for the `c43-r1-DRP7:` stem of the DROP7 relabel).

This is the predicate `Head`. It is stable under appending on the right
(`Head.append`), which absorbs the `#side0` PROBE repair and the frame suffix
`@Fj`. Each spelling's characters are computed by `simp` from the literal head
of its source definition; no stock Finset or generated table is inspected.
The two DROP7 writer families are occurrence lists produced by the checked
shear; their face grammar is read off the existing source-level fibre lemmas
`Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint` and
`private_fibre_empty_of_disjoint`, never off the lists themselves.

## Assembly

`foreignLabelCensus_native` assembles all 19 non-`.seed`/`.drp` family
constructors. It is conditional on exactly two generated-codebook facts,
`CBPCodebookNamespaced` (the four SELECT codebooks, used by `.cbp`'s station
branch) and `Q6ECodebookStem` (the Q6E codebook, used by `.q6e`); every other
field is unconditional. `seedRooted_native'` then discharges BOARD I2 field 5
(`SeedRooted` for the native all-code data) from those two codebook facts and
the runtime premise `LaunchOnGate`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedRootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3

/-! ## Two separating characters -/

/-- The excluded DRP namespace as a character list. -/
abbrev drpChars : List Char := ("c43-r1-DRP:" : String).toList

theorem drpChars_length : drpChars.length = 11 := by decide

/-- `ℓ` is pinned foreign by two of its characters: its first character is
not `'S'`, and at some position `k < 11` it has a character different from
`"c43-r1-DRP:"`'s. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 11 ∧ (∃ c, ℓ.toList[0]? = some c ∧ c ≠ 'S') ∧
    ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ drpChars[k]?

/-- Two separating characters exclude both namespaces. -/
theorem Head.not_XLabel {ℓ : String} (h : Head ℓ) : ¬ XLabel ℓ := by
  obtain ⟨k, hk, ⟨c0, h0, hc0⟩, ⟨c, hc, hne⟩⟩ := h
  rintro (hs | ⟨out, hout⟩)
  · have ht := seedLabel_head ℓ hs
    cases hl : ℓ.toList with
    | nil => rw [hl] at h0; cases h0
    | cons a t =>
      rw [hl] at h0 ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
      exact hc0 (h0 ▸ ht)
  · apply hne
    rw [← hc, hout, String.toList_append,
      List.getElem?_append_left (by rw [drpChars_length] at *; exact hk)]

/-- Appending on the right keeps both separating characters. -/
theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, ⟨c0, h0, hc0⟩, ⟨c, hc, hne⟩⟩ := h
  refine ⟨k, hk, ⟨c0, ?_, hc0⟩, ⟨c, ?_, hne⟩⟩
  · rw [String.toList_append,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0]
  · rw [String.toList_append,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

/-- The generic introduction rule, from two option facts per character. -/
theorem head_of (ℓ : String) (k : Nat) (hk : k < 11)
    (h0n : ℓ.toList[0]? ≠ none) (h0 : ℓ.toList[0]? ≠ some 'S')
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ drpChars[k]?) : Head ℓ := by
  obtain ⟨c0, hc0⟩ := Option.ne_none_iff_exists'.mp h0n
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  refine ⟨k, hk, ⟨c0, hc0, fun h => h0 (by rw [hc0, h])⟩, ⟨c, hc, fun h => hkd (by rw [hc, h])⟩⟩

/-- A `c`-namespace label whose eighth character is not `'D'`. -/
theorem head7 (ℓ : String) (h0 : ℓ.toList[0]? = some 'c')
    (h7n : ℓ.toList[7]? ≠ none) (h7 : ℓ.toList[7]? ≠ some 'D') : Head ℓ :=
  head_of ℓ 7 (by decide) (by rw [h0]; simp) (by rw [h0]; decide) h7n
    (by rw [show drpChars[7]? = some 'D' by decide]; exact h7)

/-- A label whose first character is neither `'S'` nor `'c'`. -/
theorem head0 (ℓ : String) (h0n : ℓ.toList[0]? ≠ none)
    (h0 : ℓ.toList[0]? ≠ some 'S') (h0c : ℓ.toList[0]? ≠ some 'c') : Head ℓ :=
  head_of ℓ 0 (by decide) h0n h0 h0n
    (by rw [show drpChars[0]? = some 'c' by decide]; exact h0c)

/-- A `c`-namespace label whose eleventh character is not `':'`. -/
theorem head10 (ℓ : String) (h0 : ℓ.toList[0]? = some 'c')
    (h10n : ℓ.toList[10]? ≠ none) (h10 : ℓ.toList[10]? ≠ some ':') : Head ℓ :=
  head_of ℓ 10 (by decide) (by rw [h0]; simp) (by rw [h0]; decide) h10n
    (by rw [show drpChars[10]? = some ':' by decide]; exact h10)

/-- Close a `Head` goal whose label is already unfolded to a literal head:
compute its characters with `simp` at positions 7, 0 or 10. -/
macro "head_tac" : tactic => `(tactic| first
  | (apply head7 <;> (simp [String.toList_append]; done))
  | (apply head0 <;> (simp [String.toList_append]; done))
  | (apply head10 <;> (simp [String.toList_append]; done)))

/-- Face labels of a family all have two separating characters. -/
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
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;> head_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  head_tac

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

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 10) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · head_tac
  · head_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  head_tac

theorem oldLaunch_head : Head (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  head_tac

theorem portLabel_head : Head DRPString.portLabel := by
  simp only [DRPString.portLabel]
  head_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  head_tac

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
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]; try simp only []) <;> head_tac
  | downDown l =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    head_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> head_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    head_tac

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Q6StructuralProbeReader.Label) :
    Head (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell,
      Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]; try simp only []) <;> head_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell,
      Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> head_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    head_tac

theorem reset_namespace_head (l : String) :
    Head (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  head_tac

theorem reset_first_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> head_tac

theorem reset_final_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> head_tac

theorem reset_edge_head (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Head (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  head_tac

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
  cases a <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab]; try simp only []) <;> head_tac

theorem probe_reset_port_head (a : Q6StructuralProbeResetLN.Port) :
    Head (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only []); head_tac

theorem seal_port_head (a : Q6StructuralSealLN.Port) :
    Head (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; try simp only []); head_tac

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

end FLCZ10B

open FLCZ10B in
/-- **`.z10b` census field.** No face of any installed Z10B frame carries a
`SEED:` bond or a `c43-r1-DRP:` label: the installed face is a source-base
label (`R5LabelOwnershipR1Z10B.installed_sound`) followed by the frame suffix,
and every source-base label has two separating characters (`base_head`). -/
theorem z10b_foreign (j : Fin 4) :
    (r5Inventory.family (.z10b j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact (hz.append (FrozenFrames.suffix j)).not_XLabel

/-! ## The assembled census and BOARD I2 field 5 -/

/-- **The foreign label census on the native R5 inventory**, all 19 family
constructors other than `.seed` and `.drp _`. Conditional only on the two
generated-codebook facts `CBPCodebookNamespaced` (`.cbp`'s station branch) and
`Q6ECodebookStem` (`.q6e`); the other 17 fields are unconditional. -/
theorem foreignLabelCensus_native (hcbp : CBPCodebookNamespaced) (hq6e : Q6ECodebookStem) :
    ForeignLabelCensus := by
  intro f hs hd
  cases f with
  | bgate j => exact bgate_foreign j
  | bgateSide s j => exact bgateSide_foreign s j
  | cbp s => exact cbp_foreign hcbp s
  | cdprime j => exact cdprime_foreign j
  | drp j => exact absurd rfl (hd j)
  | f j => exact f_foreign j
  | fan s => exact fan_foreign s
  | fup s => exact fup_foreign s
  | leg j => exact leg_foreign j
  | originGate j => exact originGate_foreign j
  | originProbeRace j => exact originProbeRace_foreign j
  | originRetCd j => exact originRetCd_foreign j
  | originSeal j => exact originSeal_foreign j
  | q6d j => exact q6d_foreign j
  | q6eStitch j => exact q6eStitch_foreign j
  | q6e j => exact q6e_foreign hq6e j
  | race55 j => exact race55_foreign j
  | ret j => exact ret_foreign j
  | retSide s j => exact retSide_foreign s j
  | seed => exact absurd rfl hs
  | z10b j => exact z10b_foreign j

/-- **BOARD I2 field 5 (`seed_rooted`) on the native all-code data**, from the
two generated-codebook facts and the runtime premise `LaunchOnGate`: the label
census is `foreignLabelCensus_native`, everything else is
`seedRooted_native`. -/
theorem seedRooted_native' (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    (hcbp : CBPCodebookNamespaced) (hq6e : Q6ECodebookStem)
    (hlaunch : R5SeedRooted.LaunchOnGate
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator
      (presenter (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed
        scalePred decoder).simulator seedClosure)) :
    R5CommitLegal.SeedRooted
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).layout :=
  seedRooted_native code hcode hseed scalePred decoder
    (foreignLabelCensus_native hcbp hq6e) hlaunch

end Tile.Section4.Round3.R5SeedRootedNative

#print axioms Tile.Section4.Round3.R5SeedRootedNative.FLCZ10B.seed_head
#print axioms Tile.Section4.Round3.R5SeedRootedNative.FLCZ10B.drop_head
#print axioms Tile.Section4.Round3.R5SeedRootedNative.FLCZ10B.core_head
#print axioms Tile.Section4.Round3.R5SeedRootedNative.FLCZ10B.base_head
#print axioms Tile.Section4.Round3.R5SeedRootedNative.z10b_foreign
#print axioms Tile.Section4.Round3.R5SeedRootedNative.foreignLabelCensus_native
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seedRooted_native'
