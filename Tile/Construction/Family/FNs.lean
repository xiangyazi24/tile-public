/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Origin.Ns
import Tile.Construction.Family.FNsFrameZero
import Tile.Construction.Family.GateFibre

/-!
# Owners of the FUP and FAN namespaces in the whole U* stock

`HU = ["c43-r1-FUP"]` is the namespace of the FUP labels (and of the CBP `kFUP.1` handoffs);
`HA = ["c43-r1-FAN"]` that of the two FUP → FAN launch labels and of the FAN source labels.
This module shows, on any face of any tile of U\*
(`Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock`):

* `fupNs_owner`: a tile presenting an `HU` label is a FUP tile or a CBP tile of some side;
* `fanNs_owner`: a tile presenting an `HA` label is a FUP tile or a FAN tile of some side.

## Route

* **The joint namespace `H2 = HU ++ HA`** (`foreign_free`).  The eighteen catalogue families
  other than FUP, FAN, CBP are free of it: fifteen by their literal stem grammars
  (`OwnedFam*`, `Tile.Construction.Family.ProbeTailOwnForeign`), `.f` by the rooted walk
  `Tile.Construction.Family.FRoot.f_free_of`, `.q6e` by the structural source stems, `.z10b` by
  `Tile.Construction.Family.FNsFrameZero.z10b_ffree`.
* **Finer FAN and CBP grammars.**  Every FAN face begins `c43-r1-FAN` or `c43-r1-B`
  (`fan_labelName_fine`, the proof of `Tile.Construction.Family.GateFibre.fan_labelName_sep` keeping
  the `AN`), so FAN is free of `HU`; every CBP face has a stem of `cbpFine` (`c43-r1-B`,
  `c43-r1-FUP`, the two LFT handoff literals, `~CBP-invalid:`; the proof of
  `Tile.Construction.Family.OwnedFamCbp.cbp_grammar` keeping the `UP`), so CBP is free of `HA`.
* **U\* → U0** (`star_mem_U0`): an `H2` label has `c` at position 0 and `F` at position 7, so it
  is neither a fresh deposit label nor a seam fork label.

No `sorry`, `axiom` or `native_decide`; only literal stems are compared, no stock or generated
table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FNs

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)
open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The FUP namespace. -/
abbrev HU : List String := ["c43-r1-FUP"]

/-- The FAN namespace. -/
abbrev HA : List String := ["c43-r1-FAN"]

/-- Both. -/
abbrev H2 : List String := ["c43-r1-FUP", "c43-r1-FAN"]

theorem headIn_mono {H H' : List String} (hs : ∀ p ∈ H, p ∈ H') {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

theorem hu_h2 {ℓ : String} (h : HeadIn HU ℓ) : HeadIn H2 ℓ :=
  headIn_mono (by decide) h

theorem ha_h2 {ℓ : String} (h : HeadIn HA ℓ) : HeadIn H2 ℓ :=
  headIn_mono (by decide) h

/-! ## 1. The catalogue families other than FUP, FAN, CBP -/

theorem free_of_fli {Ns : String → Prop} {F : Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ Ns l)) : Free Ns F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p H2 := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p H2 := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p H2 := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p H2 := by decide
private theorem stitchStems_sep : ∀ p ∈ stitchStems, Sep p H2 := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p H2 := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p H2 := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p H2 := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p H2 := by decide
private theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p H2 := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p H2 := by decide
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p H2 := by decide
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p H2 := by decide
private theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p H2 := by decide

/-- The six coarse F roots separate from both namespaces. -/
theorem fRoots_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p H2 := by decide

/-- The literal stems of the structural Q6E source separate from both namespaces. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) H2 := by decide

theorem h2_heads : ∀ p ∈ H2, Tile.Construction.Family.FNsFrameZero.gList <+: p.toList := by decide

/-- The three families that may carry an `H2` label. -/
def Owner : Fam → Prop
  | .fup _ | .fan _ | .cbp _ => True
  | _ => False

/-- **The eighteen other catalogue families carry no `H2` label**, every frame and side. -/
theorem foreign_free (k : Fam) (hk : ¬ Owner k) : Free (HeadIn H2) (Inv.family k) := by
  cases k with
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact free_of_stemGrammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact (hk trivial).elim
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact free_of_stemGrammar (drp_grammar j) drpStems_sep
  | f j => exact Tile.Construction.Family.FRoot.f_free_of fRoots_sep j
  | fan s => exact (hk trivial).elim
  | fup s => exact (hk trivial).elim
  | leg j => exact free_of_stemGrammar (leg_grammar j) legStems_sep
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) originGateStems_sep
  | originProbeRace j =>
    exact free_of_stemGrammar (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) originSealStems_sep
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) stitchStems_sep
  | q6e j =>
    apply free_of_fli
    intro i e l h
    change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
    obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
    exact not_headIn_of_sep (q6eStems_sep p hp)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) race55Stems_sep
  | ret j => exact free_of_stemGrammar (ret_grammar j) retStems_sep
  | retSide s j => exact free_of_stemGrammar (retSide_grammar s j) strippedStems_sep
  | seed => exact free_of_stemGrammar seed_grammar seedStems_sep
  | z10b j =>
    intro x hx d ℓ hℓ
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
    exact Tile.Construction.Family.FNsFrameZero.z10b_ffree h2_heads j i d ℓ hℓ

/-! ## 2. FAN: every face begins `c43-r1-FAN` or `c43-r1-B` -/

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Seed.RootedNative (fan_spell_pre replace_hit replace_keep)

/-- The proof of `Tile.Construction.Family.GateFibre.fan_labelName_sep`, keeping `AN` in the first
branch. -/
theorem fan_labelName_fine (side : Fin 4) (g : Label) :
    (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-FAN" ++ rest) ∨
      (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-B" ++ rest) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-FAN" ++ (toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-FAN" (toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact Or.inl ⟨_, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact Or.inr ⟨_, rfl⟩

/-- The fine FAN stems. -/
def fanFine : List String := ["c43-r1-FAN", "c43-r1-B"]

theorem fan_fine_gen (side : Fin 4) : Gen fanFine (.fan side) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases fan_labelName_fine side g with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc])
  · exact stemIn_tail (stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]))

theorem fan_fine_grammar (s : Fin 4) : StemGrammar fanFine (Inv.family (.fan s)) :=
  grammar_of_gen (fan_fine_gen s)

theorem fanFine_sep : ∀ p ∈ fanFine, Sep p HU := by decide

/-- **FAN carries no FUP-namespace label.** -/
theorem fan_free_HU (s : Fin 4) : Free (HeadIn HU) (Inv.family (.fan s)) :=
  free_of_stemGrammar (fan_fine_grammar s) fanFine_sep

end Fan

/-! ## 3. CBP: every face has a stem of `cbpFine` -/

section Cbp

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Seed.RootedNative

/-- The fine CBP stems. -/
def cbpFine : List String :=
  ["c43-r1-B", "c43-r1-FUP", "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]",
   "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]", "~CBP-invalid:"]

abbrev SF (l : String) : Prop := StemIn cbpFine l

/-- The proof of `Tile.Construction.Family.OwnedFamCbp.cbp_sideSpell_stem`, keeping `UP`. -/
theorem cbp_sideSpell_fine (d : Fin 4) (x : String) (hx : CBPNative x) :
    SF (sideSpell d x) := by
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
    exact stemIn_head t2 rfl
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
        "c43-r1-FUP" ++ (toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact stemIn_tail (stemIn_head _ rfl)
  all_goals
    exact lit_two_replace' _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem cbp_invalid_fine (d : Fin 4) (n : Nat) :
    SF (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, by decide, t2, rfl⟩

/-- **Station branch.** -/
theorem cbp_spell_fine (d : Fin 4) (l : Bool × Tile.Construction.Select.Select.Label) :
    SF (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_fine d l.2.1
  | some x =>
    exact cbp_sideSpell_fine d x
      (cbp_native_class Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced l.1
          l.2 x h)

/-- **Route branch.** -/
theorem cbp_route_fine (side : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e l) : SF l := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  have hMergeFUP : ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" := by decide
  have hB : ("c43-r1-BF" : String) = "c43-r1-B" ++ "F" := by decide
  obtain ⟨parity, key, p, _, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    unfold Tile.Construction.Family.SelectKeyedRoute.spell at hl
    cases key with
    | align =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hB, String.append_assoc] at hl'
      exact stemIn_head _ hl'
    | pace =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hB, String.append_assoc] at hl'
      exact stemIn_head _ hl'
    | fup =>
      have hl' : l = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeFUP]
        simp [String.append_assoc]
      exact stemIn_tail (stemIn_head _ hl')
    | bterm =>
      have hl' : l = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl']
      cases parity <;> exact Tile.Construction.Family.OwnedFamCbp.stemIn_of_any (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hB, String.append_assoc] at hl'
    exact stemIn_head _ hl'

/-- **CBP**: every face label has a stem of `cbpFine`. -/
theorem cbp_fine_grammar (side : Fin 4) : StemGrammar cbpFine (Inv.family (.cbp side)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨s, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  apply stemIn_frame
  rcases hs with ⟨_, g, _, rfl⟩ | hs
  · exact cbp_spell_fine side g
  · exact cbp_route_fine side _ s hs

theorem cbpFine_sep : ∀ p ∈ cbpFine, Sep p HA := by decide

/-- **CBP carries no FAN-namespace label.** -/
theorem cbp_free_HA (s : Fin 4) : Free (HeadIn HA) (Inv.family (.cbp s)) :=
  free_of_stemGrammar (cbp_fine_grammar s) cbpFine_sep

end Cbp

/-! ## 4. From U* to U0 -/

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-- An `H2` label has `c` first and `F` at position 7. -/
theorem h2_chars {l : String} (h : HeadIn H2 l) :
    l.toList[0]? = some 'c' ∧ l.toList[7]? = some 'F' := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨t, ht⟩ := (h2_heads p hp).trans hpre
  rw [← ht]
  exact ⟨rfl, rfl⟩

/-- An `H2` label is not a fresh-deposit or seam-fork label. -/
theorem not_foreignHead {l : String} (h : HeadIn H2 l) : ¬ Tile.Construction.Race.Labels.ForeignHead
    l := by
  obtain ⟨h0, h7⟩ := h2_chars h
  rintro (h' | h' | h' | ⟨h', -⟩)
  · rw [h0] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)
  · rw [h7] at h'; exact absurd (Option.some.inj h') (by decide)

/-- **A U\* tile presenting an `H2` label is a U0 tile.** -/
theorem star_mem_U0 (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn H2 L) :
    B ∈ r5Inventory.stock := by
  have hseam := Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e L
    (fun u hu he => not_foreignHead hL (Tile.Construction.Race.Labels.N_foreign u hu e L he))
    (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hB, hBe⟩)
  obtain ⟨hs, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff B).mp hs with
      ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact h0
  · exfalso
    have hl := Tile.Construction.Race.Labels.seamFork_foreign j p e L (by rw [hface]; simp)
    obtain ⟨-, h7⟩ := h2_chars hL
    rcases hl with h | h | ⟨h, -⟩ <;> rw [h7] at h <;> exact absurd (Option.some.inj h) (by decide)

end Star

/-! ## 5. The owners -/

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

/-- A U\* tile presenting an `H2` label is a FUP, FAN or CBP tile. -/
theorem h2_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn H2 L) :
    ∃ k, Owner k ∧ B ∈ (Inv.family k).stock := by
  obtain ⟨k, i, rfl⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp
      (star_mem_U0 _ hB e L hBe hL)
  have hk := Tile.Construction.Family.Family.gen_mem_stock _ i
  by_cases ho : Owner k
  · exact ⟨k, ho, hk⟩
  · exact (foreign_free k ho _ hk e L hBe hL).elim

/-- **Every U\* tile presenting a FUP-namespace label, on any face, is a FUP or a CBP tile.** -/
theorem fupNs_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn HU L) :
    (∃ s, B ∈ (Inv.family (.fup s)).stock) ∨ (∃ s, B ∈ (Inv.family (.cbp s)).stock) := by
  obtain ⟨k, ho, hk⟩ := h2_owner B hB e L hBe (hu_h2 hL)
  cases k with
  | fup s => exact Or.inl ⟨s, hk⟩
  | cbp s => exact Or.inr ⟨s, hk⟩
  | fan s => exact (fan_free_HU s B hk e L hBe hL).elim
  | _ => exact ho.elim

/-- **Every U\* tile presenting a FAN-namespace label, on any face, is a FUP or a FAN tile.** -/
theorem fanNs_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : HeadIn HA L) :
    (∃ s, B ∈ (Inv.family (.fup s)).stock) ∨ (∃ s, B ∈ (Inv.family (.fan s)).stock) := by
  obtain ⟨k, ho, hk⟩ := h2_owner B hB e L hBe (ha_h2 hL)
  cases k with
  | fup s => exact Or.inl ⟨s, hk⟩
  | fan s => exact Or.inr ⟨s, hk⟩
  | cbp s => exact (cbp_free_HA s B hk e L hBe hL).elim
  | _ => exact ho.elim

end Tile.Construction.Family.FNs

#print axioms Tile.Construction.Family.FNs.foreign_free
#print axioms Tile.Construction.Family.FNs.fan_free_HU
#print axioms Tile.Construction.Family.FNs.cbp_free_HA
#print axioms Tile.Construction.Family.FNs.star_mem_U0
#print axioms Tile.Construction.Family.FNs.fupNs_owner
#print axioms Tile.Construction.Family.FNs.fanNs_owner
