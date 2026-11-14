/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5GateFibre2
public import Tile.Section4.Round3.RetLabels

@[expose] public section


/-!
# the source analysis (3/7): the RET-namespace census, part A — stems and the small families

The ownership facts of the G2 board (`RetOwned`, `CdOwned`) need: no installed family
other than the RET families, RACE55 and the side gates carries a label of the RET
namespace `c43-r1-ret[` on any face.  This is the gate census of `R5GateFibre`
(`c43-r1-ret[D,gate]#side`) re-aimed at the 11-character namespace head: a literal
stem separates when it is prefix-incomparable with `c43-r1-ret[` (`Sep`), and a label
beginning with a separating stem is not in the namespace (`Stem.not_retNs`,
`not_retNs_of_take`).  Every family lemma below reads its labels off the source
generator through the already-proved registry grammars; no stock is inspected.

This part: the stem machinery and `.bgate`, `.cdprime`, `.leg`, `.q6d`, `.fup`, the four
`ORIGIN_E` families, `.q6eStitch` and `.fan` (`RetFree`).  Parts B and F cover `.z10b`,
`.seed`, `.drp`, `.cbp`, `.q6e` and `.f`.  The RET families, RACE55 and `.bgateSide` are
the owners and are handled face-aware in `Owners`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CensusA

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5SeedRootedNative (replace_keep replace_hit NoStartIn)
open Tile.Section4.Round3.RetLabels (RetNs)

/-! ## 0. Separating stems for the RET namespace -/

/-- The namespace head as a character list. -/
abbrev gStem : List Char := ("c43-r1-ret[" : String).toList

/-- A literal stem `p` separates from the RET namespace. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_retNs_of_sep {p rest : String} (hp : Sep p) : ¬ RetNs (p ++ rest) := by
  obtain ⟨-, hD1, hD2⟩ := hp
  intro h
  unfold RetNs at h
  rw [String.toList_append] at h
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.not_retNs {ℓ : String} (h : Stem ℓ) : ¬ RetNs ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_retNs_of_sep hp

theorem str_toString (s : String) : toString s = s := rfl

macro "gstem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by decide) | apply Stem.append))

/-- **Take-prefix separation.** A label `p ++ rest` whose stem differs from the namespace head
in its first `n` characters is outside the namespace. -/
theorem not_retNs_of_take {l p rest : String} (hl : l = p ++ rest) (n : ℕ)
    (hn1 : n ≤ p.toList.length) (hn2 : n ≤ gStem.length)
    (hd : p.toList.take n ≠ gStem.take n) : ¬ RetNs l := by
  intro h
  apply hd
  unfold RetNs at h
  obtain ⟨t, ht⟩ := h
  have h1 : l.toList.take n = p.toList.take n := by
    rw [hl, String.toList_append, List.take_append_of_le_length hn1]
  have h2 : l.toList.take n = gStem.take n := by
    rw [← ht, List.take_append_of_le_length hn2]
  rw [← h1, h2]

/-- A family carries no RET-namespace label on any face. -/
def RetFree (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn (fun _ l => ¬ RetNs l)

/-! ## 1. The gates, CDPRIME, LEG, Q6D, FUP, the ORIGIN_E families, Q6ESTITCH, FAN -/

/-- Every gate-grammar label (the RET input `c43-r1-RET:ret[D,gate]` or a BF launch) is off. -/
theorem gates_allows_off (j : Fin 4) (e : Direction 3) (l : String)
    (h : R5LabelOwnershipR1Gates.allows j e l) : ¬ RetNs l := by
  rcases h with hl | hl
  · exact not_retNs_of_take (p := "c43-r1-RET:ret[D,gate]") (rest := FrozenFrames.suffix j)
      (by rw [hl]; rfl) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString (FrozenBgateFrames.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ FrozenFrames.suffix j)) := by
      rw [hl]; simp [FrozenFrames.label, FrozenBgateFrames.bfLaunch, String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

theorem bgate_free (j : Fin 4) : RetFree (.bgate j) := by
  intro i e l h
  exact gates_allows_off j e l (R5LabelOwnershipR1Gates.installed_sound j i e l h)

theorem cdprime_free (j : Fin 4) : RetFree (.cdprime j) := by
  intro i e l h
  change FrozenFrames.tile j (CDprimeString.base.gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  cases hs : CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : FrozenFrames.label j x = l := by simpa [hs] using h
    change CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x hs
    obtain ⟨rest, hrest⟩ := R5SeedRootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [← hl, FrozenFrames.label, ← hp, hrest, String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

theorem leg_free (j : Fin 4) : RetFree (.leg j) := by
  unfold RetFree
  change (if j.val = 0 then FamiliesSmall.legFamily
    else FrozenFrameFamilies.frame .leg j).FaceLabelsIn _
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    intro i e l h
    obtain ⟨rest, hrest⟩ := R5SeedRootedNative.legFamily_prefix i e l h
    exact not_retNs_of_take hrest 5 (by decide) (by decide) (by decide)
  · rw [if_neg hj]
    intro i e l h
    change FrozenFrames.tile j (FamiliesSmall.legFamily.gen i) e = some l at h
    rw [FrozenFrames.tile_apply] at h
    cases hs : FamiliesSmall.legFamily.gen i
        ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some x =>
      have hl : FrozenFrames.label j x = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := R5SeedRootedNative.legFamily_prefix i _ x hs
      have hl' : l = "c43-word-" ++ (rest ++ FrozenFrames.suffix j) := by
        rw [← hl, FrozenFrames.label, hrest, String.append_assoc]
      exact not_retNs_of_take hl' 5 (by decide) (by decide) (by decide)

theorem q6d_free (j : Fin 4) : RetFree (.q6d j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i e l h
  obtain ⟨p, hp⟩ := hx
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
            Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
              Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase]
      simp [String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
            Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
              Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase]
      simp [String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem fup_free (side : Fin 4) : RetFree (.fup side) := by
  unfold RetFree
  change (FupString.family side).FaceLabelsIn _
  rw [show FupString.family side =
      FrozenFrames.family (FupString.outerFrame side) (FupString.sourceFamily side) from rfl,
    show FupString.sourceFamily side =
      FupRestrict.fupFamily.map (GlueLift.liftTile (FupString.labelName side)) from rfl]
  intro i e l h
  simp only [FrozenFrames.family, Family.map, Function.comp_apply, FrozenFrames.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := R5SeedRootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ FrozenFrames.suffix (FupString.outerFrame side)) := by
    rw [← hk]
    unfold FrozenFrames.label
    rw [hrest, String.append_assoc]
  exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_free (j : Fin 4) : RetFree (.originProbeRace j) := by
  unfold RetFree
  change (FamilyOriginE.probeRace j).FaceLabelsIn _
  rw [FamilyOriginE.probeRace_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [FamilyOriginE.taggedFamily, Family.map, Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_free (j : Fin 4) : RetFree (.originRetCd j) := by
  unfold RetFree
  change (FamilyOriginE.retCd j).FaceLabelsIn _
  rw [FamilyOriginE.retCd_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

theorem originSeal_free (j : Fin 4) : RetFree (.originSeal j) := by
  unfold RetFree
  change (FamilyOriginE.sealFamily j).FaceLabelsIn _
  intro i e l h
  have hmem : (FamilyOriginE.sealFamily j).gen i ∈ (FamilyOriginE.sealFamily j).stock :=
    Family.gen_mem_stock _ i
  have heq : (FamilyOriginE.sealFamily j).gen i = FamilyOriginE.rotate j FamilyOriginE.seal0 := by
    simp only [FamilyOriginE.sealFamily, Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [FamilyOriginE.seal0, FamilyOriginE.mk] at hx
  split_ifs at hx <;> simp only [reduceCtorEq, Option.some.injEq] at hx <;> subst hx
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

theorem originGate_free (j : Fin 4) : RetFree (.originGate j) := by
  unfold RetFree
  change (FamilyOriginE.gate j).FaceLabelsIn _
  intro i e l h
  have hmem : (FamilyOriginE.gate j).gen i ∈ (FamilyOriginE.gate j).stock :=
    Family.gen_mem_stock _ i
  have heq : (FamilyOriginE.gate j).gen i = FamilyOriginE.gateTile j := by
    simp only [FamilyOriginE.gate, Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  fin_cases j <;>
    (simp only [FamilyOriginE.gateTile, FamilyOriginE.mk] at h
     split_ifs at h <;>
       simp only [reduceCtorEq, Option.some.injEq] at h <;>
       subst h <;>
       exact not_retNs_of_take (rest := "") (by rw [String.append_empty]) 8 (by decide)
         (by decide) (by decide))

theorem q6eStitch_free (j : Fin 4) : RetFree (.q6eStitch j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := R5LabelOwnershipR1Q6EStitch.installed_sound j i e l h
  rcases R5GateFibre.q6eStitch_source_sep _ x hx with rfl | ⟨rest, hrest⟩
  · have hl' : l = "c43-r1-reset-start[e,Q6SER-complete]" ++ FrozenFrames.suffix j := by
      rw [hl, FrozenFrames.label]
    exact not_retNs_of_take hl' 10 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-Q" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label, hrest, String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

section Fan

open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralSpelling

theorem fan_free (side : Fin 4) : RetFree (.fan side) := by
  intro i e l h
  change FrozenFrames.tile (FanString.outerFrame side)
    ((FanString.sourceFamily side).gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (FanString.ownFamily.gen i _).map (FanString.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases R5GateFibre.fan_labelName_sep side g with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact not_retNs_of_take (p := "c43-r1-F") (rest := rest ++
      FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc]) 8 (by decide) (by decide)
      (by decide)
  · exact not_retNs_of_take (p := "c43-r1-B") (rest := rest ++
      FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc]) 8 (by decide) (by decide)
      (by decide)

end Fan

end Tile.Section4.Round3.CensusA

#print axioms Tile.Section4.Round3.CensusA.bgate_free
#print axioms Tile.Section4.Round3.CensusA.cdprime_free
#print axioms Tile.Section4.Round3.CensusA.leg_free
#print axioms Tile.Section4.Round3.CensusA.q6d_free
#print axioms Tile.Section4.Round3.CensusA.fup_free
#print axioms Tile.Section4.Round3.CensusA.originProbeRace_free
#print axioms Tile.Section4.Round3.CensusA.originRetCd_free
#print axioms Tile.Section4.Round3.CensusA.originSeal_free
#print axioms Tile.Section4.Round3.CensusA.originGate_free
#print axioms Tile.Section4.Round3.CensusA.q6eStitch_free
#print axioms Tile.Section4.Round3.CensusA.fan_free
