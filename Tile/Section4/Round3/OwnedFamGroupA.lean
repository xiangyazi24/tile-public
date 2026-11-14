/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamHeads
import Tile.Section4.Round3.CensusA

/-!
# Stem grammars of ten catalogue families (owned law, group A)

For each of `bgate`, `bgateSide`, `cdprime`, `leg`, `fup`, `fan`, `originGate`, `originSeal`,
`originProbeRace`, `originRetCd` a literal stem list `P` and
`StemGrammar P (Inv.family k)`: every non-blank face label of the v7g family begins with a stem
of `P`.  Each grammar is read off the family's generator or its registry grammar
(`R5LabelOwnershipR1Gates`, `CDprimeSourceSpell`, `FupString.labelName`, `FanString.labelName`,
the `FamilyOriginE` tag); the proofs are the stem ports of `CensusA` /
`R5ForeignLabelCensus`.  The stems are head-set independent: separation from a consumer's head
set is one `decide` on the short literal lists (here: `HOdd`).

Literal tables met: `leg` (74 keys, through the existing `legFamily_prefix`) and the four
`originGate` tiles.  No stock is inspected.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads

/-- Generator form of a stem grammar of the v7g family `k`. -/
abbrev Gen (P : List String) (k : Fam) : Prop :=
  (r5Inventory.family k).FaceLabelsIn (fun _ l => StemIn P l)

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

/-! ## 1. The gates -/

/-- Stems of the ordinary gates: the RET input key and the BF launch. -/
def gateStems : List String := ["c43-r1-RET:ret[D,gate]", "c43-r1-BF"]

/-- Stems of the side gates: the side-tagged input, then the ordinary gate stems. -/
def gateSideStems : List String := "c43-r1-ret[D,gate]#side" :: gateStems

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : R5LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (FrozenFrames.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (FrozenBgateFrames.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ FrozenFrames.suffix j)) := by
      rw [hl]; simp [FrozenFrames.label, FrozenBgateFrames.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (R5LabelOwnershipR1Gates.installed_sound j i e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases R5LabelOwnershipR1Gates.installed_side_sound side outer i e l h with ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ FrozenFrames.suffix outer) := by
      rw [hl]
      unfold FrozenBgateSideFrames.inputLabel FrozenFrames.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

/-! ## 2. CDPRIME, LEG -/

def cdprimeStems : List String := ["c43-r1-RET:"]

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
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
    exact stemIn_head _ hl'

def legStems : List String := ["c43-word-"]

theorem leg_gen (j : Fin 4) : Gen legStems (.leg j) := by
  unfold Gen
  change (if j.val = 0 then FamiliesSmall.legFamily
    else FrozenFrameFamilies.frame .leg j).FaceLabelsIn _
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    intro i e l h
    obtain ⟨rest, hrest⟩ := R5SeedRootedNative.legFamily_prefix i e l h
    exact stemIn_head _ hrest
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
      exact stemIn_head _ hl'

/-! ## 3. FUP, FAN -/

def fupStems : List String := ["c43-r1-F"]

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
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
  exact stemIn_head _ hl'

def fanStems : List String := ["c43-r1-F", "c43-r1-B"]

section Fan

open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralSpelling

theorem fan_gen (side : Fin 4) : Gen fanStems (.fan side) := by
  intro i e l h
  change FrozenFrames.tile (FanString.outerFrame side)
    ((FanString.sourceFamily side).gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (FanString.ownFamily.gen i _).map (FanString.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases R5GateFibre.fan_labelName_sep side g with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact stemIn_head (rest ++ FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc])
  · exact stemIn_tail (stemIn_head (rest ++ FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc]))

end Fan

/-! ## 4. The ORIGIN_E families -/

def originTagStems : List String := ["WRITER_ORIGIN_E:"]

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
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
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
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
  exact stemIn_head _ hl'

/-- Stems of the seal tile: its two literal source labels. -/
def originSealStems : List String :=
  ["c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]",
   "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]"]

theorem originSeal_gen (j : Fin 4) : Gen originSealStems (.originSeal j) := by
  unfold Gen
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
    exact stemIn_head _ hl'
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact stemIn_tail (stemIn_head _ hl')

/-- Stems of the four literal origin gates. -/
def originGateStems : List String := ["WRITER_ORIGIN_E:", "c43-r1-BF"]

theorem originGate_gen (j : Fin 4) : Gen originGateStems (.originGate j) := by
  unfold Gen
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
       first
        | exact stemIn_of_prefix (p := "WRITER_ORIGIN_E:") (List.Mem.head _) (by decide)
        | exact stemIn_of_prefix (p := "c43-r1-BF") (List.Mem.tail _ (List.Mem.head _))
            (by decide))

/-! ## 5. The grammars, and separation from the odd Q6SER heads -/

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)
theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)
theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)
theorem leg_grammar (j : Fin 4) : StemGrammar legStems (Inv.family (.leg j)) :=
  grammar_of_gen (leg_gen j)
theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)
theorem fan_grammar (s : Fin 4) : StemGrammar fanStems (Inv.family (.fan s)) :=
  grammar_of_gen (fan_gen s)
theorem originGate_grammar (j : Fin 4) :
    StemGrammar originGateStems (Inv.family (.originGate j)) :=
  grammar_of_gen (originGate_gen j)
theorem originSeal_grammar (j : Fin 4) :
    StemGrammar originSealStems (Inv.family (.originSeal j)) :=
  grammar_of_gen (originSeal_gen j)
theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)
theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

theorem gateSide_sep_odd : ∀ p ∈ gateSideStems, Sep p HOdd := by decide
theorem gate_sep_odd : ∀ p ∈ gateStems, Sep p HOdd :=
  fun p hp => gateSide_sep_odd p (List.Mem.tail _ hp)
theorem cdprime_sep_odd : ∀ p ∈ cdprimeStems, Sep p HOdd := by decide
theorem leg_sep_odd : ∀ p ∈ legStems, Sep p HOdd := by decide
theorem fan_sep_odd : ∀ p ∈ fanStems, Sep p HOdd := by decide
theorem fup_sep_odd : ∀ p ∈ fupStems, Sep p HOdd :=
  fun p hp => fan_sep_odd p (by
    rcases List.mem_singleton.mp hp with rfl
    exact List.Mem.head _)
theorem originGate_sep_odd : ∀ p ∈ originGateStems, Sep p HOdd := by decide
theorem originSeal_sep_odd : ∀ p ∈ originSealStems, Sep p HOdd := by decide
theorem originTag_sep_odd : ∀ p ∈ originTagStems, Sep p HOdd := by decide

end Tile.Section4.Round3.OwnedFamGroupA

#print axioms Tile.Section4.Round3.OwnedFamGroupA.bgate_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.bgateSide_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.cdprime_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.leg_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.fup_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.fan_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.originGate_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.originSeal_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.originProbeRace_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.originRetCd_grammar
#print axioms Tile.Section4.Round3.OwnedFamGroupA.gateSide_sep_odd
#print axioms Tile.Section4.Round3.OwnedFamGroupA.originSeal_sep_odd
