/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamHeads
import Tile.Construction.Family.CensusA

/-!
# Stem grammars of ten catalogue families (owned law, group A)

For each of `bgate`, `bgateSide`, `cdprime`, `leg`, `fup`, `fan`, `originGate`, `originSeal`,
`originProbeRace`, `originRetCd` a literal stem list `P` and
`StemGrammar P (Inv.family k)`: every non-blank face label of the v7g family begins with a stem
of `P`.  Each grammar is read off the family's generator or its registry grammar
(`Tile.Construction.Labels.LabelOwnershipR1Gates`, `Tile.Construction.Labels.CDprimeSourceSpell`,
`Tile.Construction.Passes.Fup.String.labelName`, `Tile.Construction.Passes.Fan.String.labelName`,
the `Tile.Construction.Family.OriginE` tag); the proofs are the stem ports of
`Tile.Construction.Family.CensusA` / `Tile.Construction.Seed.ForeignLabelCensus`.  The stems are
head-set independent: separation from a consumer's head set is one `decide` on the short literal
lists (here: `HOdd`).

Literal tables met: `leg` (74 keys, through the existing `legFamily_prefix`) and the four
`originGate` tiles.  No stock is inspected.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads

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
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

/-! ## 2. CDPRIME, LEG -/

def cdprimeStems : List String := ["c43-r1-RET:"]

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

def legStems : List String := ["c43-word-"]

theorem leg_gen (j : Fin 4) : Gen legStems (.leg j) := by
  unfold Gen
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg j).FaceLabelsIn _
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    intro i e l h
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i e l h
    exact stemIn_head _ hrest
  · rw [if_neg hj]
    intro i e l h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i) e = some l at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i
        ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some x =>
      have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i _ x hs
      have hl' : l = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      exact stemIn_head _ hl'

/-! ## 3. FUP, FAN -/

def fupStems : List String := ["c43-r1-F"]

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

def fanStems : List String := ["c43-r1-F", "c43-r1-B"]

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem fan_gen (side : Fin 4) : Gen fanStems (.fan side) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases Tile.Construction.Family.GateFibre.fan_labelName_sep side g with
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc])
  · exact stemIn_tail (stemIn_head (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]))

end Fan

/-! ## 4. The ORIGIN_E families -/

def originTagStems : List String := ["WRITER_ORIGIN_E:"]

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

/-- Stems of the seal tile: its two literal source labels. -/
def originSealStems : List String :=
  ["c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]",
   "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]"]

theorem originSeal_gen (j : Fin 4) : Gen originSealStems (.originSeal j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.sealFamily j).FaceLabelsIn _
  intro i e l h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hx
  split_ifs at hx <;> simp only [reduceCtorEq, Option.some.injEq] at hx <;> subst hx
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact stemIn_head _ hl'
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact stemIn_tail (stemIn_head _ hl')

/-- Stems of the four literal origin gates. -/
def originGateStems : List String := ["WRITER_ORIGIN_E:", "c43-r1-BF"]

theorem originGate_gen (j : Fin 4) : Gen originGateStems (.originGate j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.gate j).FaceLabelsIn _
  intro i e l h
  have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈
      (Tile.Construction.Family.OriginE.gate j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.gate j).gen i =
      Tile.Construction.Family.OriginE.gateTile j := by
    simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  fin_cases j <;>
    (simp only [Tile.Construction.Family.OriginE.gateTile, Tile.Construction.Family.OriginE.mk] at h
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

end Tile.Construction.Family.OwnedFamGroupA

#print axioms Tile.Construction.Family.OwnedFamGroupA.bgate_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.leg_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.fup_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.fan_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.originGate_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar
#print axioms Tile.Construction.Family.OwnedFamGroupA.gateSide_sep_odd
#print axioms Tile.Construction.Family.OwnedFamGroupA.originSeal_sep_odd
