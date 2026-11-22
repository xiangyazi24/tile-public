/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.GateFibre2
public import Tile.Construction.Return.RetLabels

@[expose] public section


/-!
# the source analysis (3/7): the RET-namespace census, part A — stems and the small families

The ownership facts of the G2 board (`RetOwned`, `CdOwned`) need: no installed family
other than the RET families, RACE55 and the side gates carries a label of the RET
namespace `c43-r1-ret[` on any face.  This is the gate census of
`Tile.Construction.Family.GateFibre` (`c43-r1-ret[D,gate]#side`) re-aimed at the 11-character
namespace head: a literal stem separates when it is prefix-incomparable with `c43-r1-ret[` (`Sep`),
and a label beginning with a separating stem is not in the namespace (`Stem.not_retNs`,
`not_retNs_of_take`).  Every family lemma below reads its labels off the source
generator through the already-proved registry grammars; no stock is inspected.

This part: the stem machinery and `.bgate`, `.cdprime`, `.leg`, `.q6d`, `.fup`, the four
`ORIGIN_E` families, `.q6eStitch` and `.fan` (`RetFree`).  Parts B and F cover `.z10b`,
`.seed`, `.drp`, `.cbp`, `.q6e` and `.f`.  The RET families, RACE55 and `.bgateSide` are
the owners and are handled face-aware in `Owners`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.CensusA

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (replace_keep replace_hit NoStartIn)
open Tile.Construction.Return.RetLabels (RetNs)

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
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : ¬ RetNs l := by
  rcases h with hl | hl
  · exact not_retNs_of_take (p := "c43-r1-RET:ret[D,gate]")
      (rest := Tile.Construction.Frames.Frozen.suffix j)
      (by rw [hl]; rfl) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

theorem bgate_free (j : Fin 4) : RetFree (.bgate j) := by
  intro i e l h
  exact gates_allows_off j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e
      l h)

theorem cdprime_free (j : Fin 4) : RetFree (.cdprime j) := by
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
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

theorem leg_free (j : Fin 4) : RetFree (.leg j) := by
  unfold RetFree
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .leg j).FaceLabelsIn _
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    intro i e l h
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.legFamily_prefix i e l h
    exact not_retNs_of_take hrest 5 (by decide) (by decide) (by decide)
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
      exact not_retNs_of_take hl' 5 (by decide) (by decide) (by decide)

theorem q6d_free (j : Fin 4) : RetFree (.q6d j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound
      j i e l h
  obtain ⟨p, hp⟩ := hx
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp [String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp [String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem fup_free (side : Fin 4) : RetFree (.fup side) := by
  unfold RetFree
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
  exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_free (j : Fin 4) : RetFree (.originProbeRace j) := by
  unfold RetFree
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
  exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_free (j : Fin 4) : RetFree (.originRetCd j) := by
  unfold RetFree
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
  exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

theorem originSeal_free (j : Fin 4) : RetFree (.originSeal j) := by
  unfold RetFree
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
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact not_retNs_of_take hl' 1 (by decide) (by decide) (by decide)

theorem originGate_free (j : Fin 4) : RetFree (.originGate j) := by
  unfold RetFree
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
       exact not_retNs_of_take (rest := "") (by rw [String.append_empty]) 8 (by decide)
         (by decide) (by decide))

theorem q6eStitch_free (j : Fin 4) : RetFree (.q6eStitch j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rcases Tile.Construction.Family.GateFibre.q6eStitch_source_sep _ x hx with rfl | ⟨rest, hrest⟩
  · have hl' : l = "c43-r1-reset-start[e,Q6SER-complete]" ++
      Tile.Construction.Frames.Frozen.suffix j := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
    exact not_retNs_of_take hl' 10 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-Q" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact not_retNs_of_take hl' 8 (by decide) (by decide) (by decide)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem fan_free (side : Fin 4) : RetFree (.fan side) := by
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
  · exact not_retNs_of_take (p := "c43-r1-F") (rest := rest ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]) 8 (by decide)
          (by decide)
      (by decide)
  · exact not_retNs_of_take (p := "c43-r1-B") (rest := rest ++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame side))
      (by rw [Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]) 8 (by decide)
          (by decide)
      (by decide)

end Fan

end Tile.Construction.Family.CensusA

#print axioms Tile.Construction.Family.CensusA.bgate_free
#print axioms Tile.Construction.Family.CensusA.cdprime_free
#print axioms Tile.Construction.Family.CensusA.leg_free
#print axioms Tile.Construction.Family.CensusA.q6d_free
#print axioms Tile.Construction.Family.CensusA.fup_free
#print axioms Tile.Construction.Family.CensusA.originProbeRace_free
#print axioms Tile.Construction.Family.CensusA.originRetCd_free
#print axioms Tile.Construction.Family.CensusA.originSeal_free
#print axioms Tile.Construction.Family.CensusA.originGate_free
#print axioms Tile.Construction.Family.CensusA.q6eStitch_free
#print axioms Tile.Construction.Family.CensusA.fan_free
