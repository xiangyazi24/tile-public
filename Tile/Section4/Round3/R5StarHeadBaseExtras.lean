/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStationRoute
public import Tile.Section4.Round3.Q6StructuralSpelling
public import Tile.Section4.U4.Z10BStructuralSeed
public import Tile.Section4.U4.Z10BStructuralReaderDrop

@[expose] public section


/-!
# All-face LN0 exclusions for the seed and DROP parts of Z10B


These exclusions hold for every Q6 state, with the actual tail wrapper in
`lnPort`, so in particular they apply to the odd HEAD LN0 port.

The seed proof follows its four source summands and the LEG face grammar.
The DROP proof instantiates the existing relabel/shear and private-map
exclusion theorems with literal-prefix separation. It does not evaluate
the writer occurrence lists, generated stocks, or catalog.

No Lean process
was invoked while preparing it.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadBaseExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Q6StructuralState Q6StructuralSpelling Q6StructuralStationRoute

/-- Read inside a fixed prefix without reducing its symbolic suffix. -/
private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem down_char0 (l : Q6StructuralReader.Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by simp)] <;> rfl

/-- Association is done once, before any character observation. -/
private theorem ln_prefix (s : State) :
    labelSpell (.north (.ln true s 0)) =
      "c43-r1-north[north17[base,ln[" ++
        (paritySpell true ++ "," ++ stateSpell true s ++ "," ++
          toString (0 : Fin 2).val ++ "]" ++ "]]") := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from rfl]
  simp only [String.append_assoc]

private theorem ln_char0 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[0]? = some 'c' := by
  rw [ln_prefix, prefix_char 0 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  rw [ln_prefix, prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

private theorem ln_char27 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[27]? = some 'n' := by
  rw [ln_prefix, prefix_char 27 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

/-- An LN0 spelling starts with either the raw north namespace or the
actual double-down wrapper. A different first character excludes both. -/
private theorem first_ne_ln (g : String)
    (hc : g.toList[0]? ≠ some 'c') (hz : g.toList[0]? ≠ some 'z')
    (s : State) : g ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [down_char0] at h
    exact hz h
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [ln_char0] at h
    exact hc h

/-- Within a c-namespace, character seven distinguishes the raw north
spelling; character zero independently excludes the wrapped spelling. -/
private theorem c_namespace_ne_ln (g : String)
    (hc : g.toList[0]? = some 'c') (hn : g.toList[7]? ≠ some 'n')
    (s : State) : g ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [hc, down_char0] at h
    cases h
  · have h := congrArg (fun text : String => text.toList[7]?) he
    rw [ln_char7] at h
    exact hn h

private theorem leg_spell_ne_ln (l : LegStructuralSource.Label) (s : State) :
    LegStructuralSource.spell l ≠ labelSpell (lnPort s) := by
  apply c_namespace_ne_ln <;>
    cases l <;> (try (rename_i b; cases b)) <;>
    simp [LegStructuralSource.spell, String.toList_append]

private theorem private_prefix_ne_ln (s : State) (g : String) :
    "DRP7_Q6SER_PRIVATE:" ++ g ≠ labelSpell (lnPort s) := by
  apply first_ne_ln <;> simp [String.toList_append]

private theorem root_glue_ne_ln (s : State) :
    Z10BStructuralSeed.privateRootGlue ≠ labelSpell (lnPort s) := by
  exact private_prefix_ne_ln s _

/-- Every face of an actual seed source tile excludes the LN0 spelling.
Support and controller membership is inverted structurally; neither the
support masks nor the physical stock is enumerated. -/
theorem seed_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralSeed.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hleg (r : LegStructuralSource.Role)
      (h : LegStructuralSource.tile r e = some (labelSpell (lnPort s))) : False := by
    obtain ⟨l, hl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_spell_ne_ln l s hl.symm
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock t).mp hs
    exact hleg r hf
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hf
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst t
    unfold Z10BStructuralSeed.predecessorTile FamiliesSmall.mk at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    exact leg_spell_ne_ln .predecessor s hf
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst t
    unfold Z10BStructuralSeed.rootTile FamiliesSmall.mk at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    exact root_glue_ne_ln s hf

/-- Empty LN0 fibre on every seed face, including HEAD as s = .head. -/
theorem seed_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralSeed.family.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  exact seed_ln_no_receiver s e t hs hf

private theorem drop_prefix_ne_ln (s : State) (g : String) :
    Q6StructuralDropSource.prefixLabel "DRP7" g ≠ labelSpell (lnPort s) := by
  unfold Q6StructuralDropSource.prefixLabel
  split_ifs
  · apply c_namespace_ne_ln <;> simp [String.toList_append]
  · apply first_ne_ln <;> simp [String.toList_append]

private theorem drop_bridge_ne_ln (s : State) (g : String) (k : Nat) :
    Q6StructuralDropSource.bridgeLabel g k ≠ labelSpell (lnPort s) := by
  apply first_ne_ln <;>
    simp [Q6StructuralDropSource.bridgeLabel, String.toList_append]

private theorem old_launch_ne_ln (s : State) :
    DRPString.oldLaunch false ≠ labelSpell (lnPort s) := by
  apply c_namespace_ne_ln <;> simp [DRPString.oldLaunch, String.toList_append]

/-- The private writer preserves an odd HEAD LO3 launch. In the raw case
LO versus LN differs at character 27; in the wrapped case character zero
already separates the labels. -/
private theorem public_launch_ne_ln (s : State) :
    DRPString.portLabel ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [down_char0] at h
    change some 'c' = some 'z' at h
    cases h
  · have h := congrArg (fun text : String => text.toList[27]?) he
    rw [ln_char27] at h
    change some 'o' = some 'n' at h
    cases h

/-- The public writer's relabel/shear grammar excludes LN0 on every face. -/
theorem old_drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralDrop.oldFamily.fibre e (some (labelSpell (lnPort s))) = ∅ :=
  Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint _ e
    (drop_prefix_ne_ln s) (drop_bridge_ne_ln s) (old_launch_ne_ln s)

/-- The private writer's preserved launch and private namespace both
exclude LN0, without evaluating its source word or occurrence list. -/
theorem private_drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralDrop.privateFamily.fibre e (some (labelSpell (lnPort s))) = ∅ :=
  Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint _ e
    (public_launch_ne_ln s) (private_prefix_ne_ln s)

/-- Both actual DROP writers have empty LN0 fibre on every face. -/
theorem drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Z10BStructuralDrop.family.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  simp [Z10BStructuralDrop.family, Family.fibre_union,
    old_drop_ln_fibre_empty, private_drop_ln_fibre_empty]

/-- Pointwise form of the DROP exclusion, matching the seed interface. -/
theorem drop_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralDrop.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hm : t ∈ Z10BStructuralDrop.family.fibre e (some (labelSpell (lnPort s))) :=
    Family.mem_fibre.mpr ⟨ht, hf⟩
  rw [drop_ln_fibre_empty] at hm
  exact Finset.notMem_empty _ hm

/-- Concrete odd HEAD specialization for use at the first source seam. -/
theorem seed_head_ln_fibre_empty (e : Direction 3) :
    Z10BStructuralSeed.family.fibre e (some (labelSpell (lnPort .head))) = ∅ :=
  seed_ln_fibre_empty .head e

/-- Concrete odd HEAD specialization for both DROP writers. -/
theorem drop_head_ln_fibre_empty (e : Direction 3) :
    Z10BStructuralDrop.family.fibre e (some (labelSpell (lnPort .head))) = ∅ :=
  drop_ln_fibre_empty .head e

end Tile.Section4.Round3.R5StarHeadBaseExtras

