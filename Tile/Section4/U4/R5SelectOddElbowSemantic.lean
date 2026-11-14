/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SelectStructuralDecoder
public import Tile.Section4.U4.SelectOddSpell
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Actual odd elbow downward faces: old source or first store role

The first import is the checkpoint-13 draft, reported green by CHECK-21.
No build, stock evaluation or new finite validator was run for this revision.
The store-prefix proof reuses descriptor_store_text, whose existing source
proof performs finite StoreRole constructor checks, and shape_split.

The source-specific proof inspects eight nonmatching windows and the first
matching triple of each of the four shapes on each side. The remaining
shape suffix is universally quantified in the structural proof. Four
point lookups use the actual balanced descriptor tree, not its list/array
materialization or a catalogue traversal.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5SelectOddElbowSemantic

open Tile.ATAM Tile.Section4.Round3.PassDriverSelect
open Tile.Checker.CBPDescriptor
open R5SelectStructuralDecoder

/-- The only new downward face made by the first rewrite is the west
face of its actual first slot. Every other nonblank downward face has an
old source witness. This is an induction on the skipped prefix only. -/
theorem elbow_downface_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : CBPElbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ CBPElbow.elbowSlots slots)
      (f : Nat × List Sel), x.2.1.face zm = some f →
        (∃ y ∈ slots, y.2.1.face zm = some f) ∨ a.2.1.fxm = some f := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx f hf
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [CBPElbow.elbowSlots, if_pos hmatch] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inl rfl), hf⟩
      · exact Or.inr hf
      · change none = some f at hf
        cases hf
      · exact Or.inl ⟨x, List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)), hf⟩
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx f hf
      rw [CBPElbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl hhead), hf⟩
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx f hf with ⟨y, hy, hfy⟩ | hnew
        · exact Or.inl ⟨y, List.mem_cons_of_mem p hy, hfy⟩
        · exact Or.inr hnew

/-- SA-to-SA2 is a semantic role determined by both source bits. -/
def firstStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sa2
  | false, true => .o_r0_w1_sa_sa2
  | true, false => .o_r1_w0_sa_sa2
  | true, true => .o_r1_w1_sa_sa2

/-- The read-one source has the same eight-window boundary, although its
choice slot occurs earlier. Read-zero reuses the existing source theorem. -/
theorem odd_source_skips_first_store (d : Fin 4) (b bp : Bool) :
    SkipsStore 8 ((FamilySelect.oddData d).slots b bp) := by
  cases b
  · exact odd_source_skips_commit_prefix d bp
  · fin_cases d <;> cases bp <;> repeat' apply SkipsStore.step
    all_goals first | rfl | exact SkipsStore.zero _

/-- Actual source slots 8, 9 and 10 form the first store triple. Only
those constructors and their prefix are projected; the tail stays opaque. -/
theorem odd_first_store_source (d : Fin 4) (b bp : Bool) :
    ∃ a b' c : Slot, ∃ rest : List Slot,
      ((FamilySelect.oddData d).slots b bp).drop 8 = a :: b' :: c :: rest ∧
      CBPElbow.storeMatch a b' c = true ∧
      a.2.1.fxm = some ((firstStoreRole b bp).classIndex, [Sel.s, Sel.t]) := by
  fin_cases d <;> cases b <;> cases bp
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- Every transformed source down-face is old, or is the new elbow's
actual role and exact pair of row selectors. -/
theorem odd_elbow_downface_source (d : Fin 4) (b bp : Bool) (x : Slot)
    (hx : x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData d).slots b bp))
    (f : Nat × List Sel) (hf : x.2.1.face zm = some f) :
    (∃ y ∈ (FamilySelect.oddData d).slots b bp, y.2.1.face zm = some f) ∨
      f = ((firstStoreRole b bp).classIndex, [Sel.s, Sel.t]) := by
  obtain ⟨a, b', c, rest, hdrop, hmatch, hwest⟩ := odd_first_store_source d b bp
  rcases elbow_downface_of_skips (odd_source_skips_first_store d b bp)
      a b' c rest hmatch hdrop x hx f hf with hold | hnew
  · exact Or.inl hold
  · exact Or.inr (Option.some.inj (hnew.symm.trans hwest))

/-- Four exact logarithmic source lookups. Rewriting by array_lookup_eq
first prevents reduction through all earlier array entries. -/
theorem first_store_template (b bp : Bool) :
    FamilySelectSpelling.oddTemplates[(firstStoreRole b bp).classIndex]? =
      some (2, false, (firstStoreRole b bp).text) := by
  change (FamilySelectSpelling.oddTemplatesDescTree.render Template.render).toList.toArray[(firstStoreRole b bp).classIndex]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq]
  cases b <;> cases bp <;> rfl

/-- The actual store renderer has the fixed north/store prefix. Reuse the
existing descriptor shape certificate; keep all role fields symbolic. -/
theorem first_store_text_head (b bp : Bool) :
    ∃ R, (firstStoreRole b bp).text = "c43-r1-BF0" ++
      String.ofList SelectStoreSpelling.storeChars ++ R := by
  let sh := SelectStoreSpelling.descriptorStoreShape (firstStoreRole b bp)
  let P := String.ofList sh.2.1
  let R := "{0}" ++ (SelectStoreSpelling.midS P
    (String.ofList sh.2.2.1) (String.ofList sh.2.2.2.1) ++
      ("{1}" ++ SelectStoreSpelling.endS (String.ofList sh.2.2.2.2)))
  refine ⟨(P ++ ("," ++ (P ++ ":k"))) ++ R, ?_⟩
  have ht : (firstStoreRole b bp).text =
      ("c43-r1-BF0" ++ SelectStoreSpelling.headS P) ++ R := by
    exact SelectStoreSpelling.shape_split
      sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2 (firstStoreRole b bp).text
      (SelectStoreSpelling.descriptor_store_text (firstStoreRole b bp))
  simpa only [SelectStoreSpelling.headS, String.append_assoc] using ht

/-- A successful spelling of the actual first-store label preserves its
semantic store prefix under both parameter and side substitutions. -/
theorem first_store_spell_head (d : Fin 4) (r : Row) (s : String)
    (hs : FamilySelectSpelling.nativeSpell? true
      ((firstStoreRole r.b r.bp).classIndex, [r.s, r.t]) = some s) :
    ∃ R, FamilySelectSpelling.spell d
      (true, ((firstStoreRole r.b r.bp).classIndex, [r.s, r.t])) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++
        String.ofList SelectStoreSpelling.storeChars ++ R := by
  obtain ⟨R, hR⟩ := first_store_text_head r.b r.bp
  have ht := first_store_template r.b r.bp
  rw [hR] at ht
  exact SelectStoreSpelling.spell_head_some true d _ _ R 2 false ht
    SelectStoreSpelling.noB_store s hs

/-- Reuse the existing odd stock certificates; no new validator is run. -/
theorem odd_stock_spelling_valid (d : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData d).elbow.stock)
    (l : Label) (hface : v zm = some l) :
    ∃ s, FamilySelectSpelling.nativeSpell? true l = some s := by
  have hc : SelectStoreSpelling.stockCheckP true
      (FamilySelect.oddData d).elbow = true := by
    fin_cases d
    · exact SelectStoreSpelling.stockCheckP_BF0o
    · exact SelectStoreSpelling.stockCheckP_BF1o
    · exact SelectStoreSpelling.stockCheckP_BF2o
    · exact SelectStoreSpelling.stockCheckP_BF3o
  exact (SelectStoreSpelling.stock_validP true _ hc l ⟨v, hv, zm, hface⟩).2

end Tile.Section4.U4.R5SelectOddElbowSemantic

#print axioms Tile.Section4.U4.R5SelectOddElbowSemantic.first_store_template