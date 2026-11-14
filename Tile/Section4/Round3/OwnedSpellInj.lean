/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedSpellInjNorth
import Tile.Section4.Round3.OwnedSource

/-!
# The Q6SER station spelling is injective

* `labelChars_inj`: the character grammar `labelChars` is injective on all typed station
  labels. Induction on the `downDown` wrapper; different constructors are told apart by
  `labelKey` (fixed character positions of the literal head), equal constructors field by
  field.
* `labelSpell_injective : Function.Injective Q6StructuralSpelling.labelSpell`, through
  `labelSpell = String.ofList ∘ labelChars`.
* `oddFaithful : OwnedSource.OddFaithful`: spelling the typed odd station system `SL`
  preserves and reflects its face relation.

No label, state, tile or index is enumerated; the only closed checks are comparisons of
single literal characters and the fifteen/thirteen constructor keys.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedSpellInj

open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling
open Tile.Section4.Round3.OwnedSpellInjChars
open Tile.Section4.Round3.OwnedSpellInjFree
open Tile.Section4.Round3.OwnedSpellInjFields
open Tile.Section4.Round3.OwnedSpellInjNorth

/-! ## Guide ports -/

/-- Key of a guide-port spelling: `c43-r1-edge[` at position 7, `in`/`fork` at 13. -/
def guideKey (l : List Char) : Nat :=
  if nth l 7 = 'e' then 1 else if nth l 13 = 'i' then 0 else 2

def guideIdx : GuidePort → Nat
  | .entrance => 0
  | .edge _ => 1
  | .fork => 2

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> kernel_rfl

/-- Unfold a label equation, right-nest the appends and strip the common literal head. -/
macro "q6_lnf" "at" h:ident : tactic => `(tactic|
  (dsimp only [labelChars, guidePortChars] at $h:ident
   simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
     true_and] at $h:ident))

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

/-! ## Labels -/

/-- Constructor key of a label spelling, read at fixed positions of the literal head. The
three guide-port shapes share the key 3. -/
def labelKey (l : List Char) : Nat :=
  if nth l 0 = 'z' then 1
  else if nth l 7 = 'n' then 0
  else if nth l 7 = 'g' then 3
  else if nth l 7 = 'r' then 4
  else if nth l 7 = 'Q' then
    (if nth l 11 = 'A' then 8
     else if nth l 12 = '-' then (if nth l 20 = 'i' then 5 else 6)
     else if nth l 13 = 'e' then 2
     else if nth l 25 = 'i' then 10
     else 12)
  else if nth l 12 = 'g' then 3
  else if nth l 16 = 'A' then 9
  else if nth l 18 = 'd' then 7
  else 11

def labelIdx : Label → Nat
  | .north _ => 0
  | .downDown _ => 1
  | .entryRoute => 2
  | .guide _ _ _ => 3
  | .resetStart _ _ => 4
  | .doubleIn _ _ _ => 5
  | .doubleOut _ _ _ => 6
  | .doubleEdge _ _ _ _ => 7
  | .markIn _ _ => 8
  | .markEdge _ _ _ => 9
  | .backwriteIn => 10
  | .backwriteEdge _ => 11
  | .backwriteResume => 12

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> kernel_rfl
  | guide p s port => cases port <;> kernel_rfl
  | _ => kernel_rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : chars% "z9-down[z9-down[" ++ labelChars g ++ chars% "]]" =
          chars% "z9-down[z9-down[" ++ labelChars g' ++ chars% "]]" := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      q6_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      q6_lnf at h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

/-- **Spelling faithfulness of the typed odd stations** (`OwnedSource.OddFaithful`):
across every face, two station labels are equal exactly when their spellings are. -/
theorem oddFaithful : Tile.Section4.Round3.OwnedSource.OddFaithful := by
  intro u _ e t _
  show ((t e.opposite).map labelSpell = (u e).map labelSpell ∧
      ((u e).map labelSpell).isSome) ↔ (t e.opposite = u e ∧ (u e).isSome)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Option.map_injective labelSpell_injective h1,
      by simpa only [Option.isSome_map] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by simpa only [Option.isSome_map] using h2⟩

end Tile.Section4.Round3.OwnedSpellInj

#check @Tile.Section4.Round3.OwnedSpellInj.labelSpell_injective
#check @Tile.Section4.Round3.OwnedSpellInj.oddFaithful
#print axioms Tile.Section4.Round3.OwnedSpellInj.labelChars_inj
#print axioms Tile.Section4.Round3.OwnedSpellInj.labelSpell_injective
#print axioms Tile.Section4.Round3.OwnedSpellInj.oddFaithful
