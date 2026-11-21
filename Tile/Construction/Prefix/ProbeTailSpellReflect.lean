/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailSpellReflectNorth

@[expose] public section


/-!
# Unconditional PROBE label spelling reflection

The existing `Tile.Construction.Passes.Lift.SpellChars.labelSpell_eq` transfers a structural,
separator-based grammar proof to String. All typed labels are covered, with
arbitrary natural indices and arbitrary transitions, not only installed rows.
The guide and north arguments follow `Tile.Construction.Family.OwnedSpellInj`; PROBE has only
three outer label constructors and has its own reset-start keys.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeTailSpellReflect
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Passes.Lift.SpellChars
open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
open Tile.Construction.Prefix.ProbeTailSpellReflectNorth
open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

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
macro "p5_lnf" "at" h:ident : tactic => `(tactic|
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
      p5_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      p5_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      p5_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

/-! ## The complete label grammar -/

/-- The literal head determines the outer constructor; both guide heads share key 1. -/
def labelKey (l : List Char) : Nat :=
  if nth l 7 = 'n' then 0 else if nth l 7 = 'r' then 2 else 1

def labelIdx : Label → Nat
  | .north _ => 0 | .guide _ _ _ => 1 | .resetStart _ _ => 2

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> kernel_rfl
  | guide p s port => cases port <;> kernel_rfl
  | resetStart p key => kernel_rfl

/-- The full PROBE character grammar is injective, without a stock-membership premise. -/
theorem labelChars_inj (l l' : Label) (h : labelChars l = labelChars l') : l = l' := by
  have hk := congrArg labelKey h
  rw [labelKey_eq, labelKey_eq] at hk
  cases l with
  | north g =>
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | guide p s port =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      p5_lnf at h
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl

/-- Equal source String spellings force equal typed PROBE labels. This discharges
query-local spelling reflection for every label, including all station open faces. -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList,
    String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Prefix.ProbeTailSpellReflect
#print axioms Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
#check @Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
