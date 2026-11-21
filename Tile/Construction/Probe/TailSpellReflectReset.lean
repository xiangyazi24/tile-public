/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailSpellReflect
public import Tile.Construction.Prefix.ProbeResetLN

@[expose] public section


/-!
# Unconditional reset-port spelling reflection

The private reset spelling is a grammar with six phase stems, parity letters,
and arbitrary decimal indices. Constructor and phase heads are separated by
fixed characters; fields are separated symbolically. The launch constructor
uses the already reflected PROBE `lo` label, preserving its intentional alias
with the station family. This theorem is injectivity within the reset domain.
-/
set_option autoImplicit false
namespace Tile.Construction.Probe.TailSpellReflectReset
open Tile.Construction.Prefix.ProbeResetLN
open Tile.Construction.Passes.Lift.SpellChars
open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

/-- Character grammar of the original reset phase stems. -/
def phaseChars (p : Bool) : Phase → List Char
  | .tail => chars% "tail," ++ parityChars p
  | .lowerFirst => chars% "lower," ++ parityChars p ++ chars% ",first"
  | .lowerMiddle => chars% "lower," ++ parityChars p ++ chars% ",middle"
  | .west => chars% "west," ++ parityChars p
  | .head => chars% "head," ++ parityChars p
  | .bridge => chars% "bridge," ++ parityChars p

theorem phaseSpell_eq (p : Bool) (ph : Phase) :
    phaseStem p ph = String.ofList (phaseChars p ph) := by
  cases ph <;> dsimp only [phaseStem, phaseChars] <;>
    repeat rewrite [String.ofList_append]
  all_goals rewrite [paritySpell_eq]; kernel_rfl

/-- Character grammar of the retained reset ports, including the opposite-parity launch. -/
def portChars : Port → List Char
  | .edge p ph i => chars% "c43-r1-edge[" ++ phaseChars p ph ++ chars% "," ++
      natChars i ++ chars% "]"
  | .continueIn p => chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% ",continue]"
  | .terminalIn p => chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% ",terminal]"
  | .tailFork p => chars% "c43-r1-reset-tail-fork[" ++ parityChars p ++ chars% "]"
  | .lower p first => chars% "c43-r1-reset-lower[" ++ parityChars p ++ chars% "," ++
      (if first then chars% "first]" else chars% "middle]")
  | .westIn p => chars% "c43-r1-reset-west-in[" ++ parityChars p ++ chars% "]"
  | .arrive p => chars% "c43-r1-reset-arrive[" ++ parityChars p ++ chars% "]"
  | .upper p => chars% "c43-r1-reset-upper[" ++ parityChars p ++ chars% "]"
  | .launch p => labelChars (.north (.lo (!p) .head 3))
  | .r2 => chars% "c43-r1-r2-port[]"

/-- The character grammar is exactly the existing source String spelling. -/
theorem spell_eq (l : Port) : spell l = String.ofList (portChars l) := by
  cases l with
  | edge p ph i =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [phaseSpell_eq, toString_eq]
      kernel_rfl
  | launch p =>
      dsimp only [spell, portChars]
      exact labelSpell_eq (.north (.lo (!p) .head 3))
  | lower p first =>
      cases first <;> dsimp only [spell, portChars] <;>
        repeat rewrite [String.ofList_append]
      all_goals
        rewrite [paritySpell_eq]
        simp only [String.append_assoc]
        kernel_rfl
  | r2 => kernel_rfl
  | _ =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [paritySpell_eq]
      kernel_rfl

/-- The phase letter, and first/middle letter for lower paths, identify the phase. -/
def phaseKey (l : List Char) : Nat :=
  if nth l 0 = 't' then 0
  else if nth l 0 = 'l' then (if nth l 8 = 'f' then 1 else 2)
  else if nth l 0 = 'w' then 3
  else if nth l 0 = 'h' then 4
  else 5

def phaseIdx : Phase → Nat
  | .tail => 0 | .lowerFirst => 1 | .lowerMiddle => 2
  | .west => 3 | .head => 4 | .bridge => 5

theorem phaseKey_eq (p : Bool) (ph : Phase) (r : List Char) :
    phaseKey (phaseChars p ph ++ r) = phaseIdx ph := by
  cases ph <;> cases p <;> kernel_rfl

/-- A reset phase stem followed by a comma determines phase, parity and remainder. -/
theorem phase_sep {p p' : Bool} {ph ph' : Phase} {r r' : List Char}
    (h : phaseChars p ph ++ ',' :: r = phaseChars p' ph' ++ ',' :: r') :
    p = p' ∧ ph = ph' ∧ r = r' := by
  have hk := congrArg phaseKey h
  rw [phaseKey_eq, phaseKey_eq] at hk
  cases ph <;> cases ph' <;> simp [phaseIdx] at hk
  all_goals
    dsimp only [phaseChars] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨hp, h⟩ := parity_sep h
    exact ⟨hp, rfl, by simpa only [List.cons.injEq, true_and] using h⟩

/-- Fixed head characters determine the reset-port constructor. -/
def portKey (l : List Char) : Nat :=
  if nth l 7 = 'e' then 0
  else if nth l 7 = 'n' then 8
  else if nth l 8 = '2' then 9
  else if nth l 13 = 's' then (if nth l 21 = 'c' then 1 else 2)
  else if nth l 13 = 't' then 3
  else if nth l 13 = 'l' then 4
  else if nth l 13 = 'w' then 5
  else if nth l 13 = 'a' then 6
  else 7

def portIdx : Port → Nat
  | .edge _ _ _ => 0 | .continueIn _ => 1 | .terminalIn _ => 2
  | .tailFork _ => 3 | .lower _ _ => 4 | .westIn _ => 5
  | .arrive _ => 6 | .upper _ => 7 | .launch _ => 8 | .r2 => 9

theorem portKey_eq (l : Port) : portKey (portChars l) = portIdx l := by
  cases l with
  | continueIn p => cases p <;> kernel_rfl
  | terminalIn p => cases p <;> kernel_rfl
  | _ => kernel_rfl

macro "p5_reset_nf" "at" h:ident : tactic => `(tactic|
  (dsimp only [portChars] at $h:ident
   simp only [List.append_assoc, List.cons_append, List.nil_append,
     List.cons.injEq, true_and] at $h:ident))

/-- The reset character grammar is injective for every natural edge index. -/
theorem portChars_inj (l l' : Port) (h : portChars l = portChars l') : l = l' := by
  have hk := congrArg portKey h
  rw [portKey_eq, portKey_eq] at hk
  cases l with
  | edge p ph i =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' ph' i'
      p5_reset_nf at h
      obtain ⟨hp, hph, h⟩ := phase_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      subst hp hph hi
      rfl
  | continueIn p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.continueIn (parity_sep h).1
  | terminalIn p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.terminalIn (parity_sep h).1
  | tailFork p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.tailFork (parity_sep h).1
  | lower p first =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' first'
      p5_reset_nf at h
      obtain ⟨hp, hrest⟩ := parity_sep h
      clear h
      subst hp
      have hf : first = first' := by
        cases first <;> cases first'
        · rfl
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · rfl
      subst hf
      rfl
  | westIn p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.westIn (parity_sep h).1
  | arrive p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.arrive (parity_sep h).1
  | upper p =>
      cases l' <;> simp [portIdx] at hk
      p5_reset_nf at h
      exact congrArg Port.upper (parity_sep h).1
  | launch p =>
      cases l' <;> simp [portIdx] at hk
      rename_i p'
      change labelChars (.north (.lo (!p) .head 3)) =
        labelChars (.north (.lo (!p') .head 3)) at h
      have hl := Tile.Construction.Prefix.ProbeTailSpellReflect.labelChars_inj _ _ h
      have hp : Bool.not p = Bool.not p' := by
        injection hl with hport
        injection hport with hp
      have hp' : p = p' := by simpa using congrArg Bool.not hp
      exact congrArg Port.launch hp'
  | r2 =>
      cases l' <;> simp [portIdx] at hk
      rfl

/-- Equal reset source spellings determine exactly the same typed port. This
supplies queried-label reflection for every retained reset face. -/
theorem spell_injective : Function.Injective spell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [spell_eq l, spell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact portChars_inj l l' h2

end Tile.Construction.Probe.TailSpellReflectReset
#print axioms Tile.Construction.Probe.TailSpellReflectReset.spell_injective
#check @Tile.Construction.Probe.TailSpellReflectReset.spell_injective
