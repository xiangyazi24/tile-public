/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.TailSpellReflectReset

@[expose] public section


/-!
# Exact intersections of PROBE station and reset spelling grammars

Three reset-port constructors intentionally use station labels: the two
reset-start inputs and the opposite-parity head launch. All remaining reset
heads differ from every station head at fixed literal positions. This module
classifies those intersections for arbitrary indices, without a stock census.
-/
set_option autoImplicit false
namespace Tile.Construction.Probe.TailProbeUnionGrammar
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeResetLN (Port)
open Tile.Construction.Passes.Lift.SpellChars
open Tile.Construction.Probe.TailSpellReflectReset (portChars spell_eq)
open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- Joint head classes: north, guide, reset-start, and private reset-only heads. -/
def jointKey (l : List Char) : Nat :=
  if nth l 7 = 'n' then 0
  else if nth l 7 = 'g' then 1
  else if nth l 7 = 'e' then (if nth l 12 = 'g' then 1 else 3)
  else if nth l 13 = 's' then 2
  else 3

def probeClass : Label → Nat
  | .north _ => 0 | .guide _ _ _ => 1 | .resetStart _ _ => 2

def resetClass : Port → Nat
  | .launch _ => 0 | .continueIn _ | .terminalIn _ => 2 | _ => 3

theorem joint_probe (l : Label) : jointKey (labelChars l) = probeClass l := by
  cases l with
  | north g => cases g <;> kernel_rfl
  | guide p s g => cases g <;> kernel_rfl
  | resetStart p k => kernel_rfl

theorem joint_reset (r : Port) : jointKey (portChars r) = resetClass r := by
  cases r with
  | edge p ph i => cases ph <;> kernel_rfl
  | _ => kernel_rfl

/-- The continue input uses exactly the corresponding typed station reset-start spelling. -/
theorem continue_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn p) =
      labelSpell (.resetStart p .continueKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The terminal input uses exactly the corresponding typed station reset-start spelling. -/
theorem terminal_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.terminalIn p) =
      labelSpell (.resetStart p .terminalKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The head launch uses the opposite-parity station head spelling by definition. -/
theorem launch_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.launch p) =
      labelSpell (.north (.lo (!p) .head 3)) := rfl

/-- Every common spelling is one of the three intended aliases, with exact parameters. -/
theorem spell_eq_probe_cases (r : Port) (l : Label)
    (h : Tile.Construction.Prefix.ProbeResetLN.spell r = labelSpell l) :
    (∃ p, r = .continueIn p ∧ l = .resetStart p .continueKey) ∨
    (∃ p, r = .terminalIn p ∧ l = .resetStart p .terminalKey) ∨
    (∃ p, r = .launch p ∧ l = .north (.lo (!p) .head 3)) := by
  have hc := congrArg String.toList h
  rw [spell_eq, labelSpell_eq, String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg jointKey hc
  rw [joint_reset, joint_probe] at hk
  cases r with
  | continueIn p =>
      exact Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((continue_alias p).symm.trans h)).symm⟩
  | terminalIn p =>
      exact Or.inr (Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((terminal_alias p).symm.trans h)).symm⟩)
  | launch p =>
      exact Or.inr (Or.inr ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((launch_alias p).symm.trans h)).symm⟩)
  | _ => cases l <;> simp [resetClass, probeClass] at hk

end Tile.Construction.Probe.TailProbeUnionGrammar
#print axioms Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases
