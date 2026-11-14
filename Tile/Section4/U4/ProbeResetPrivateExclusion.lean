/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual retained nonstation PROBE reset exclusion, including both forks and guard.
The selected original-path constructor prefix is explicit
in the verifier manifest; no omitted LN theorem is invoked. -/
module
public import Tile.Section4.U4.ProbePrivateGrammar
public import Tile.Section4.U4.Z10BStructuralProbe
public import Tile.Section4.U4.R5LabelOwnershipCore

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.U4.ProbePrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- Exact constructor grammar for all reset ports, including the discarded bridge.
The installed retained family is handled below by its actual subtype generator. -/
theorem reset_spell_prefix (p : Q6StructuralProbeResetLN.Port) :
    ∃ (h : SpellingHead) (rest : String),
      Q6StructuralProbeResetLN.spell p = h.text ++ rest := by
  cases p with
  | edge p ph i =>
      refine ⟨.edge, "dge[" ++ Q6StructuralProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]", ?_⟩
      change "c43-r1-edge[" ++ Q6StructuralProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]" = _
      rw [show ("c43-r1-edge[" : String) = "c43-r1-e" ++ "dge[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | continueIn p =>
      refine ⟨.reset, "eset-start[" ++ Q6StructuralProbeReader.paritySpell p ++ ",continue]", ?_⟩
      change "c43-r1-reset-start[" ++ Q6StructuralProbeReader.paritySpell p ++ ",continue]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | terminalIn p =>
      refine ⟨.reset, "eset-start[" ++ Q6StructuralProbeReader.paritySpell p ++ ",terminal]", ?_⟩
      change "c43-r1-reset-start[" ++ Q6StructuralProbeReader.paritySpell p ++ ",terminal]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | tailFork p =>
      refine ⟨.reset, "eset-tail-fork[" ++ Q6StructuralProbeReader.paritySpell p ++ "]", ?_⟩
      change "c43-r1-reset-tail-fork[" ++ Q6StructuralProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-tail-fork[" : String) = "c43-r1-r" ++ "eset-tail-fork[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | lower p first =>
      refine ⟨.reset, "eset-lower[" ++ Q6StructuralProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]"), ?_⟩
      change "c43-r1-reset-lower[" ++ Q6StructuralProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
      rw [show ("c43-r1-reset-lower[" : String) = "c43-r1-r" ++ "eset-lower[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | westIn p =>
      refine ⟨.reset, "eset-west-in[" ++ Q6StructuralProbeReader.paritySpell p ++ "]", ?_⟩
      change "c43-r1-reset-west-in[" ++ Q6StructuralProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-west-in[" : String) = "c43-r1-r" ++ "eset-west-in[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | arrive p =>
      refine ⟨.reset, "eset-arrive[" ++ Q6StructuralProbeReader.paritySpell p ++ "]", ?_⟩
      change "c43-r1-reset-arrive[" ++ Q6StructuralProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-arrive[" : String) = "c43-r1-r" ++ "eset-arrive[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | upper p =>
      refine ⟨.reset, "eset-upper[" ++ Q6StructuralProbeReader.paritySpell p ++ "]", ?_⟩
      change "c43-r1-reset-upper[" ++ Q6StructuralProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-upper[" : String) = "c43-r1-r" ++ "eset-upper[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | launch p => exact labelSpell_prefix (.north (.lo (!p) .head 3))
  | r2 => exact ⟨.reset, "2-port[]", rfl⟩

theorem reset_spell_ne_q (p : Q6StructuralProbeResetLN.Port)
    (j k : Fin 4) (tail : String) :
    FrozenFrames.label j (Q6StructuralProbeResetLN.spell p) ≠
      FrozenFrames.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := reset_spell_prefix p
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he]
  exact framed_prefix_ne h.text "c43-r1-Q" rest tail j k 7 hlen qlen hne

/-- Actual keepReset subtype, not an assumed inventory membership predicate. -/
theorem reset_source_faces : Z10BStructuralProbe.resetFamily.FaceLabelsIn
    (fun _ s => ∃ p : Q6StructuralProbeResetLN.Port,
      Q6StructuralProbeResetLN.spell p = s) := by
  intro i d s h
  change (Q6StructuralProbeResetLN.typedFaces i.val d).map
    Q6StructuralProbeResetLN.spell = some s at h
  obtain ⟨p, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, he⟩

theorem reset_framed_faces (j : Fin 4) :
    (FrozenFrames.family j Z10BStructuralProbe.resetFamily).FaceLabelsIn
      (fun _ s => ∃ p : Q6StructuralProbeResetLN.Port,
        FrozenFrames.label j (Q6StructuralProbeResetLN.spell p) = s) := by
  intro i d s h
  change (Z10BStructuralProbe.resetFamily.gen i _).map (FrozenFrames.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, rfl⟩ := reset_source_faces i _ s0 hs0
  exact ⟨p, he⟩

theorem probeReset_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (FrozenFrames.family j Z10BStructuralProbe.resetFamily).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn (reset_framed_faces j)
  rintro ⟨p, he⟩
  exact reset_spell_ne_q p j k tail he

theorem probeReset_zero_fibre_empty (k : Fin 4) (d : Direction 3) (tail : String) :
    Z10BStructuralProbe.resetFamily.fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Family.fibre_eq_empty_of_faceLabelsIn reset_source_faces
  rintro ⟨p, he⟩
  apply reset_spell_ne_q p 0 k tail
  simpa only [FrozenFrames.label_zero] using he

end Tile.Section4.U4.ProbePrivateExclusion
#print axioms Tile.Section4.U4.ProbePrivateExclusion.reset_spell_ne_q
#print axioms Tile.Section4.U4.ProbePrivateExclusion.probeReset_fibre_empty
#print axioms Tile.Section4.U4.ProbePrivateExclusion.probeReset_zero_fibre_empty
