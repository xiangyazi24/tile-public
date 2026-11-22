/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual retained nonstation PROBE reset exclusion, including both forks and guard.
The selected original-path constructor prefix is explicit
in the verifier manifest; no omitted LN theorem is invoked. -/
module
public import Tile.Construction.Probe.PrivateGrammar
public import Tile.Construction.FrameZero.Probe
public import Tile.Construction.Family.LabelOwnershipCore

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Probe.PrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact constructor grammar for all reset ports, including the discarded bridge.
The installed retained family is handled below by its actual subtype generator. -/
theorem reset_spell_prefix (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    ∃ (h : SpellingHead) (rest : String),
      Tile.Construction.Prefix.ProbeResetLN.spell p = h.text ++ rest := by
  cases p with
  | edge p ph i =>
      refine ⟨.edge, "dge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]", ?_⟩
      change "c43-r1-edge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]" = _
      rw [show ("c43-r1-edge[" : String) = "c43-r1-e" ++ "dge[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | continueIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | terminalIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | tailFork p =>
      refine ⟨.reset, "eset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]", ?_⟩
      change "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]" = _
      rw [show ("c43-r1-reset-tail-fork[" : String) = "c43-r1-r" ++ "eset-tail-fork[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | lower p first =>
      refine ⟨.reset, "eset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]"), ?_⟩
      change "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
      rw [show ("c43-r1-reset-lower[" : String) = "c43-r1-r" ++ "eset-lower[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | westIn p =>
      refine ⟨.reset, "eset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" =
          _
      rw [show ("c43-r1-reset-west-in[" : String) = "c43-r1-r" ++ "eset-west-in[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | arrive p =>
      refine ⟨.reset, "eset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-arrive[" : String) = "c43-r1-r" ++ "eset-arrive[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | upper p =>
      refine ⟨.reset, "eset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-upper[" : String) = "c43-r1-r" ++ "eset-upper[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | launch p => exact labelSpell_prefix (.north (.lo (!p) .head 3))
  | r2 => exact ⟨.reset, "2-port[]", rfl⟩

theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := reset_spell_prefix p
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he]
  exact framed_prefix_ne h.text "c43-r1-Q" rest tail j k 7 hlen qlen hne

/-- Actual keepReset subtype, not an assumed inventory membership predicate. -/
theorem reset_source_faces : Tile.Construction.FrameZero.Probe.resetFamily.FaceLabelsIn
    (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
      Tile.Construction.Prefix.ProbeResetLN.spell p = s) := by
  intro i d s h
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some s at h
  obtain ⟨p, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, he⟩

theorem reset_framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.resetFamily).FaceLabelsIn
      (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
        Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) =
            s) := by
  intro i d s h
  change (Tile.Construction.FrameZero.Probe.resetFamily.gen i _).map
      (Tile.Construction.Frames.Frozen.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, rfl⟩ := reset_source_faces i _ s0 hs0
  exact ⟨p, he⟩

theorem probeReset_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.resetFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (reset_framed_faces j)
  rintro ⟨p, he⟩
  exact reset_spell_ne_q p j k tail he

end Tile.Construction.Probe.PrivateExclusion
#print axioms Tile.Construction.Probe.PrivateExclusion.reset_spell_ne_q
#print axioms Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty
