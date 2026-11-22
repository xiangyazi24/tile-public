/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.LftTravelReceiver
import Tile.Construction.Passes.Tdm.StationRegistration
import Tile.Construction.Passes.Delay.DepositRepairFibres
import Tile.Construction.Passes.Lift.LftTravelResetReceiver
import Tile.Construction.Passes.Delay.StemClash

/-! Original TRAVEL station receiving-face registration.  Query facts are
produced from the original entry; the genuine DELAY launch alias is retained. -/
set_option autoImplicit false
namespace Tile.Construction.Travel.TrvStationRegistration
open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym yp xm xp zm zp)
open Tile.Construction.Travel.TrvControl (State written)
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)
open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)
open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr
  char7_eq rst_c7)
abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Actual source membership determines the full incoming spelling. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
  rw [strTile_eq]
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

/-- Canonicity comes from the exact original occupied face. -/
theorem incoming_canonical (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p s b (inLab en)) = true := by
  apply face_canon p s b en hen en.ind
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

theorem incoming_receiving (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    RecvDir (spellG (tag p s b (inLab en))) en.ind := by
  exact Or.inl ⟨_, incoming_canonical p s b en hen, rfl,
    (Tile.Construction.Travel.J.recv_in p s b (allShapesT p b (written s b)) en hen).2⟩

/-- The original receiving domain excludes reset and has the TRV marker. -/
theorem incoming_hasV (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    'V' ∈ (spellG (tag p s b (inLab en))).toList := by
  rcases station_class _ (incoming_canonical p s b en hen) with
    ⟨g, hg⟩ | ⟨q, x, g, hg⟩ | ⟨_, q, x, hg⟩
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_north_hasV g
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_guide_hasV q x g
  · have hc := Tile.Construction.Travel.TrvLabelDir.reset_c7 q x
    rw [← hg] at hc
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7 p s b en hen with h | h | h <;>
      exact (absurd (char7_eq h hc) (by decide))

theorem framed_incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot, Equiv.symm_apply_apply, incoming_face p s b en hen, Option.map_some]

/-- The genuine DELAY launch is resolved by the installed directed singleton,
then by the native full TRAVEL inverse.  No initial-state premise is required. -/
theorem gate_receiver (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity)
    (hg : spellG (tag p s b (inLab en)) = Tile.Construction.Family.F0DelayTagged.gateBase mu q)
    (face : u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    u = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by
  have hr : RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
    refine Or.inl ⟨GLab.rdr q
      (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
      (.lo false 3), ?_, ?_, rfl⟩
    · rfl
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q
  have hd : en.ind = zm := Tile.Construction.Travel.TrvLabelDir.recvDir_functional
    (hg ▸ incoming_receiving p s b en hen) hr
  have hrot : rot f en.ind = zm := by
    rw [hd]
    fin_cases f <;> rfl
  have hf : u zm = some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase mu q, f)) := by
    rw [← hrot, face, framed_incoming_face p s b en hen f, hg]
    rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  have hm : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase mu q, f))) := by
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre] at hm
  have he : u = Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f mu q :=
    Finset.mem_singleton.mp hm
  have hface : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU mu q)
      (rot f en.ind) = Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
          (rot f en.ind) := by
    simpa only [he, Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU] using face
  exact he.trans (Tile.Construction.Travel.TrvStationInverse.travel_station_inverse p s b en hen
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU mu q)
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU_mem mu q) f f hface)

/-- The TDM/TRV receiving union keeps genuine launch aliases; its
functionality is the existing source-based cross-family agreement. -/
private def TdmTrv (L : String) (d : Direction 3) : Prop :=
  Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L d ∨ RecvDir L d

private theorem tdmTrv_functional : Tile.Construction.Family.FOrientCore.Functional TdmTrv := by
  intro L d e h h'
  rcases h with hm | ht <;> rcases h' with hm' | ht'
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional L d e hm hm'
  · exact Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm ht'
  · exact (Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm' ht).symm
  · exact Tile.Construction.Family.FOrientCore.trv_functional L d e ht ht'

private theorem tdmTrv_safe : Tile.Construction.Family.FOrientCore.Safe TdmTrv := by
  intro L d h
  rcases h with hm | ht
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe L d hm
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht

/-- All original TDM source variants are excluded on the queried face,
including output faces: the source orientation derives the input. -/
theorem tdm_receiver_ne (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) := by
  intro face
  rw [framed_incoming_face p s b en hen f] at face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : Tile.Construction.Family.FOrientCore.OrientedBy TdmTrv t i :=
    Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨_, hd, hf⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    tdmTrv_functional tdmTrv_safe ho _ en.ind
    (Or.inr (incoming_receiving p s b en hen)) f j face
  have hrecv := hi.1 _ hf
  have has := Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde hrecv
  exact Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids _
    (incoming_canonical p s b en hen) has

/-- TDN station, route, shear and final launch all retain their actual
receiving relation; every such label lacks the source query's marker V. -/
theorem tdn_receiver_ne (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) := by
  intro face
  rw [framed_incoming_face p s b en hen f] at face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨_, hd, hf⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ en.ind
    (Or.inl (incoming_receiving p s b en hen)) f j face
  have hrecv := hi.1 _ hf
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids hrecv).2
    (incoming_hasV p s b en hen)

/-! The shared Q6 namespace needs a semantic discriminator: its original
source names and recursive spelling grammar contain no uppercase V. -/
namespace SourceGrammar
private def NoV (s : String) : Prop := 'V' ∉ s.toList
private theorem append {a b : String} (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb
private theorem nat (n : Nat) : NoV (toString n) := by
  intro h
  exact (by decide : ('V').isDigit ≠ true)
    (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h))
private theorem conditional (P : Prop) [Decidable P] {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (if P then a else b) := by
  split <;> assumption
open Lean Elab Tactic Meta in
elab "trv_noV_step" : tactic => do
  let t ← getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply append)
    else if s.isAppOf ``ToString.toString then `(tactic| exact nat _)
    else if s.isAppOf ``ite then `(tactic| apply conditional)
    else if let .lit (.strVal _) := s.consumeMData then
      `(tactic| (unfold NoV; decide))
    else if s.isAppOf ``Tile.Construction.Prefix.State.bitsCode then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.State.sourceName then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeState.boolCode then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeState.sourceName then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.stateSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV) _ _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.transitionSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV)
        _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.storeEdgeSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.northPortSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.guidePortSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV) _ _
        _)
    else if s.isAppOf ``Tile.Construction.Prefix.Spelling.resetKeySpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeReader.stateSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV) _
        _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeReader.transitionSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeReader.northPortSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV) _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeReader.guidePortSpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV) _
        _ _)
    else if s.isAppOf ``Tile.Construction.Prefix.ProbeReader.resetKeySpell then
            `(tactic| exact
        $(mkIdent `Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV) _)
    else throwError "original symbolic source field needs a NoV theorem: {s}"
  evalTactic tac

private theorem bits_noV (w : List Bool) : NoV (Tile.Construction.Prefix.State.bitsCode w) := by
  induction w with
  | nil => change NoV ""; unfold NoV; decide
  | cons b w ih =>
    cases b <;> dsimp only [Tile.Construction.Prefix.State.bitsCode] <;>
      apply append <;> first | exact ih | (unfold NoV; decide)

private theorem q6_name_noV (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName]
  all_goals repeat trv_noV_step

private theorem probe_bool_noV (b : Bool) : NoV (Tile.Construction.Prefix.ProbeState.boolCode
    b) := by
  cases b <;> unfold NoV Tile.Construction.Prefix.ProbeState.boolCode <;> decide

private theorem probe_name_noV (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]
  all_goals repeat trv_noV_step

private theorem q6_state_noV (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell]
  repeat trv_noV_step

private theorem q6_transition_noV (t : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoV (Tile.Construction.Prefix.Spelling.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell,
      Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  repeat trv_noV_step

private theorem q6_store_noV (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoV (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by
  cases e <;> unfold NoV Tile.Construction.Prefix.Spelling.storeEdgeSpell <;> decide

private theorem q6_north_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoV (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat trv_noV_step

private theorem q6_guide_noV (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoV (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell,
    Tile.Construction.Prefix.Spelling.paritySpell]
  all_goals repeat trv_noV_step

private theorem q6_reset_noV (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoV (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat trv_noV_step

/-- Structural induction retains the original recursive downDown labels;
there is no bound or enumeration of Q6 states or words. -/
theorem q6_label_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.Spelling.labelSpell g).toList := by
  change NoV _
  induction g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
    Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat first | assumption | trv_noV_step
private theorem probe_state_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
  repeat trv_noV_step

private theorem probe_transition_noV (t : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoV (Tile.Construction.Prefix.ProbeReader.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  repeat trv_noV_step

private theorem probe_north_noV (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoV (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  all_goals repeat first | trv_noV_step | split

private theorem probe_guide_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoV (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat trv_noV_step

private theorem probe_reset_noV (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoV (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat trv_noV_step

/-- The PROBE source constructor grammar shares the same invariant, with
arbitrary original state prefixes and countdown values. -/
theorem probe_label_noV (g : Tile.Construction.Prefix.ProbeReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.ProbeReader.labelSpell g).toList := by
  change NoV _
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat trv_noV_step

private theorem reset_namespace_noV (l : String) (h : NoV l) :
    NoV (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  repeat first | assumption | trv_noV_step

private theorem reset_first_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat trv_noV_step

private theorem reset_final_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat trv_noV_step

private theorem reset_edge_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    NoV (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.edgeStem,
    Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat trv_noV_step

/-- Working-reset namespace wrapping is used only on its actual source
arguments; an unrestricted arbitrary String would not imply this invariant. -/
private theorem reset_role_noV (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : NoV l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_final_noV _
      | with_reducible exact reset_edge_noV _ _
  | inr b =>
    cases b <;> simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
      Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_namespace_noV _ (by unfold NoV; decide)

private theorem return_port_noV (a : Tile.Construction.Prefix.Return.Port) :
    NoV (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]
  all_goals repeat trv_noV_step

private theorem probe_reset_port_noV (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoV (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_noV (.north (.lo (!b) .head 3))
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
          Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat trv_noV_step
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat trv_noV_step

private theorem seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo false .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.phaseName,
      Tile.Construction.Prefix.SealLN.oddNamespace]
    all_goals repeat trv_noV_step
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    all_goals repeat trv_noV_step

/-- Complete original Z10B core source walk. The source seed and DROP
branches remain separate because their PRIVATE strings can contain V. -/
theorem q6_core_noV : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l => 'V' ∉ l.toList) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_noV r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_noV m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoV m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_noV a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact append (hbase _ m hm) (by unfold NoV; decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_noV m

private theorem even_label_noV (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoV (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteIn]
    repeat trv_noV_step
  case backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
    repeat trv_noV_step
  all_goals exact q6_label_noV _

private theorem even_tile_noV
    (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some l) : NoV l := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact even_label_noV a

private theorem detour_noV (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some l) : NoV l := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  beta_reduce at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn,
    Tile.Construction.Prefix.EvenStation.backwriteEdge,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
  all_goals repeat trv_noV_step

private theorem even_station_piece_noV (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (h : t e = some l) : NoV l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩, _, he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_noV t0 e l h
  · split_ifs at hm
    · obtain ⟨i, _, he⟩ := List.mem_map.mp hm
      cases he
      exact detour_noV i e l h
    · simp at hm
  · obtain ⟨⟨q0,t0⟩, _, he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_noV t0 e l h

private theorem even_station_noV :
    Tile.Construction.Prefix.EvenStation.family.FaceLabelsIn (fun _ l => NoV l) := by
  intro index e l h
  let t := Tile.Construction.Prefix.EvenStation.family.gen index
  have ht : t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock :=
    Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.Prefix.EvenStation.family index
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, eq⟩ := ht
  have face := h
  change t e = some l at face
  rw [← eq] at face
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
      List.getElem_mem i.2.isLt
  exact even_station_piece_noV i.1.1 i.1.2 cell.1 cell.2 hm e l face

private theorem even_seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo true .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
        Tile.Construction.Prefix.SealLN.phaseName]
    all_goals repeat trv_noV_step
  | _ =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
      Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit]
    repeat trv_noV_step

private theorem faceNoV_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l => NoV l)) (hG : G.FaceLabelsIn (fun _ l => NoV l)) :
    (F.union G).FaceLabelsIn (fun _ l => NoV l) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- The complete original Q6E source, including the actual side-zero
PROBE fork replacement and retained seal, has the semantic discriminator. -/
theorem q6e_base_noV :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.FaceLabelsIn (fun _ l => 'V' ∉ l.toList) := by
  apply faceNoV_union even_station_noV
  apply faceNoV_union
  · intro i e l h
    change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces i e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact even_seal_port_noV a
  · apply faceNoV_union
    · intro i e l h
      exact q6_core_noV (.inr (.inr (.inr (.inr (.inl i))))) e l h
    · intro i e l h
      exact q6_core_noV (.inr (.inr (.inr (.inr (.inr i))))) e l h

/-- A physical suffix preserves the semantic marker exclusion. -/
private theorem frame_noV (a : String) (h : NoV a) (f : Fin 4) :
    NoV (Tile.Construction.Frames.Frozen.label f a) := by
  unfold NoV at h ⊢
  fin_cases f <;> simp [Tile.Construction.Frames.Frozen.label,
                      Tile.Construction.Frames.Frozen.suffix, String.toList_append, h] <;> decide

/-- A V-free original source face cannot be the actual station input,
under independent original frame choices. -/
theorem noV_ne_incoming (a : String) (h : 'V' ∉ a.toList) (j : Fin 4)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (spellG (tag p s b (inLab en))) := by
  intro equal
  have has : 'V' ∈ (Tile.Construction.Frames.Frozen.label f
      (spellG (tag p s b (inLab en)))).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (incoming_hasV p s b en hen)
  exact frame_noV a h j (equal.symm ▸ has)

end SourceGrammar

private theorem no_tilde_frame (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;> simp [Tile.Construction.Frames.Frozen.label,
                      Tile.Construction.Frames.Frozen.suffix, String.toList_append, h] <;> decide

private theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

private theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

private theorem mode_marker (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port =>
    exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

private theorem gate_receiving (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

private theorem boundary_non_gate (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  have tagged : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

/-- The nongate fold keeps the intrinsic DELAY gate tag. All other actual
labels have a mode marker, except the literal unused excursion fallback. -/
theorem delay_boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en))) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu, q, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_receiving mu q))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (incoming_receiving p s b en hen))
          equal).2
    exact notGate mu q bases.symm
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu, q, same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q k i, g = .excursion mu q k i
  · obtain ⟨mu, q, k, i, rfl⟩ := excursion
    exact SourceGrammar.noV_ne_incoming "UNUSED-EXCURSION-LABEL" (by decide)
      j p s b en hen f equal
  have nonexcursion : ∀ mu q k i, g ≠ .excursion mu q k i := by
    intro mu q k i same; exact excursion ⟨mu, q, k, i, same⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  have avoids : '~' ∉ (Tile.Construction.Frames.Frozen.label f
      (spellG (tag p s b (inLab en)))).toList :=
    no_tilde_frame _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids _
      (incoming_canonical p s b en hen)) f
  exact avoids (equal ▸ has)

/-- Full original DELAY component source membership is pulled back at the
queried physical face, without guessing its assigned source input. -/
theorem delay_receiver_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q) :
    t (rot f en.ind) ≠ Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
        (rot f en.ind) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [framed_incoming_face p s b en hen f,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, native, labels⟩ := Option.map_eq_some_iff.mp equal
  exact delay_boundary_ne g j p s b en hen f notGate labels

/-- Nongate receiving ownership for the complete original F union. -/
theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q)
    (face : t (rot f en.ind) = Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
        (rot f en.ind)) :
    t = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact Tile.Construction.Travel.TrvStationInverse.travel_station_inverse p s b en hen u hu f j
        face
  · exact (delay_receiver_ne j t ht p s b en hen f notGate face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (Tile.Construction.Passes.Lift.LftTravelReceiver.lft_travel_receiver_ne p s b en hen u hu
        f j face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_receiver_ne p s b en hen u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_receiver_ne p s b en hen u hu f j face).elim

namespace QueryHeads
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
/-- Literal grammar of the original TRV receiving serializer. LO and guide
fork retain their actual state-name root, which matters for foreign seams. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTRV.",
   "c43-r1-north[north17[base,lo[o,o:kTRV.",
   "c43-r1-north[north17[base,ln[", "c43-r1-north[north17[base,bi[",
   "c43-r1-north[north17[base,cp[", "c43-r1-north[north17[base,branch[",
   "c43-r1-north[north17[base,q[", "c43-r1-north[north17[base,d[",
   "c43-r1-north[north17[base,sa[", "c43-r1-north[north17[base,store[",
   "c43-r1-north[north17[base,np[", "c43-r1-north[north17[base,even-jog[",
   "c43-r1-north[north17[base,even-drop[", "c43-r1-north[north17[base,odd-repair[",
   "c43-r1-north[north17[base,return[", "c43-r1-north[north17[bridge,",
   "c43-r1-guide-in[", "c43-r1-edge[guide,",
   "c43-r1-guide-fork[e,TRV.", "c43-r1-guide-fork[o,TRV."]

open Lean Elab Tactic Meta in
elab "trv_query_stem_step" : tactic => do
  let t ← getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply StemIn.append)
    else if let .lit (.strVal _) := s.consumeMData then
      `(tactic| exact StemIn.lit (by decide))
    else throwError "not an original literal query head: {s}"
  evalTactic tac

private theorem name_prefix (s : State) :
    ∃ tail, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ tail := by
  obtain ⟨tail, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  rw [String.toList_append]
  rw [show ("TRV.").toList = ['T', 'R', 'V', '.'] by decide]
  rw [String.toList_ofList]
  exact h

private theorem north (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    StemIn heads (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨tail, h⟩ := name_prefix s
    cases p <;> dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,
          Tile.Construction.Travel.TrvSpelling.sourceStateName,
      Tile.Construction.Travel.TrvSpelling.paritySpell] <;> rw [h]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat trv_query_stem_step
  | _ =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat trv_query_stem_step

private theorem guide (p : Parity) (s : State) (g :
    Tile.Construction.Travel.TrvSpelling.GuidePort) :
    StemIn heads (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g with
  | fork =>
    obtain ⟨tail, h⟩ := name_prefix s
    cases p <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell,
      Tile.Construction.Travel.TrvSpelling.paritySpell] <;> rw [h]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat trv_query_stem_step
  | _ =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell]
    all_goals repeat trv_query_stem_step

/-- The head grammar is derived from the actual entry and excludes only
its impossible local reset alternative. -/
theorem incoming (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    HeadIn heads (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  apply HeadIn.of_stemIn
  apply StemIn.append
  rcases station_class _ (incoming_canonical p s b en hen) with
    ⟨g, hg⟩ | ⟨q, x, g, hg⟩ | ⟨_, q, x, hg⟩
  · rw [hg]; exact north g
  · rw [hg]; exact guide q x g
  · have hc := Tile.Construction.Travel.TrvLabelDir.reset_c7 q x
    rw [← hg] at hc
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7 p s b en hen with h | h | h <;>
      exact (absurd (char7_eq h hc) (by decide))
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

/-- Reuse the checked original catalogue source grammars, preserving all
arbitrary payloads behind their literal heads. The four shared-source
families are handled separately by their actual semantic generators. -/
theorem regular_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  have grammar : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a heads := by
    cases family with
    | bgate j => exact ⟨_, bgate_grammar j, by stem_sep⟩
    | bgateSide side j => exact ⟨_, bgateSide_grammar side j, by stem_sep⟩
    | cbp side => exact ⟨_, cbp_grammar side, by stem_sep⟩
    | cdprime j => exact ⟨_, cdprime_grammar j, by stem_sep⟩
    | drp j => exact ⟨_, Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j, by stem_sep⟩
    | f j => exact (nonF j rfl).elim
    | fan side => exact ⟨_, fan_grammar side, by stem_sep⟩
    | fup side => exact ⟨_, fup_grammar side, by stem_sep⟩
    | leg j => exact ⟨_, leg_grammar j, by stem_sep⟩
    | originGate j => exact ⟨_, originGate_grammar j, by stem_sep⟩
    | originProbeRace j => exact ⟨_, originProbeRace_grammar j, by stem_sep⟩
    | originRetCd j => exact ⟨_, originRetCd_grammar j, by stem_sep⟩
    | originSeal j => exact ⟨_, originSeal_grammar j, by stem_sep⟩
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact ⟨_, q6eStitch_grammar j, by stem_sep⟩
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact ⟨_, race55_grammar j, by stem_sep⟩
    | ret j => exact ⟨_, ret_grammar j, by stem_sep⟩
    | retSide side j => exact ⟨_, retSide_grammar side j, by stem_sep⟩
    | seed => exact ⟨_, seed_grammar, by stem_sep⟩
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal)
    (incoming p s b en hen f)

namespace Z10Source
/-- Source grammar refinement of the actual DROP landing port; PRIVATE
prefixes remain arbitrary and are never claimed to omit V. -/
def zheads : List String :=
  ["c43-word-", "DRP7_Q6SER_PRIVATE:", "c43-r1-DRP7:", "DRP7:", "c43-r1-B0:",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER."]

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn zheads (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> sde_tac

theorem root_stem : StemIn zheads Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  sde_tac

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn zheads l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn zheads (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · sde_tac
  · sde_tac

theorem bridge_stem (g : String) (k : Nat) : StemIn zheads (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  sde_tac

theorem oldLaunch_stem : StemIn zheads (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  sde_tac

theorem portLabel_stem : StemIn zheads Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  sde_tac

theorem private_prefix_stem (g : String) : StemIn zheads ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  sde_tac

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop
end Z10Source

/-- The Q6D original HEAD source is decoded, rather than inferred from its
orientation or a finite row number. -/
theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ equal
  obtain ⟨q, source⟩ := source
  rcases source with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact SourceGrammar.noV_ne_incoming _ (SourceGrammar.q6_label_noV _) j
      p s b en hen f render.symm

/-- Q6E uses the entire original source union and actual frame image. -/
theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨u, hu, d, a, source, render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i
      e _ equal
  obtain ⟨k, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  exact SourceGrammar.noV_ne_incoming a
    (SourceGrammar.q6e_base_noV k d a source) j p s b en hen f render.symm

/-- The actual Z10B seed/DROP source has separating heads; the actual core
uses the independently checked semantic discriminator. -/
theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j
      i e _ equal
  rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · have query := incoming p s b en hen f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := Z10Source.zheads) (by stem_sep)
      ((Z10Source.seed_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Seed.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · have query := incoming p s b en hen f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := Z10Source.zheads) (by stem_sep)
      ((Z10Source.drop_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Drop.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · exact SourceGrammar.noV_ne_incoming a (SourceGrammar.q6_core_noV i _ a hi)
      j p s b en hen f render

/-- Exhaustive original pre-P5 inventory fold. Only F returns a receiver;
all non-F constructors are excluded by their original source generators. -/
theorem nonF_ne (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  by_cases hd : ∃ j, family = .q6d j
  · obtain ⟨j, rfl⟩ := hd
    exact q6d_ne j t owned e p s b en hen f
  by_cases he : ∃ j, family = .q6e j
  · obtain ⟨j, rfl⟩ := he
    exact q6e_ne j t owned e p s b en hen f
  by_cases hz : ∃ j, family = .z10b j
  · obtain ⟨j, rfl⟩ := hz
    exact z10_ne j t owned e p s b en hen f
  exact regular_ne family nonF (fun j h => hd ⟨j,h⟩) (fun j h => he ⟨j,h⟩)
    (fun j h => hz ⟨j,h⟩) t owned e p s b en hen f

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

private theorem fresh_head (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    StemIn ["!"] (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame, ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply StemIn.append
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') := by
    unfold Tile.Construction.Passes.Delay.DepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList
        (['!'] ++ List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

private theorem new_receiver_ne (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) (p : Parity) (s : State)
        (b : Bool)
    (en : Ent) (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
        Tile.Construction.Family.F0DelayTagged.gateBase mu q) :
    t (rot f en.ind) ≠ Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
        (rot f en.ind) := by
  intro equal
  rw [framed_incoming_face p s b en hen f] at equal
  obtain ⟨a, j, i, rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    reset | fresh | final
  · exact delay_boundary_ne _ j p s b en hen f notGate reset.2.2.symm
  · obtain ⟨n, spelling⟩ := fresh
    have query := QueryHeads.incoming p s b en hen f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by stem_sep) (fresh_head _ j) query
  · obtain ⟨d, label, final, direction, spelling⟩ := final
    exact delay_boundary_ne label j p s b en hen f notGate spelling.symm

private theorem seam_receiver_ne (j : Fin 4) (q : Bool)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) := by
  intro face
  rw [framed_incoming_face p s b en hen f] at face
  by_cases output : rot f en.ind = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir
      j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := QueryHeads.incoming p s b en hen f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by stem_sep)
      (seam_grammar (j+2) q) query
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact QueryHeads.nonF_ne (.z10b j) (by intro k h; cases h)
      _ old _ p s b en hen f face

/-- Whole installed inventory inverse on the actual receiving face, for
exactly the same physical tile supplied by membership. No inventory frame
closure or designated source-owner assumption is used. -/
theorem star_station (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    u = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by
  by_cases gate : ∃ mu q, spellG (tag p s b (inLab en)) =
      Tile.Construction.Family.F0DelayTagged.gateBase mu q
  · obtain ⟨mu, q, equal⟩ := gate
    exact gate_receiver p s b en hen u hu f mu q equal face
  have nongate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q := by
    intro mu q equal; exact gate ⟨mu, q, equal⟩
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old, surviving⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, surviving⟩ | ⟨j, q, side, rfl⟩
    · obtain ⟨family, source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j, rfl⟩ := isF
        exact f_receiver j u source p s b en hen f nongate face
      · rw [framed_incoming_face p s b en hen f] at face
        exact (QueryHeads.nonF_ne family (fun j equal => isF ⟨j,equal⟩)
          u source _ p s b en hen f face).elim
    · exact (seam_receiver_ne j q p s b en hen f face).elim
  · exact (new_receiver_ne u fresh p s b en hen f nongate face).elim

/-- The original independent-frame statement is recovered using the
actual suffix and source closing bracket. Rendering is never treated as
a group action on previously rendered strings. -/
theorem star_station_framed (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    Tile.Construction.Frames.Frozen.tile g u = Tile.Construction.Frames.Frozen.tile f
        (strTile p s b en) := by
  by_cases zero : g.val = 0
  · have gz : g = 0 := Fin.ext zero
    subst g
    simpa only [Tile.Construction.Frames.Frozen.tile_zero] using
      star_station p s b en hen u hu f (by simpa only [Tile.Construction.Frames.Frozen.tile_zero]
                                              using face)
  have labelled := face
  rw [framed_incoming_face p s b en hen f, Tile.Construction.Frames.Frozen.tile_apply] at labelled
  obtain ⟨a, native, labels⟩ := Option.map_eq_some_iff.mp labelled
  have nonzero : f.val ≠ 0 := by
    intro fz
    rw [Tile.Construction.Travel.TrvComponentOrient.label_zero_eq f fz] at labels
    have closed := station_endsBr _ (incoming_canonical p s b en hen)
    change (spellG (tag p s b (inLab en))).toList.getLast? = some ']' at closed
    rw [← labels, Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 g zero a] at closed
    exact Tile.Construction.Travel.TrvComponentOrient.lastChar_ne g zero (Option.some.inj closed)
  have frames : g = f := by
    have chars := Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 g zero a
    rw [labels, Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 f nonzero] at chars
    have same := Option.some.inj chars
    revert same zero nonzero
    fin_cases g <;> fin_cases f <;> decide
  subst f
  have base := Tile.Construction.Frames.Frozen.label_injective g labels
  rw [base] at native
  have input : u en.ind = some (spellG (tag p s b (inLab en))) := by
    simpa only [rot, Equiv.symm_apply_apply] using native
  have atZero : u (rot (0 : Fin 4) en.ind) =
      Tile.Construction.Frames.Frozen.tile 0 (strTile p s b en) (rot 0 en.ind) := by
    rw [Tile.Construction.Frames.Frozen.tile_zero]
    have zero_dir : rot (0 : Fin 4) en.ind = en.ind := by
      rcases en.ind with ⟨axis, sign⟩
      fin_cases axis <;> cases sign <;> rfl
    rw [zero_dir]
    exact input.trans (incoming_face p s b en hen).symm
  have original : u = strTile p s b en := by
    simpa only [Tile.Construction.Frames.Frozen.tile_zero] using star_station p s b en hen u hu 0
        atZero
  exact congrArg (Tile.Construction.Frames.Frozen.tile g) original

namespace ResetReceiver
open Tile.Construction.Travel.TrvComponentOrient
open Tile.Construction.Family.FOrientCore

private theorem context (p q : Parity) (k l : Tile.Construction.Travel.TrvKey.Key)
    (equal : Tile.Construction.Travel.TrvRoute.resetStart p k =
        Tile.Construction.Travel.TrvRoute.resetStart q l) :
    p = q ∧ k = l := by
  have outer : "c43-r1-reset-start[" ++ Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k = "c43-r1-reset-start[" ++
          Tile.Construction.Travel.TrvSpelling.paritySpell q ++
        "," ++ Tile.Construction.Travel.TrvKey.keyName l := (String.append_left_inj "]").mp equal
  have inner : Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k =
      Tile.Construction.Travel.TrvSpelling.paritySpell q ++ "," ++
          Tile.Construction.Travel.TrvKey.keyName l :=
    (String.append_right_inj "c43-r1-reset-start[").mp
      (by simpa only [String.append_assoc] using outer)
  have lists := congrArg String.toList inner
  simp only [String.toList_append,
    show (",").toList = [','] by decide] at lists
  cases p <;> cases q <;>
    simp [Tile.Construction.Travel.TrvSpelling.paritySpell] at lists
  all_goals exact ⟨rfl, Tile.Construction.Travel.TrvKey.keyName_injective
      (String.toList_injective lists)⟩

/-- Native keyed reset receiver: original membership, orientation and
spelling determine the complete actual tail-head tile. -/
theorem native (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile j t (rot f ym) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k))) :
    Tile.Construction.Frames.Frozen.tile j t = Tile.Construction.Frames.Frozen.tile f
        (tail0Tile p k) := by
  have receiving : RecvDir (Tile.Construction.Travel.TrvRoute.resetStart p k) ym :=
    Or.inr (Or.inr ⟨p,k,rfl,rfl⟩)
  rcases mem_trv_cases t ht with
    ⟨q,s,b,en,hen,rfl⟩ | ⟨q,l,r,rfl⟩ | ⟨q,l,rfl⟩
  · obtain ⟨_, direction, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      trv_functional trv_safe (station_oriented q s b en hen) _ ym receiving f j face
    have source := incoming_face q s b en hen
    have equal := Option.some.inj (source.symm.trans input)
    exact (Tile.Construction.Travel.TrvStationInverse.spellG_tag_ne_resetStart q s b en hen p k
        equal).elim
  · obtain ⟨_, direction, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      trv_functional trv_safe (role_oriented q l r) _ ym receiving f j face
    rw [role_in] at input
    exact (Tile.Construction.Travel.TrvLabelDir.port_rst q l (inPort r) p k
        (Option.some.inj input)).elim
  · obtain ⟨frames, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      trv_functional trv_safe (tail0_oriented q l) _ ym receiving f j face
    rw [tail0_ym] at input
    obtain ⟨rfl,rfl⟩ := context q p l k (Option.some.inj input)
    rw [frames]
private theorem query_recv (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    RecvDir (Tile.Construction.Travel.TrvRoute.resetStart p k) ym := Or.inr (Or.inr ⟨p,k,rfl,rfl⟩)

private theorem query_hasV (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (Tile.Construction.Family.FReceivingCompat.trv_key_hasV k))

private theorem noV_ne (a : String) (h : 'V' ∉ a.toList) (j : Fin 4)
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  intro equal
  have has : 'V' ∈ (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Travel.TrvRoute.resetStart p k)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (query_hasV p k)
  exact SourceGrammar.frame_noV a h j (equal.symm ▸ has)

private theorem tdm_ne (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : OrientedBy TdmTrv t i := mono (fun _ _ h => Or.inl h) hi
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    tdmTrv_functional tdmTrv_safe ho _ ym (Or.inr (query_recv p k)) f j face
  exact Tile.Construction.Passes.Tdm.CrossOrient.trv_route_reset_avoids p k
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (hi.1 _ input))

private theorem tdn_ne (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ ym (Or.inl (query_recv p k)) f j face
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids (hi.1 _ input)).2 (query_hasV p k)

private theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu,q,rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (frame_eq (recvDir_fs (gate_receiving mu q))
      (recvDir_fs (query_recv p k)) equal).2
    have hc := Tile.Construction.Travel.TrvLabelDir.northPort_c7
      (.lo q (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) 3)
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3, bases] at hc
    exact absurd (char7_eq hc (rst_c7 p k)) (by decide)
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu,q,same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q key i, g = .excursion mu q key i
  · obtain ⟨mu,q,key,i,rfl⟩ := excursion
    exact noV_ne "UNUSED-EXCURSION-LABEL" (by decide) j p k f equal
  have nonexcursion : ∀ mu q key i, g ≠ .excursion mu q key i := by
    intro mu q key i same; exact excursion ⟨mu,q,key,i,same⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  exact no_tilde_frame _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_route_reset_avoids p k) f
      (equal ▸ has)

private theorem dly_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t (rot f ym) ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g j p k f labels

private theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4)
    (face : t (rot f ym) = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k))) :
    t = Tile.Construction.Frames.Frozen.tile f (tail0Tile p k) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact native p k u hu f j face
  · exact (dly_ne j t ht p k f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (Tile.Construction.Passes.Lift.LftTravelResetReceiver.lft_travel_reset_receiver_ne p k u
        hu f j face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne p k u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_ne p k u hu f j face).elim

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
private def heads : List String :=
  ["c43-r1-reset-start[e,TRV", "c43-r1-reset-start[o,TRV"]

private theorem query_head (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    HeadIn heads (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  obtain ⟨tail,h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  have key : Tile.Construction.Travel.TrvKey.keyName k = "TRV" ++ String.ofList tail := by
    apply String.toList_injective
    rw [String.toList_append]
    rw [show ("TRV").toList = ['T','R','V'] by decide]
    rw [String.toList_ofList]
    exact h
  apply HeadIn.of_stemIn
  apply StemIn.append
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  rw [key]
  cases p <;> dsimp only [Tile.Construction.Travel.TrvSpelling.paritySpell]
  all_goals simp only [← String.append_assoc, String.reduceAppend]
  all_goals repeat trv_query_stem_step

private theorem regular_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  have grammar : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a heads := by
    cases family with
    | bgate j => exact ⟨_, bgate_grammar j, by stem_sep⟩
    | bgateSide side j => exact ⟨_, bgateSide_grammar side j, by stem_sep⟩
    | cbp side => exact ⟨_, cbp_grammar side, by stem_sep⟩
    | cdprime j => exact ⟨_, cdprime_grammar j, by stem_sep⟩
    | drp j => exact ⟨_, Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j, by stem_sep⟩
    | f j => exact (nonF j rfl).elim
    | fan side => exact ⟨_, fan_grammar side, by stem_sep⟩
    | fup side => exact ⟨_, fup_grammar side, by stem_sep⟩
    | leg j => exact ⟨_, leg_grammar j, by stem_sep⟩
    | originGate j => exact ⟨_, originGate_grammar j, by stem_sep⟩
    | originProbeRace j => exact ⟨_, originProbeRace_grammar j, by stem_sep⟩
    | originRetCd j => exact ⟨_, originRetCd_grammar j, by stem_sep⟩
    | originSeal j => exact ⟨_, originSeal_grammar j, by stem_sep⟩
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact ⟨_, q6eStitch_grammar j, by stem_sep⟩
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact ⟨_, race55_grammar j, by stem_sep⟩
    | ret j => exact ⟨_, ret_grammar j, by stem_sep⟩
    | retSide side j => exact ⟨_, retSide_grammar side j, by stem_sep⟩
    | seed => exact ⟨_, seed_grammar, by stem_sep⟩
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal) (query_head p k f)

private theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ equal
  obtain ⟨q,source⟩ := source
  rcases source with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    exact noV_ne _ (SourceGrammar.q6_label_noV _) j p k f render.symm

private theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨u,hu,d,a,source,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _
      equal
  obtain ⟨index,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  exact noV_ne a (SourceGrammar.q6e_base_noV index d a source) j p k f render.symm

private theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i
      e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · have query := query_head p k f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := QueryHeads.Z10Source.zheads) (by stem_sep)
      ((QueryHeads.Z10Source.seed_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Seed.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · have query := query_head p k f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := QueryHeads.Z10Source.zheads) (by stem_sep)
      ((QueryHeads.Z10Source.drop_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Drop.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · exact noV_ne a (SourceGrammar.q6_core_noV i _ a hi) j p k f render

private theorem nonF_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  by_cases hd : ∃ j, family = .q6d j
  · obtain ⟨j,rfl⟩ := hd
    exact q6d_ne j t owned e p k f
  by_cases he : ∃ j, family = .q6e j
  · obtain ⟨j,rfl⟩ := he
    exact q6e_ne j t owned e p k f
  by_cases hz : ∃ j, family = .z10b j
  · obtain ⟨j,rfl⟩ := hz
    exact z10_ne j t owned e p k f
  exact regular_ne family nonF (fun j h => hd ⟨j,h⟩) (fun j h => he ⟨j,h⟩)
    (fun j h => hz ⟨j,h⟩) t owned e p k f

private theorem new_ne (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (f : Fin 4) :
    t (rot f ym) ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k)) := by
  intro equal
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    reset | fresh | final
  · exact boundary_ne _ j p k f reset.2.2.symm
  · obtain ⟨n,spelling⟩ := fresh
    have query := query_head p k f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by stem_sep) (fresh_head _ j) query
  · obtain ⟨d,label,final,direction,spelling⟩ := final
    exact boundary_ne label j p k f spelling.symm

private theorem seam_ne (j : Fin 4) (q : Bool) (p : Parity)
    (k : Tile.Construction.Travel.TrvKey.Key)
    (f : Fin 4) : Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k)) := by
  intro face
  by_cases output : rot f ym = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := query_head p k f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by stem_sep) (seam_grammar (j+2) q) query
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact nonF_ne (.z10b j) (by intro j h; cases h) _ old _ p k f face

/-- Full original installed keyed reset receiver, needed at the actual
last station fork. The actual key is derived by the raw consumer, not added
to its caller's assumptions. -/
theorem star_reset (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f ym) = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.resetStart p k))) :
    u = Tile.Construction.Frames.Frozen.tile f (tail0Tile p k) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old,surviving⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,surviving⟩ | ⟨j,q,side,rfl⟩
    · obtain ⟨family,source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j,rfl⟩ := isF
        exact f_receiver j u source p k f face
      · exact (nonF_ne family (fun j equal => isF ⟨j,equal⟩) u source _ p k f face).elim
    · exact (seam_ne j q p k f face).elim
  · exact (new_ne u fresh p k f face).elim

end ResetReceiver

namespace SourceRoute
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir
    exitCell exitLab)
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)
open Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource
noncomputable section

private abbrev stationState (word : WordVersion) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) : State := Engine.stateAt (.travel mode) word.bits col.val
private abbrev stationEntries (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) : List Ent :=
  entsT p (word.bits[col.val]'col.isLt)
    (written (stationState word mode col) (word.bits[col.val]'col.isLt))

private def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

private theorem checked_at (p : Parity) (b final : Bool) (pred : Pt) (xs : List Ent)
    (checked : stationCk p b final pred xs = true)
    (i : Nat) (en : Ent) (current : xs[i]? = some en) :
    (∃ next, xs[i+1]? = some next ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        next.ind.opposite next.c (inLab next) = true) ∨
    (xs[i+1]? = none ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        (exitDir final) (exitCell final) (exitLab final) = true) := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        simp only [stationCk,Bool.and_eq_true] at checked
        exact Or.inr ⟨rfl,checked.2⟩
      | succ i => simp at current
    | cons second rest =>
      simp only [stationCk,Bool.and_eq_true] at checked
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        exact Or.inl ⟨second,rfl,checked.1.2⟩
      | succ i =>
        have same : previous pred (first::second::rest) (i+1) =
            previous first.c (second::rest) i := by
          cases i with
          | zero => rfl
          | succ n =>
            have bound : n < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        simpa only [List.getElem?_cons_succ,same] using
          ih first.c checked.2 i current

private def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0
private def renderEntry (f : NativeFrame) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    Tile.Construction.Frames.Frozen.tile f.turn
      (strTile p (stationState word mode col) (word.bits[col.val]'col.isLt) en))

private theorem station_moves (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (f : Fin 4) :
    (SourcePiece.travelStation word p mode col).moves f =
      (stationEntries word p mode col).map (fun en =>
        (Position.translate (offset col.val) (P en.c),
          Tile.Construction.Frames.Frozen.tile f (strTile p (stationState word mode col)
              (word.bits[col.val]'col.isLt) en))) := by
  simp only [SourcePiece.moves, shiftMoves, List.map_map, plainTile_eq]
  rw [Tile.Construction.Travel.J.stationPiece_eqT p (stationState word mode col)
      (word.bits[col.val]'col.isLt),
    ← Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map]
  rw [columnOrigin, Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
  rfl

private theorem station_length (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) :
    (r.source.moves r.frame.turn).length = (stationEntries word p mode col).length := by
  rw [source,station_moves,List.length_map]

private theorem station_move (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) :
    r.localMove = renderEntry r.frame word p mode col
      ((stationEntries word p mode col)[r.index.val]'(lt_of_lt_of_eq r.index.isLt
        (station_length word p mode col r source))) := by
  unfold Occurrence.localMove
  simp only [source,station_moves,List.getElem_map]
  rfl

/-- Read the original previous tile with an independent natural index.
The explicit source bound avoids rewriting the type of a retained Fin. -/
private theorem previous_source (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col)
    (k : Nat) (hk : k < (r.source.moves r.frame.turn).length) (nonzero : k ≠ 0) :
    ((r.source.moves r.frame.turn)[k-1]'(by omega)).1 = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC (stationEntries word p mode col)
          k)) := by
  have bound : k-1 < (stationEntries word p mode col).length := by
    have eq := station_length word p mode col r source
    omega
  have moves : r.source.moves r.frame.turn =
      (stationEntries word p mode col).map (fun en =>
        (Position.translate (offset col.val) (P en.c),Tile.Construction.Frames.Frozen.tile
            r.frame.turn
          (strTile p (stationState word mode col) (word.bits[col.val]'col.isLt) en))) :=
    source ▸ station_moves word p mode col r.frame.turn
  have oldBound : k-1 < (r.source.moves r.frame.turn).length := by omega
  have mapped := congrArg (fun ys : List StringMove => ys[k-1]?) moves
  simp only [List.getElem?_map,List.getElem?_eq_getElem oldBound,
    List.getElem?_eq_getElem bound,Option.map_some,Option.some.injEq] at mapped
  rw [mapped]
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have kb : k < (stationEntries word p mode col).length := by omega
    simp only [previous,Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem kb]
    rfl

private theorem predecessor (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) :
    r.predecessorLocal = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC (stationEntries word p mode col)
          r.index.val)) := by
  unfold Occurrence.predecessorLocal
  split
  next zero =>
    simp only [zero,previous,source,SourcePiece.producer]
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  next nonzero =>
    exact previous_source word p mode col r source r.index.val r.index.isLt nonzero

private theorem choice_none (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) : r.choice = none := by
  have h := r.choice_eq
  have zero : r.source.choiceReached r.index.val = false := by
    generalize r.index.val = k
    rw [source]
    rfl
  rw [zero] at h
  cases chosen : r.choice with
  | none => rfl
  | some v => rw [chosen] at h; cases h

private theorem serial_target (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) (ref : EntryRef)
    (more : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (r.source.moves r.frame.turn)[r.index.val+1] := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
      ⟨r.index.val+1,more⟩,none,
    by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold ChoiceStep
    rw [choice_none word p mode col r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl


private theorem head_entry (p : Parity) (b w : Bool) :
    ∃ en, (entsT p b w).head? = some en ∧ en.c = (-1,1,1) ∧
      en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu ∧ en.ind = zm := by
  obtain ⟨en,hh,hc,ht⟩ := (allShapesT p b w).head
  refine ⟨en,hh,hc,ht,?_⟩
  cases station : Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w with
  | nil => simp [Tile.Construction.Travel.J.entsT,station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Travel.J.entsT,station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1,1,1) at hc
    rw [hc]
    rfl

private theorem lu_read_independent (p : Parity) (state : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p state b .lu =
        Tile.Construction.Travel.TrvReader.readerTile p state false .lu := by
  funext d
  rcases d with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> rfl

private theorem station_head (f : NativeFrame) (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (col : Fin word.bits.length) :
    ((SourcePiece.travelStation word p mode col).moves f.turn).head? = some
      (Position.translate (offset col.val) (pos (-1) 1 1),
          Tile.Construction.Frames.Frozen.tile f.turn
        (Tile.Construction.Travel.TrvReader.readerTile p (stationState word mode col)
            false .lu)) := by
  simp only [SourcePiece.moves, shiftMoves, List.head?_map]
  rw [Tile.Construction.Arm.Parents.Travel.station_head p (stationState word mode col)
    (word.bits[col.val]'col.isLt)]
  simp only [Option.map_some]
  rw [plainTile_eq, lu_read_independent p (stationState word mode col)
      (word.bits[col.val]'col.isLt),
    columnOrigin, Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
  rfl

private theorem station_last (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove = (Position.translate (offset col.val) (pos 31 1 0),
        Tile.Construction.Frames.Frozen.tile r.frame.turn
      (Tile.Construction.Travel.TrvStation.forkTile p (stationState word mode col)
          (word.bits[col.val]'col.isLt))) := by
  have endpoint : (r.source.moves r.frame.turn).getLast? = some
      (Position.translate (offset col.val) (pos 31 1 0),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Travel.TrvStation.forkTile p (stationState word mode col)
            (word.bits[col.val]'col.isLt))) := by
    rw [source]
    simp only [SourcePiece.moves, shiftMoves, List.getLast?_map]
    rw [Tile.Construction.Arm.Parents.Travel.station_last p (stationState word mode col)
        (word.bits[col.val]'col.isLt)]
    simp only [plainTile_eq]
    rw [columnOrigin, Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt,Option.some.injEq] at endpoint
  exact endpoint

private theorem next_target (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (more : col.val+1 < word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧ after.parent = r.ref ∧
      after.choice = none ∧ after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (Position.translate (offset col.val) (pos 31 1 1),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.step
            (stationState word mode col)
          (word.bits[col.val]'col.isLt)) false .lu)) := by
  let next : Fin word.bits.length := ⟨col.val+1,more⟩
  have nonempty : 0 < ((SourcePiece.travelStation word p mode next).moves r.frame.turn).length := by
    have h := station_head r.frame word p mode next
    cases xs : ((SourcePiece.travelStation word p mode next).moves r.frame.turn) with
    | nil => simp [xs] at h
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,.travelStation word p mode next,r.frame,by trivial,
    by simpa only [source,SourcePiece.context] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.travelNext word p mode col next rfl) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word p mode col r source).symm),
    rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [station_last word p mode col r source last]
    change Position.translate (columnOrigin word.bits.length next.val) (pos (-1) 1 0) = _
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl next.isLt]
    funext axis
    fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
  · have first := station_head r.frame word p mode next
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    change ((SourcePiece.travelStation word p mode next).moves r.frame.turn)[0] = _
    rw [first]
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
    · have stateNext : stationState word mode next = Tile.Construction.Travel.TrvControl.step
          (stationState word mode col) (word.bits[col.val]'col.isLt) :=
        Tile.Construction.Arm.Parents.Travel.stateAt_next mode word.bits col.val col.isLt
      rw [stateNext]

private theorem reset_target (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (terminal : col.val+1 = word.bits.length) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits)=some (.live key)) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧ after.parent = r.ref ∧
      after.choice = none ∧ after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (Position.translate (offset col.val) (pos 31 2 0),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p key)) := by
  let piece := SourcePiece.travelRoute word p mode key live
  have first : (piece.moves r.frame.turn).head? = some
      (Position.translate (offset col.val) (pos 31 2 0),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p key)) := by
    change some (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Out.BtermLiftJ.headCell (word.bits.length-1)),
      plainTile r.frame.turn (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Travel.J.spellRL p key) Tile.Construction.Travel.J.tail0RL)) = _
    rw [plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · have eq : word.bits.length-1=col.val := by omega
      rw [eq]
      funext axis
      fin_cases axis <;> simp [Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh,offset,Position.translate,pos] <;> ring
    · rfl
  have nonempty : 0 < (piece.moves r.frame.turn).length := by
    cases xs : piece.moves r.frame.turn with
    | nil => simp [xs] at first
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,piece,r.frame,by trivial,
    by simpa only [source,SourcePiece.context,piece] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.travelReset word p mode col terminal key live) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word p mode col r source).symm),
    rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [station_last word p mode col r source last]
    change Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0) = _
    have eq : word.bits.length-1=col.val := by omega
    rw [eq,columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  · change (piece.moves r.frame.turn)[0] = _
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    exact first

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- The original registered source's own canonical outgoing ancestry supplies
the live route key, at an already earlier Tower rank. -/
private theorem live_key (T : Tower raw N) (a : history.NonseedOccurrence)
    (ha : history.rank a<N) (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
        (col : Fin word.bits.length)
    (source : r.source=.travelStation word p mode col) :
    ∃ key, Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits)=some (.live key) := by
  obtain ⟨root,bay,_,canonical,stage,_,idx,i,atBefore⟩ :=
    Tile.Construction.Tower.Outputs.outgoingEnvelopeB raw N T a ha r registered
  have context : r.source.context = ⟨word,.travel p mode⟩ := by rw [source]; rfl
  rw [context] at atBefore
  exact Tile.Construction.Arm.Parents.travel_at_live word p mode
    (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb canonical) atBefore

private theorem guard_blocked (word : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .travelStation word p mode col) (q : Pt)
    (member : q ∈ [readGuardC (word.bits[col.val]'col.isLt),
      exitGuardC (decide (col.val+1 = word.bits.length))]) :
    r.frame.place (Position.translate (offset col.val) (P q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [stage,source,SourcePiece.context,Option.elim_some,needs]
  have read : (⟨.read col.val (word.bits[col.val]'col.isLt),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits[col.val]'col.isLt)))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have stop : (⟨.exit col.val (decide (col.val+1 = word.bits.length)),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (col.val+1 = word.bits.length))))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · refine List.mem_map.mpr ⟨_,read,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases word.bits[col.val] <;> rfl
  · refine List.mem_map.mpr ⟨_,stop,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases decide (col.val+1 = word.bits.length) <;> rfl


theorem raw_trv_station_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (source : r.source = .travelStation word p mode col) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let b := word.bits[col.val]'col.isLt
  let state := stationState word mode col
  let xs := stationEntries word p mode col
  have bound : r.index.val < xs.length := lt_of_lt_of_eq r.index.isLt
      (station_length word p mode col r source)
  let en := xs[r.index.val]'bound
  have member : en ∈ stationEntries word p mode col := List.getElem_mem bound
  have move : r.localMove = renderEntry r.frame word p mode col en :=
      station_move word p mode col r source
  have tile : r.tile = Tile.Construction.Frames.Frozen.tile r.frame.turn
      (strTile p state b en) := congrArg Prod.snd move
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d = e :=
      Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := by exact de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset col.val) (nbr (P en.c) d)) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [move,←direction]
    change nbr (r.frame.place (Position.translate (offset col.val) (P en.c)))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate]
  have selected := checked_at p b (decide (col.val+1=word.bits.length))
      Tile.Construction.Passes.Lift.Lift1J.parentC xs
    ((allShapesT p b (written state b)).ck _) r.index.val en (List.getElem?_eq_getElem bound)
  have choose (out : Direction 3) (nextC : Pt) (lab : LL)
      (checked : stepOK [readGuardC b,exitGuardC (decide (col.val+1=word.bits.length))]
        (previous Tile.Construction.Passes.Lift.Lift1J.parentC xs r.index.val) en out nextC lab =
            true) :
      d = out ∧ mv en.c out = nextC ∧ en.t out = some lab := by
    simp only [stepOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨nextCell,parentFace⟩,notInput⟩,all⟩ := checked
    have alternatives := all d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,ne_eq,
      Option.isNone_iff_eq_none,List.contains_cons,List.contains_nil,Bool.or_false] at alternatives
    refine ⟨?_,nextCell,parentFace⟩
    rcases alternatives with ((forward | ⟨input,back⟩) | ⟨notInput,blank⟩) | guarded
    · exact forward
    · apply False.elim
      apply fresh
      have same : (history.placement c).position = r.predecessorPosition := by
        rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,back]
        change _ = r.frame.place r.predecessorLocal
        rw [predecessor word p mode col r source]
      rw [same]
      exact List.mem_cons_self
    · obtain ⟨label,parentFace,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
        positive
      rw [tile,←de,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
      simp only [strTile,Tile.Construction.Passes.Lift.Lift1J.relabel,
        Equiv.symm_apply_apply,blank,Option.map_none] at parentFace
      cases parentFace
    · apply False.elim
      apply fresh
      rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      apply guard_blocked word p mode col r source
      simpa only [b,List.mem_cons,List.not_mem_nil,or_false] using guarded
  have receiving (out : Direction 3) (lab : LL) (forward : d=out)
      (face : en.t out = some lab) :
      (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
          out.opposite) =
        some (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Travel.J.spellT p state b lab)) := by
    obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _
        _ _ positive
    rw [tile,←de,forward,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
    simp only [strTile,Tile.Construction.Passes.Lift.Lift1J.relabel,
      Equiv.symm_apply_apply,face,Option.map_some] at parentFace
    have labels := Option.some.inj parentFace
    rw [←labels] at childFace
    change (history.placement c).tile
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out.opposite) = _
    rw [Tile.Construction.Family.OwnedFrame.turnJ_opp,←forward,de]
    exact childFace
  have moves : r.source.moves r.frame.turn = xs.map (fun x =>
      renderEntry r.frame word p mode col x) := by
    rw [source,station_moves]
    rfl
  have target : ∃ after : Occurrence, SourceGraph r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (Position.translate (offset col.val) (nbr (P en.c) d),
          (history.placement c).tile) := by
    rcases selected with ⟨next,get,checked⟩ | ⟨get,checked⟩
    · obtain ⟨nextBound,nextEq⟩ := List.getElem?_eq_some_iff.mp get
      have nextMember : next ∈ stationEntries word p mode col := List.mem_of_getElem? get
      obtain ⟨forward,cell,face⟩ := choose next.ind.opposite next.c (inLab next) checked
      have receives := receiving _ _ forward face
      rw [Direction.opposite_opposite,←Tile.Construction.Travel.J.spellG_tag p state b (inLab next)]
          at receives
      have whole := star_station p state b next nextMember _ stock r.frame.turn (by
        rw [framed_incoming_face p state b next nextMember r.frame.turn]
        exact receives)
      have more : r.index.val+1 < (r.source.moves r.frame.turn).length :=
        lt_of_lt_of_eq nextBound (station_length word p mode col r source).symm
      obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
        serial_target word p mode col r source (.birth (history.rank c)) more
      refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
      have mapped := congrArg (fun ys : List StringMove => ys[r.index.val+1]?) moves
      simp only [List.getElem?_map,get,List.getElem?_eq_getElem more,
        Option.map_some,Option.some.injEq] at mapped
      rw [afterMove,mapped]
      change (Position.translate (offset col.val) (P next.c),
        Tile.Construction.Frames.Frozen.tile r.frame.turn (strTile p state b next)) = _
      rw [whole,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]
    · have noNext : xs.length ≤ r.index.val+1 := List.getElem?_eq_none_iff.mp get
      have last : r.index.val+1 = (r.source.moves r.frame.turn).length := by
        have eq : (r.source.moves r.frame.turn).length = xs.length :=
          station_length word p mode col r source
        have oldBound := r.index.isLt
        omega
      obtain ⟨forward,cell,face⟩ := choose _ _ _ checked
      by_cases terminal : col.val+1=word.bits.length
      · simp only [terminal,decide_true,exitDir,exitCell,exitLab,ite_true] at forward cell face
        have receives := receiving _ _ forward face
        rw [show yp.opposite = ym from rfl] at receives
        change (history.placement c).tile (rot r.frame.turn ym) =
          some (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Travel.TrvSpelling.resetStartSpell p
                (Tile.Construction.Travel.TrvControl.step state b))) at receives
        have haN : history.rank a < N := by omega
        obtain ⟨key,hkey⟩ := live_key T a haN r registered word p mode col source
        have lastState : Engine.finalState (.travel mode) word.bits =
            Tile.Construction.Travel.TrvControl.step state b :=
          Tile.Construction.Arm.Parents.Travel.finalState_last mode word.bits col.val col.isLt
              terminal
        have stepKey : Tile.Construction.Travel.J.liveKey (Tile.Construction.Travel.TrvControl.step
            state b) = some key := by
          rw [← lastState]
          simp only [Tile.Construction.Travel.J.liveKey,hkey]
        have resetSpell : Tile.Construction.Travel.TrvSpelling.resetStartSpell p
            (Tile.Construction.Travel.TrvControl.step state b) =
                Tile.Construction.Travel.TrvRoute.resetStart p key :=
          Tile.Construction.Travel.J.final_reset_spellT p _ key stepKey
        rw [resetSpell] at receives
        have whole := ResetReceiver.star_reset p key _ stock r.frame.turn receives
        obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
          reset_target word p mode col r source (.birth (history.rank c)) last terminal key hkey
        refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
        rw [afterMove,whole,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]
        rfl
      · simp only [terminal,decide_false,exitDir,exitCell,exitLab,ite_false] at forward cell face
        have more : col.val+1<word.bits.length := by have := col.isLt; omega
        let nextState := Tile.Construction.Travel.TrvControl.step state b
        obtain ⟨head,hh,hc,ht,hi⟩ := head_entry p false (written nextState false)
        have headMember : head ∈ entsT p false (written nextState false) := List.mem_of_head? hh
        have receives := receiving _ _ forward face
        have input : inLab head = .lo false 3 := by rw [inLab,hi,ht]; rfl
        have required : (history.placement c).tile (rot r.frame.turn head.ind) =
            some (Tile.Construction.Frames.Frozen.label r.frame.turn
              (spellG (tag p nextState false (inLab head)))) := by
          rw [hi,input,Tile.Construction.Travel.J.spellG_tag]
          exact receives
        have whole := star_station p nextState false head headMember _ stock r.frame.turn (by
          rw [framed_incoming_face p nextState false head headMember r.frame.turn]
          exact required)
        rw [strTile,ht] at whole
        have luEq : Tile.Construction.Travel.TrvReader.readerTile p nextState false .lu =
            Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellT p
                nextState false)
              (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
                  Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) := by
          simpa only [Tile.Construction.Travel.J.roleL] using
            Tile.Construction.Travel.J.readerTile_eqT p nextState false .lu
        rw [← luEq] at whole
        obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
          next_target word p mode col r source (.birth (history.rank c)) last more
        refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
        rw [afterMove,whole,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]
        rfl
  obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ := target
  have childPosition : (history.placement c).position = after.position := by
    rw [placed]
    change _ = after.frame.place after.localMove.1
    rw [afterFrame,afterMove]
  have childTile : (history.placement c).tile = after.tile := (congrArg Prod.snd afterMove).symm
  have incoming : after.inputFace = e.opposite := by
    have reverse : nbr (Position.translate (offset col.val) (nbr (P en.c) d)) d.opposite =
        Position.translate (offset col.val) (P en.c) := by rw [route_nbr_translate,nbr_nbr_opposite]
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
    rw [afterFrame,afterMove,pred,move]
    change r.frame.direction (Tile.Construction.Select.Select.routeDirection
      (Position.translate (offset col.val) (nbr (P en.c) d))
      (Position.translate (offset col.val) (P en.c))) = _
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
    change Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d.opposite = _
    rw [Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
  have successor : SourceSuccessor r after := by
    refine ⟨graph,hparent,?_,?_,?_⟩
    · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
      rw [afterFrame,pred]
    · rw [incoming,←childPosition,position,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,←childTile]; exact childFace
      · rw [incoming,Direction.opposite_opposite]; exact parentFace
  exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile⟩

/-- All original TRV station ordinals and columns, with the retained word,
mode, actual prefix control, parity, frame and source choice binding unchanged. -/
theorem raw_trv_station_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (col : Fin word.bits.length) (source : r.source = .travelStation word p mode col) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_trv_station_node T c hc a ha parent r registered word p mode col source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd
    cases hd

end
end SourceRoute

#check @incoming_face
#check @incoming_receiving
#check @incoming_hasV
#check @gate_receiver
#print axioms incoming_face
#print axioms incoming_canonical
#print axioms incoming_receiving
#print axioms incoming_hasV
#print axioms framed_incoming_face
#print axioms gate_receiver
#check @tdm_receiver_ne
#check @tdn_receiver_ne
#print axioms tdm_receiver_ne
#print axioms tdn_receiver_ne
#check @SourceGrammar.q6_label_noV
#print axioms SourceGrammar.q6_label_noV
#check @SourceGrammar.probe_label_noV
#print axioms SourceGrammar.probe_label_noV
#check @SourceGrammar.noV_ne_incoming
#print axioms SourceGrammar.noV_ne_incoming
#print axioms mode_marker
#check @SourceGrammar.q6_core_noV
#print axioms SourceGrammar.q6_core_noV
#check @SourceGrammar.q6e_base_noV
#print axioms SourceGrammar.q6e_base_noV
#check @f_receiver
#print axioms delay_boundary_ne
#print axioms delay_receiver_ne
#print axioms f_receiver
#check @QueryHeads.incoming
#print axioms QueryHeads.incoming
#check @QueryHeads.regular_ne
#print axioms QueryHeads.regular_ne
#check @QueryHeads.nonF_ne
#print axioms QueryHeads.q6d_ne
#print axioms QueryHeads.q6e_ne
#print axioms QueryHeads.z10_ne
#print axioms QueryHeads.nonF_ne
#check @star_station
#print axioms new_receiver_ne
#print axioms seam_receiver_ne
#print axioms star_station
#check @star_station_framed
#print axioms star_station_framed
#check @ResetReceiver.native
#print axioms ResetReceiver.native
#print axioms ResetReceiver.f_receiver
#check @ResetReceiver.star_reset
#print axioms ResetReceiver.star_reset
#check @SourceRoute.station_moves
#print axioms SourceRoute.station_moves
#print axioms SourceRoute.predecessor
#print axioms SourceRoute.serial_target
#print axioms SourceRoute.next_target
#print axioms SourceRoute.reset_target
#print axioms SourceRoute.live_key
#check @SourceRoute.raw_trv_station_node
#check @SourceRoute.raw_trv_station_admitted
#print axioms SourceRoute.raw_trv_station_node
#print axioms SourceRoute.raw_trv_station_admitted
end Tile.Construction.Travel.TrvStationRegistration
