/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.CrossOrient
import Tile.Construction.Passes.Tdm.StationParents
import Tile.Construction.Passes.Delay.FieldSeparation
import Tile.Construction.Select.InteriorLift
import Tile.Construction.Tower.Outputs
import Tile.Construction.Prefix.EvenStationForeign

/-! Exact source DELAY/TDM station spelling separation. The dormant reset
fallback and the installed gate renderer retain their original domains. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace DelayFields

/-- A character property of the original serializer, with no replacement
alphabet and no restriction on its state or numeric fields. -/
private def NoM (s : String) : Prop := 'M' ∉ s.toList

private theorem append {a b : String} (ha : NoM a) (hb : NoM b) : NoM (a ++ b) := by
  simpa only [NoM, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem decimal (n : Nat) : NoM (toString n) := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'M' (by simpa using h)
  exact (by decide : ('M' : Char).isDigit ≠ true) hd

private theorem conditional (p : Prop) [Decidable p] {a b : String}
    (ha : NoM a) (hb : NoM b) : NoM (if p then a else b) := by
  split <;> assumption

elab "tdm_delay_noM_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply append)
    else if s.isAppOf ``ToString.toString then `(tactic| exact decimal _)
    else if s.isAppOf ``ite then `(tactic| apply conditional)
    else if s.hasFVar || s.hasMVar then throwError "tdm_delay_noM_step: symbolic field {s}"
    else `(tactic| simp [NoM])
  Lean.Elab.Tactic.evalTactic tac

macro "tdm_delay_noM" : tactic => `(tactic| repeat' tdm_delay_noM_step)

private theorem state (s : Tile.Construction.Passes.Delay.Control.DState) :
    NoM (Tile.Construction.Passes.Delay.Control.stateName s) := by
  cases hv : s.val <;> dsimp only [Tile.Construction.Passes.Delay.Control.stateName] <;> rw [hv]
  all_goals dsimp only [Tile.Construction.Passes.Delay.Control.bitName]
  all_goals tdm_delay_noM

private theorem parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, NoM]

private theorem mode (mu : Tile.Construction.Passes.Delay.Control.Mode) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  cases mu <;> simp [Tile.Construction.Passes.Delay.WestSpelling.modeSpell, NoM]

private theorem bit (b : Bool) : NoM (Tile.Construction.Passes.Delay.WestSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Passes.Delay.WestSpelling.bitSpell, NoM]

private theorem sourceState (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) :
        NoM (Tile.Construction.Passes.Delay.Control.sourceStateName p s) := by
  rw [Tile.Construction.Passes.Delay.FieldGrammar.sourceStateName_eq]
  exact append (append (parity p) (by simp [NoM])) (state s)

private theorem key (k : Tile.Construction.Passes.Delay.Control.DKey) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.keySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.keySpell]
  all_goals try dsimp only [Tile.Construction.Passes.Delay.WestSpelling.bitSpell]
  all_goals tdm_delay_noM

elab "tdm_delay_scalar" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``Tile.Construction.Passes.Delay.Control.stateName then `(tactic| exact state _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.Control.sourceStateName then
            `(tactic| exact sourceState _ _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.StateView.stateName then
      `(tactic| (change NoM (Tile.Construction.Passes.Delay.Control.stateName _); exact state _))
    else if s.isAppOf ``Tile.Construction.Passes.Delay.WestSpelling.paritySpell then
            `(tactic| exact parity _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.WestSpelling.modeSpell then
            `(tactic| exact mode _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.WestSpelling.bitSpell then
            `(tactic| exact bit _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.WestSpelling.keySpell then
            `(tactic| exact key _)
    else `(tactic| tdm_delay_noM_step)
  Lean.Elab.Tactic.evalTactic tac

macro "tdm_delay_fields" : tactic => `(tactic| repeat' tdm_delay_scalar)

private theorem transition (tr : Tile.Construction.Passes.Delay.Core.Transition) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple]
  tdm_delay_fields

private theorem store (e : Tile.Construction.Passes.Delay.Core.StoreEdge) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell, NoM]

elab "tdm_delay_port_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple then
        `(tactic| exact transition _)
    else if s.isAppOf ``Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell then
            `(tactic| exact store _)
    else `(tactic| tdm_delay_scalar)
  Lean.Elab.Tactic.evalTactic tac

macro "tdm_delay_ports" : tactic => `(tactic| repeat' tdm_delay_port_step)

private theorem north (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (g : Tile.Construction.Passes.Delay.Core.NorthPort) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.spell mu g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals tdm_delay_ports

private theorem guide (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState)
        (g : Tile.Construction.Passes.Delay.Core.GuidePort) :
    NoM (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
  all_goals tdm_delay_fields

private theorem west (g : Tile.Construction.Passes.Delay.West.WestLabel) :
    NoM (Tile.Construction.Passes.Delay.WestSpelling.spell g) := by
  cases hp : g.port <;>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;>
    rw [hp]
  all_goals dsimp only []
  all_goals tdm_delay_fields

private theorem route (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (g :
        Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoM (Tile.Construction.Passes.Delay.Spelling.routeSpell mu p k g) := by
  cases g <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals tdm_delay_fields

private theorem gate (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoM (Tile.Construction.Passes.Delay.Spelling.gateSpell mu p) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.gateSpell]
  tdm_delay_fields

/-- All original DELAY labels except reset-start omit M.  Reset-start is
kept separate: its INVALID-DORMANT-STATE fallback does contain M, so no
global no-M assertion about DELAY is made. -/
theorem ordinary_noM (g : Tile.Construction.Passes.Delay.Core.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) :
    'M' ∉ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  change NoM _
  cases g with
  | north mu g => exact north mu g
  | guide mu p s g => exact guide mu p s g
  | excursion mu p k g => change NoM "UNUSED-EXCURSION-LABEL"; simp [NoM]
  | resetStart mu p token => exact (notReset mu p token rfl).elim
  | west g => exact west g
  | route mu p k g => exact route mu p k g
  | gate mu p => exact gate mu p

private theorem suffix (j : Fin 4) : NoM (Tile.Construction.Frames.Frozen.suffix j) := by
  dsimp only [Tile.Construction.Frames.Frozen.suffix]
  tdm_delay_noM

private def resetHead : String := "c43-r1-reset-start["

private def AwayReset (s : String) : Prop :=
  ∃ head rest : String,
    (¬ head.toList <+: resetHead.toList ∧ ¬ resetHead.toList <+: head.toList) ∧
    s = head ++ rest

private theorem AwayReset.literal {s : String}
    (h : ¬ s.toList <+: resetHead.toList ∧ ¬ resetHead.toList <+: s.toList) : AwayReset s :=
  ⟨s,"",h,(String.append_empty).symm⟩

private theorem AwayReset.append {s : String} (h : AwayReset s) (rest : String) :
    AwayReset (s ++ rest) := by
  obtain ⟨head,tail,hsep,rfl⟩ := h
  exact ⟨head,tail ++ rest,hsep,String.append_assoc⟩

private theorem AwayReset.ne {s : String} (h : AwayReset s) (rest : String) :
    s ≠ resetHead ++ rest := by
  obtain ⟨head,tail,hsep,rfl⟩ := h
  intro equal
  have hp : head.toList <+: (resetHead ++ rest).toList := by
    rw [← equal,String.toList_append]
    exact List.prefix_append _ _
  have hq : resetHead.toList <+: (resetHead ++ rest).toList := by
    rw [String.toList_append]
    exact List.prefix_append _ _
  exact (List.prefix_or_prefix_of_prefix hp hq).elim hsep.1 hsep.2

macro "tdm_reset_separate" : tactic =>
  `(tactic| repeat (first
    | exact AwayReset.literal (by decide)
    | apply AwayReset.append))

/-- Every non-reset station constructor has a literal head incomparable
with reset-start.  Shears are parsed at their own outer source constructor. -/
private theorem station_away_reset (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (notReset : l ≠ .reset) :
    AwayReset (Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l) := by
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
  all_goals try exact (notReset rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Tdm.StationRef.spellM,
        Tile.Construction.Passes.Tdm.StationRef.spellBaseM,
      Tile.Construction.Passes.Tdm.North.lo,Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
      Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
          Tile.Construction.Passes.Tdm.North.bridgeLab,
      Tile.Construction.Passes.Tdm.North.sa,Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Tdm.Core.guidePortSpell,
      Tile.Construction.Family.F0Tdm.shearSpelling]
    tdm_reset_separate

private theorem reset_spell_head (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    ∃ rest, Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token = resetHead ++
        rest := by
  have regroup (a b c d e : String) :
      resetHead ++ a ++ b ++ c ++ d ++ e = resetHead ++ (a ++ b ++ c ++ d ++ e) := by
    simp only [String.append_assoc]
  exact ⟨_,regroup (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) ","
    (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) "]~"
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu)⟩

/-- The reset fallback is retained in its original domain.  At the only
matching constructor head, the D/I-versus-T source field theorem separates
it from TDM's key; every other constructor has a different literal head. -/
theorem reset_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
    (token : Tile.Construction.Passes.Delay.Core.ResetToken)
        (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
      Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma := by
  have each (p b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
        Tile.Construction.Passes.Tdm.StationRef.spellM jm mu p b l := by
    by_cases hr : l = .reset
    · subst l
      change Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling jm mu p
      have commaTdm (s : String) : s ++ "," ++ "TDM" = s ++ ",TDM" := by
        rw [String.append_assoc]
        rfl
      simpa only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
        Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.Core.modeSpell,← String.append_assoc,commaTdm] using
        Tile.Construction.Passes.Delay.FieldGrammar.resetStart_ne_tdm dmu dp token jm mu p
    · obtain ⟨tail,head⟩ := reset_spell_head dmu dp token
      intro equal
      exact (station_away_reset jm mu p b l hr).ne tail (equal.symm.trans head)
  cases gamma with
  | rdr j p l => exact each p false l
  | prv j p b l => exact each p b l

private theorem reset_safe (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token) := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  rw [String.append_assoc]
  apply Tile.Construction.Travel.TrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

theorem framed_reset_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
    (token : Tile.Construction.Passes.Delay.Core.ResetToken)
        (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) ≠
      Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu
          gamma) := by
  intro equal
  have both := Tile.Construction.Travel.TrvComponentOrient.frame_eq (reset_safe dmu dp token)
    (Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_fs jm mu gamma canonical) equal
  exact reset_ne dmu dp token jm mu gamma both.2

private theorem render_noM (s : String) (j : Fin 4) (h : NoM s) :
    NoM (Tile.Construction.Family.F0DelayTagged.render (s,j)) := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.render]
  split
  · exact h
  · exact append (append h (by simp [NoM])) (decimal j.val)

private theorem boundary_ordinary_noM (g : Tile.Construction.Passes.Delay.Core.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) (j : Fin 4) :
    NoM (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  have base : NoM (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
    cases g with
    | gate mu p =>
        change NoM (Tile.Construction.Family.F0DelayTagged.gateBase mu p)
        dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
        tdm_delay_fields
    | resetStart mu p token => exact (notReset mu p token rfl).elim
    | _ => exact ordinary_noM _ notReset
  change NoM (Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j))
  exact render_noM _ _ base

/-- The installed normalized DELAY renderer keeps its intrinsic gate turn;
all non-gate ports use their actual outer frame. -/
theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Bool) (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label k (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu
          gamma) := by
  by_cases hr : ∃ dmu dp token, g = .resetStart dmu dp token
  · obtain ⟨dmu,dp,token,rfl⟩ := hr
    have render : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.resetStart dmu dp token) j =
        Tile.Construction.Frames.Frozen.label j
            (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) := by
      dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
          Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
            Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk]
      rw [zero_add]
      dsimp only [Tile.Construction.Family.F0DelayTagged.render,
          Tile.Construction.Frames.Frozen.label,Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Delay.Spelling.spell]
      split_ifs <;> simp only [String.append_empty,String.append_assoc]
    rw [render]
    exact framed_reset_ne dmu dp token jm mu gamma canonical j k
  · have left := boundary_ordinary_noM g
      (by intro dmu dp token equal; exact hr ⟨dmu,dp,token,equal⟩) j
    have right : 'M' ∈ (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ (Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M jm mu
          gamma canonical)
    intro equal
    apply left
    rw [equal]
    exact right

/-- Every complete physical tile in the original DELAY source image is
excluded, before or after the repair deletion. -/
theorem component_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label k
        (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma)) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      owned
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g jm mu gamma canonical j k hlabel

end DelayFields

end Tile.Construction.Passes.Tdm.StationRegistration

#check @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne
#check @Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.component_ne
#print axioms Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne
#print axioms Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.component_ne
