/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmCrossOrient
import Tile.Section4.Round3.R5StarTdmStationParents
import Tile.Section4.Round3.R5DelayFieldSeparation
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarTowerOutputs
import Tile.Section4.Round3.R5StarQ6EvenStationForeign

/-! Exact source DELAY/TDM station spelling separation. The dormant reset
fallback and the installed gate renderer retain their original domains. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmStationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

namespace DelayFields

/-- A character property of the original serializer, with no replacement
alphabet and no restriction on its state or numeric fields. -/
private def NoM (s : String) : Prop := 'M' ∉ s.toList

private theorem append {a b : String} (ha : NoM a) (hb : NoM b) : NoM (a ++ b) := by
  simpa only [NoM, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem decimal (n : Nat) : NoM (toString n) := by
  intro h
  have hd := R5SpellFaithful.digits_isDigit n 'M' (by simpa using h)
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

private theorem state (s : DelayStructuralControl.DState) :
    NoM (DelayStructuralControl.stateName s) := by
  cases hv : s.val <;> dsimp only [DelayStructuralControl.stateName] <;> rw [hv]
  all_goals dsimp only [DelayStructuralControl.bitName]
  all_goals tdm_delay_noM

private theorem parity (p : DelayStructuralControl.Parity) :
    NoM (DelayStructuralWestSpelling.paritySpell p) := by
  cases p <;> simp [DelayStructuralWestSpelling.paritySpell, NoM]

private theorem mode (mu : DelayStructuralControl.Mode) :
    NoM (DelayStructuralWestSpelling.modeSpell mu) := by
  cases mu <;> simp [DelayStructuralWestSpelling.modeSpell, NoM]

private theorem bit (b : Bool) : NoM (DelayStructuralWestSpelling.bitSpell b) := by
  cases b <;> simp [DelayStructuralWestSpelling.bitSpell, NoM]

private theorem sourceState (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState) : NoM (DelayStructuralControl.sourceStateName p s) := by
  rw [R5DelayFieldGrammar.sourceStateName_eq]
  exact append (append (parity p) (by simp [NoM])) (state s)

private theorem key (k : DelayStructuralControl.DKey) :
    NoM (DelayStructuralWestSpelling.keySpell k) := by
  cases k <;> dsimp only [DelayStructuralWestSpelling.keySpell]
  all_goals try dsimp only [DelayStructuralWestSpelling.bitSpell]
  all_goals tdm_delay_noM

elab "tdm_delay_scalar" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``DelayStructuralControl.stateName then `(tactic| exact state _)
    else if s.isAppOf ``DelayStructuralControl.sourceStateName then `(tactic| exact sourceState _ _)
    else if s.isAppOf ``DelayStructuralStateView.stateName then
      `(tactic| (change NoM (DelayStructuralControl.stateName _); exact state _))
    else if s.isAppOf ``DelayStructuralWestSpelling.paritySpell then `(tactic| exact parity _)
    else if s.isAppOf ``DelayStructuralWestSpelling.modeSpell then `(tactic| exact mode _)
    else if s.isAppOf ``DelayStructuralWestSpelling.bitSpell then `(tactic| exact bit _)
    else if s.isAppOf ``DelayStructuralWestSpelling.keySpell then `(tactic| exact key _)
    else `(tactic| tdm_delay_noM_step)
  Lean.Elab.Tactic.evalTactic tac

macro "tdm_delay_fields" : tactic => `(tactic| repeat' tdm_delay_scalar)

private theorem transition (tr : DelayStructuralCore.Transition) :
    NoM (DelayStructuralNorthSpelling.transitionTuple tr) := by
  dsimp only [DelayStructuralNorthSpelling.transitionTuple]
  tdm_delay_fields

private theorem store (e : DelayStructuralCore.StoreEdge) :
    NoM (DelayStructuralNorthSpelling.storeEdgeSpell e) := by
  cases e <;> simp [DelayStructuralNorthSpelling.storeEdgeSpell, NoM]

elab "tdm_delay_port_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``DelayStructuralNorthSpelling.transitionTuple then `(tactic| exact transition _)
    else if s.isAppOf ``DelayStructuralNorthSpelling.storeEdgeSpell then `(tactic| exact store _)
    else `(tactic| tdm_delay_scalar)
  Lean.Elab.Tactic.evalTactic tac

macro "tdm_delay_ports" : tactic => `(tactic| repeat' tdm_delay_port_step)

private theorem north (mu : DelayStructuralControl.Mode) (g : DelayStructuralCore.NorthPort) :
    NoM (DelayStructuralNorthSpelling.spell mu g) := by
  cases g <;> dsimp only [DelayStructuralNorthSpelling.spell,
    DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]
  all_goals tdm_delay_ports

private theorem guide (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState) (g : DelayStructuralCore.GuidePort) :
    NoM (DelayStructuralNorthSpelling.guidePortSpell mu p s g) := by
  cases g <;> dsimp only [DelayStructuralNorthSpelling.guidePortSpell]
  all_goals tdm_delay_fields

private theorem west (g : DelayStructuralWest.WestLabel) :
    NoM (DelayStructuralWestSpelling.spell g) := by
  cases hp : g.port <;>
    dsimp only [DelayStructuralWestSpelling.spell, DelayStructuralWestSpelling.portSpell] <;>
    rw [hp]
  all_goals dsimp only []
  all_goals tdm_delay_fields

private theorem route (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (k : DelayStructuralControl.DKey) (g : DelayStructuralCore.RoutePort) :
    NoM (DelayStructuralSpelling.routeSpell mu p k g) := by
  cases g <;> dsimp only [DelayStructuralSpelling.routeSpell, DelayStructuralSpelling.routePortSpell]
  all_goals tdm_delay_fields

private theorem gate (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity) :
    NoM (DelayStructuralSpelling.gateSpell mu p) := by
  dsimp only [DelayStructuralSpelling.gateSpell]
  tdm_delay_fields

/-- All original DELAY labels except reset-start omit M.  Reset-start is
kept separate: its INVALID-DORMANT-STATE fallback does contain M, so no
global no-M assertion about DELAY is made. -/
theorem ordinary_noM (g : DelayStructuralCore.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) :
    'M' ∉ (DelayStructuralSpelling.spell g).toList := by
  change NoM _
  cases g with
  | north mu g => exact north mu g
  | guide mu p s g => exact guide mu p s g
  | excursion mu p k g => change NoM "UNUSED-EXCURSION-LABEL"; simp [NoM]
  | resetStart mu p token => exact (notReset mu p token rfl).elim
  | west g => exact west g
  | route mu p k g => exact route mu p k g
  | gate mu p => exact gate mu p

private theorem suffix (j : Fin 4) : NoM (FrozenFrames.suffix j) := by
  dsimp only [FrozenFrames.suffix]
  tdm_delay_noM

/-- Different frame suffixes cannot create an M in an original DELAY
non-reset label.  The exception is handled by exact reset field parsing. -/
theorem framed_ordinary_ne (g : DelayStructuralCore.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (gamma : R5TdnStructJ.GLab)
    (canonical : R5SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    FrozenFrames.label j (DelayStructuralSpelling.spell g) ≠
      FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  have left : NoM (FrozenFrames.label j (DelayStructuralSpelling.spell g)) :=
    append (ordinary_noM g notReset) (suffix j)
  have right : 'M' ∈ (FrozenFrames.label k
      (R5StarTdmLabelDir.spellGM jm mu gamma)).toList := by
    rw [FrozenFrames.label, String.toList_append]
    exact List.mem_append_left _ (R5StarTdmCrossOrient.tdm_station_M jm mu gamma canonical)
  intro equal
  apply left
  rw [equal]
  exact right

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
private theorem station_away_reset (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (l : R5Lift1J.LL) (notReset : l ≠ .reset) :
    AwayReset (R5StarTdmStationRef.spellM jm mu p b l) := by
  cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
  all_goals try exact (notReset rfl).elim
  all_goals
    dsimp only [R5StarTdmStationRef.spellM,R5StarTdmStationRef.spellBaseM,
      TdmStructuralNorth.lo,TdmStructuralNorth.localLab,TdmStructuralNorth.transitionLab,
      TdmStructuralNorth.baseLab,TdmStructuralNorth.rawLab,TdmStructuralNorth.bridgeLab,
      TdmStructuralNorth.sa,TdmStructuralCore.modeSpell,TdmStructuralCore.guidePortSpell,
      FamilyF0TdmStructural.shearSpelling]
    tdm_reset_separate

private theorem reset_spell_head (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken) :
    ∃ rest, DelayStructuralNorthSpelling.resetStartSpell mu p token = resetHead ++ rest := by
  have regroup (a b c d e : String) :
      resetHead ++ a ++ b ++ c ++ d ++ e = resetHead ++ (a ++ b ++ c ++ d ++ e) := by
    simp only [String.append_assoc]
  exact ⟨_,regroup (DelayStructuralWestSpelling.paritySpell p) ","
    (DelayStructuralNorthSpelling.resetTokenSpell token) "]~"
    (DelayStructuralWestSpelling.modeSpell mu)⟩

/-- The reset fallback is retained in its original domain.  At the only
matching constructor head, the D/I-versus-T source field theorem separates
it from TDM's key; every other constructor has a different literal head. -/
theorem reset_ne (dmu : DelayStructuralControl.Mode) (dp : DelayStructuralControl.Parity)
    (token : DelayStructuralCore.ResetToken) (jm : TdmStructuralCore.Pass)
    (mu : Bool) (gamma : R5TdnStructJ.GLab) :
    DelayStructuralNorthSpelling.resetStartSpell dmu dp token ≠
      R5StarTdmLabelDir.spellGM jm mu gamma := by
  have each (p b : Bool) (l : R5Lift1J.LL) :
      DelayStructuralNorthSpelling.resetStartSpell dmu dp token ≠
        R5StarTdmStationRef.spellM jm mu p b l := by
    by_cases hr : l = .reset
    · subst l
      change DelayStructuralNorthSpelling.resetStartSpell dmu dp token ≠
        TdmStructuralForkFamily.resetStartForkSpelling jm mu p
      have commaTdm (s : String) : s ++ "," ++ "TDM" = s ++ ",TDM" := by
        rw [String.append_assoc]
        rfl
      simpa only [TdmStructuralRouteFamily.resetStart,
        TdmStructuralForkFamily.resetStartForkSpelling, TdmStructuralRouteFamily.routeKey,
        TdmStructuralCore.modeSpell,← String.append_assoc,commaTdm] using
        R5DelayFieldGrammar.resetStart_ne_tdm dmu dp token jm mu p
    · obtain ⟨tail,head⟩ := reset_spell_head dmu dp token
      intro equal
      exact (station_away_reset jm mu p b l hr).ne tail (equal.symm.trans head)
  cases gamma with
  | rdr j p l => exact each p false l
  | prv j p b l => exact each p b l

private theorem reset_safe (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken) :
    R5StarTrvComponentOrient.FrameSafe
      (DelayStructuralNorthSpelling.resetStartSpell mu p token) := by
  dsimp only [DelayStructuralNorthSpelling.resetStartSpell]
  rw [String.append_assoc]
  apply R5StarTrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

theorem framed_reset_ne (dmu : DelayStructuralControl.Mode) (dp : DelayStructuralControl.Parity)
    (token : DelayStructuralCore.ResetToken) (jm : TdmStructuralCore.Pass)
    (mu : Bool) (gamma : R5TdnStructJ.GLab)
    (canonical : R5SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    FrozenFrames.label j (DelayStructuralNorthSpelling.resetStartSpell dmu dp token) ≠
      FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  intro equal
  have both := R5StarTrvComponentOrient.frame_eq (reset_safe dmu dp token)
    (R5StarTdmComponentOrient.spellGM_fs jm mu gamma canonical) equal
  exact reset_ne dmu dp token jm mu gamma both.2

/-- Exact original DELAY source labels, in arbitrary frozen frames, cannot
be a TDM station port.  No reachability restriction on reset tokens occurs. -/
theorem framed_ne (g : DelayStructuralCore.Label) (jm : TdmStructuralCore.Pass)
    (mu : Bool) (gamma : R5TdnStructJ.GLab)
    (canonical : R5SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    FrozenFrames.label j (DelayStructuralSpelling.spell g) ≠
      FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  by_cases hr : ∃ dmu dp token, g = .resetStart dmu dp token
  · obtain ⟨dmu,dp,token,rfl⟩ := hr
    exact framed_reset_ne dmu dp token jm mu gamma canonical j k
  · exact framed_ordinary_ne g (by intro dmu dp token equal; exact hr ⟨dmu,dp,token,equal⟩)
      jm mu gamma canonical j k

private theorem render_noM (s : String) (j : Fin 4) (h : NoM s) :
    NoM (FamilyF0DelayTagged.render (s,j)) := by
  dsimp only [FamilyF0DelayTagged.render]
  split
  · exact h
  · exact append (append h (by simp [NoM])) (decimal j.val)

private theorem boundary_ordinary_noM (g : DelayStructuralCore.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) (j : Fin 4) :
    NoM (DelayDepositRepairLabels.boundaryRendered g j) := by
  have base : NoM (FamilyF0DelayTagged.taggedSpell g).1 := by
    cases g with
    | gate mu p =>
        change NoM (FamilyF0DelayTagged.gateBase mu p)
        dsimp only [FamilyF0DelayTagged.gateBase]
        tdm_delay_fields
    | resetStart mu p token => exact (notReset mu p token rfl).elim
    | _ => exact ordinary_noM _ notReset
  change NoM (FamilyF0DelayTagged.render
    ((FamilyF0DelayTagged.taggedSpell g).1,(FamilyF0DelayTagged.taggedSpell g).2+j))
  exact render_noM _ _ base

/-- The installed normalized DELAY renderer keeps its intrinsic gate turn;
all non-gate ports use their actual outer frame. -/
theorem boundary_ne (g : DelayStructuralCore.Label) (jm : TdmStructuralCore.Pass)
    (mu : Bool) (gamma : R5TdnStructJ.GLab)
    (canonical : R5SpellFaithful3.CanonN gamma = true) (j k : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g j ≠
      FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  by_cases hr : ∃ dmu dp token, g = .resetStart dmu dp token
  · obtain ⟨dmu,dp,token,rfl⟩ := hr
    have render : DelayDepositRepairLabels.boundaryRendered (.resetStart dmu dp token) j =
        FrozenFrames.label j (DelayStructuralNorthSpelling.resetStartSpell dmu dp token) := by
      dsimp only [DelayDepositRepairLabels.boundaryRendered,FamilyF0DelayTagged.taggedSpell,
        FrameAction.standard_rotLabel,FrameAction.tagAdd,Equiv.coe_fn_mk]
      rw [zero_add]
      dsimp only [FamilyF0DelayTagged.render,FrozenFrames.label,FrozenFrames.suffix,
        DelayStructuralSpelling.spell]
      split_ifs <;> simp only [String.append_empty,String.append_assoc]
    rw [render]
    exact framed_reset_ne dmu dp token jm mu gamma canonical j k
  · have left := boundary_ordinary_noM g
      (by intro dmu dp token equal; exact hr ⟨dmu,dp,token,equal⟩) j
    have right : 'M' ∈ (FrozenFrames.label k
        (R5StarTdmLabelDir.spellGM jm mu gamma)).toList := by
      rw [FrozenFrames.label,String.toList_append]
      exact List.mem_append_left _ (R5StarTdmCrossOrient.tdm_station_M jm mu gamma canonical)
    intro equal
    apply left
    rw [equal]
    exact right

/-- Every complete physical tile in the original DELAY source image is
excluded, before or after the repair deletion. -/
theorem component_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (DelayDepositFBoundary.dlyComponent j).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    t e ≠ some (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma)) := by
  obtain ⟨u,hu,rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem j t).mp owned
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g jm mu gamma canonical j k hlabel

end DelayFields

end Tile.Section4.Round3.R5StarTdmStationRegistration

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.framed_ne
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.boundary_ne
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.component_ne
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.framed_ne
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.boundary_ne
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.DelayFields.component_ne
