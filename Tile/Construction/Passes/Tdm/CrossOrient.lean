/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.ComponentOrient
import Tile.Construction.Passes.Lift.LftCopyGrammar

/-! # Compatibility of TDM receiving directions with the other F components

All labels and input directions come from the original source relations.
TDM mode suffixes separate TDN and the nonlaunch TRAVEL branches. Genuine
TRAVEL/TDM and TRAVEL/DELAY launch sharing is aligned on its actual input.
Original LIFT1/COPY fields contain neither M nor Y, while actual TDM labels
retain a TDM field or the true final DELAY launch. All original frames,
pass/mode/parity domains, crossed labels, and full source tiles are retained.
This is within-F direction compatibility, not a whole-U* fibre theorem.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.StructJ (GLab)
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)
open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm recvTdm_functional recvTdm_safe)
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_functional recvTdn_safe)
open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)
open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

private def Avoid (c : Char) (s : String) : Prop := c ∉ s.toList

private theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

private theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

private theorem avoid_store (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> simp [Avoid, Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell]

private theorem avoid_not_mem {c : Char} {s : String} (h : Avoid c s) : c ∉ s.toList := h

attribute [local irreducible] Avoid

/-- Only source serialization constructors and small literal chunks are
normalized. Abstract state/pass values are never enumerated. -/
elab "cross_avoid_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply avoid_append)
    else if s.isAppOf ``ToString.toString then `(tactic| (apply avoid_nat; decide))
    else if s.isAppOf ``ite then `(tactic| apply avoid_ite)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
            `(tactic| exact avoid_store _)
    else if s.hasFVar || s.hasMVar then throwError "cross_avoid_step: symbolic field {s}"
    else `(tactic| simp [Avoid])
  Lean.Elab.Tactic.evalTactic tac
macro "cross_avoid_tac" : tactic => `(tactic| repeat' cross_avoid_step)

private theorem tdn_base_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) :
    Avoid '~' (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Core.stateName,
      Tile.Construction.Passes.Tdn.Core.passName, Tile.Construction.Passes.Tdn.Core.parityName,
      Tile.Construction.Passes.Tdn.Core.bitName, Tile.Construction.Passes.Tdn.Core.guideIn,
      Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Core.keyName,
      Tile.Construction.Passes.Tdn.Station.localLab,
          Tile.Construction.Passes.Tdn.Station.transitionLab,
      Tile.Construction.Passes.Tdn.Station.transitionFields,
          Tile.Construction.Passes.Tdn.Station.bridgeLab,
      Tile.Construction.Passes.Tdn.Station.sa, Tile.Construction.Passes.Tdn.Station.baseLab,
      Tile.Construction.Passes.Tdn.Station.rawLab]
  all_goals
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7]
    cross_avoid_tac

private theorem tdn_station_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (l : LL) :
    Avoid '~' (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l
  case shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat' first | assumption | cross_avoid_step
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN]
    exact tdn_base_avoids j p b _

private theorem tdn_launch_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Avoid '~' (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
      Tile.Construction.Passes.Tdn.Core.parityName]
    cross_avoid_tac
  · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.parityName]
    cross_avoid_tac

private theorem tdn_route_avoids (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (l : LR) :
    Avoid '~' (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l
  case shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    repeat' first | assumption | cross_avoid_step
  case launch => exact tdn_launch_avoids j p
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.keyName,
      Tile.Construction.Passes.Tdn.Core.parityName]
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    cross_avoid_tac

/-- The entire original TDN relation has no mode suffix, including its real
pass12 Q6SER.HEAD launch and the original shear labels. -/
theorem tdn_no_tilde {L : String} {d : Direction 3} (h : RecvTdn L d) :
    '~' ∉ L.toList := by
  apply avoid_not_mem
  rcases h with ⟨gamma,hg,rfl,rfl⟩ | ⟨j,p,en,hen,rfl,rfl⟩
  · cases gamma with
    | rdr j p l => exact tdn_station_avoids j p false l
    | prv j p b l => exact tdn_station_avoids j p b l
  · exact tdn_route_avoids j p _

private theorem tilde_of_phi_suffix {s : String} {base : List Char}
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (h : s.toList.map phi = base ++ (modeStr mu).toList) : '~' ∈ s.toList := by
  have hm : '~' ∈ s.toList.map phi := by
    rw [h]
    apply List.mem_append_right
    cases mu <;> simp [modeStr]
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  have hc' : c = '~' := by
    unfold phi at he
    split_ifs at he with hM
    · exact False.elim ((by decide : ('N' : Char) ≠ '~') he)
    · exact he
  exact hc' ▸ hc

private theorem tdm_station_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (gamma : GLab) (hg : CanonN gamma = true) : '~' ∈ (spellGM j mu gamma).toList := by
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    rw [Tile.Construction.Passes.Tdm.LabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _
      (tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.LabelDir.phi_spellGM j mu _ hbase.1
          hbase.2)))
  · exact tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.LabelDir.phi_spellGM j mu gamma hg
      hs)

private theorem tdm_route_base_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode) (p : Bool) (l : LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    '~' ∈ (spellTM j mu p l).toList := by
  by_cases he : l = .launch
  · subst l
    by_cases hj : j.val < 2
    · exact tilde_of_phi_suffix mu (Tile.Construction.Passes.Tdm.RouteDir.phi_launch j mu p hj)
    · rw [Tile.Construction.Passes.Tdm.ComponentOrient.final_launch j mu p hj, String.toList_append]
      apply List.mem_append_right
      cases mu <;> simp [modeStr]
  · exact tilde_of_phi_suffix mu
      (Tile.Construction.Passes.Tdm.RouteDir.phi_spellTM j mu p l hl (fun h => (he h).elim))

private theorem tdm_route_tilde (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode) (p : Bool) (l : LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    '~' ∈ (spellTM j mu p l).toList := by
  cases l
  case shear a n =>
    dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
    simp only [String.toList_append, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (tdm_route_base_tilde j mu p a hl))))
  case missing => exact hl.elim
  all_goals exact tdm_route_base_tilde j mu p _ trivial

/-- Every original TDM receiving label carries an actual mode token. The
outer shear contains the original crossed mode-suffixed label. -/
theorem tdm_has_tilde {L : String} {d : Direction 3} (h : RecvTdm L d) :
    '~' ∈ L.toList := by
  rcases h with ⟨j,mu,gamma,hg,rfl,rfl⟩ | ⟨j,mu,p,en,hen,rfl,rfl⟩
  · exact tdm_station_tilde j mu gamma hg
  · exact tdm_route_tilde j mu p _ (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen)

/-- The actual TRAVEL launch into TDM is received by the original first LU. -/
theorem trv_tdm_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.tdmLaunch p mu) zm := by
  refine Or.inl ⟨0,Tile.Construction.Travel.TrvRoute.tdmMode mu,
    .rdr 0 (Tile.Construction.Travel.TrvRoute.boolParity p) (.lo false 3),rfl,?_,rfl⟩
  rfl

/-- The actual TRAVEL DELAY launch is also the final TDM gate's launch.
The reference LU supplies its direction, not physical TDM stock membership. -/
theorem trv_delay_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.delayLaunch p mu) zm := by
  refine Or.inr ⟨2,Tile.Construction.Travel.TrvRoute.tdmMode mu,
      Tile.Construction.Travel.TrvRoute.boolParity p.flip,
    Tile.Construction.Passes.Tdn.RouteJ.luE,Tile.Construction.Passes.Tdn.RouteJ.luE_mem,?_,rfl⟩
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch 2
      (Tile.Construction.Travel.TrvRoute.tdmMode mu)
      (Tile.Construction.Travel.TrvRoute.boolParity p.flip) = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg (by decide : ¬ (2 : Tile.Construction.Passes.Tdm.Core.Pass).val < 2)]
  cases p <;> cases mu <;> rfl

/-! ## TRAVEL: source words without modes, and the four genuine shared launches -/

private theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

private theorem trv_name_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvControl.sourceStateName s) := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q n =>
    dsimp only [Tile.Construction.Travel.TrvControl.renderStateName]
    cross_avoid_tac
  | header mu => cases mu <;> simp [Tile.Construction.Travel.TrvControl.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ Tile.Construction.Travel.TrvKey.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [Tile.Construction.Travel.TrvControl.renderStateName,
        Tile.Construction.Travel.TrvControl.renderFinalKey, Avoid]

private theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

private theorem trv_bit_avoids (b : Bool) : Avoid '~'
    (Tile.Construction.Travel.TrvSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell, Avoid]

private theorem trv_store_avoids (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Travel.TrvSpelling.storeEdgeSpell, Avoid]

private theorem trv_scoped_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

elab "cross_trv_scalar" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``Tile.Construction.Travel.TrvControl.sourceStateName then
        `(tactic| exact trv_name_avoids _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.sourceStateName then
            `(tactic| exact trv_scoped_avoids _ _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.paritySpell then
            `(tactic| exact trv_par_avoids _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.bitSpell then
            `(tactic| exact trv_bit_avoids _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.storeEdgeSpell then
            `(tactic| exact trv_store_avoids _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvKey.keyName then
            `(tactic| exact trv_key_avoids _)
    else `(tactic| cross_avoid_step)
  Lean.Elab.Tactic.evalTactic tac
macro "cross_trv_scalar_tac" : tactic => `(tactic| repeat' cross_trv_scalar)

private theorem trv_tuple_avoids (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  cross_trv_scalar_tac

private theorem trv_reset_token_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases Tile.Construction.Travel.TrvControl.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

elab "cross_trv_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact trv_tuple_avoids _))
  else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.resetTokenSpell then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact trv_reset_token_avoids _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| cross_trv_scalar))
macro "cross_trv_tac" : tactic => `(tactic| repeat' cross_trv_step)

private theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

private theorem trv_north_avoids (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    cross_trv_tac
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply trv_north_base_avoids
    cross_trv_tac

private theorem trv_guide_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> cross_trv_tac

private theorem trv_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  cross_trv_tac

theorem trv_station_avoids (gamma : Tile.Construction.Travel.J.GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true) :
        Avoid '~' (Tile.Construction.Travel.J.spellG gamma) := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

theorem trv_route_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) : Avoid '~'
        (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  cross_trv_tac

theorem trv_port_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : Avoid '~' (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    cross_trv_tac

private theorem trv_self_launch_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) : Avoid '~'
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu) :=
  trv_north_avoids (.lo p (Tile.Construction.Travel.TrvControl.initial mu) 3)

private theorem trv_tdn_launch_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (n : Nat) :
    Avoid '~' (Tile.Construction.Travel.TrvRoute.tdnLaunch p n) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
  cross_trv_tac

/-- TRAVEL/TDM overlap is allowed at the four original TDM/DELAY launches;
their receiving direction is proved internally rather than excluded. -/
theorem tdm_trv_agree {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d') : d = d' := by
  rcases ht with ⟨gamma,hg,rfl,rfl⟩ | ⟨p,k,pi,rfl,rfl⟩ | ⟨p,k,rfl,rfl⟩
  · exact ((avoid_not_mem (trv_station_avoids gamma hg)) (tdm_has_tilde hm)).elim
  · by_cases hp : pi = .launch
    · subst pi
      change RecvTdm (Tile.Construction.Travel.TrvRoute.nextLaunch p k) d at hm
      change d = zm
      cases k with
      | tdmD => exact recvTdm_functional _ _ _ hm (trv_tdm_launch p.flip .D)
      | tdmT => exact recvTdm_functional _ _ _ hm (trv_tdm_launch p.flip .T)
      | delayD => exact recvTdm_functional _ _ _ hm (trv_delay_launch p.flip .D)
      | delayT => exact recvTdm_functional _ _ _ hm (trv_delay_launch p.flip .T)
      | contD => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .D)) (tdm_has_tilde hm)).elim
      | nextD => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .D)) (tdm_has_tilde hm)).elim
      | contT => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .T)) (tdm_has_tilde hm)).elim
      | nextT => exact ((avoid_not_mem (trv_self_launch_avoids p.flip .T)) (tdm_has_tilde hm)).elim
      | tdn0 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 1)) (tdm_has_tilde hm)).elim
      | tdn1 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 4)) (tdm_has_tilde hm)).elim
      | tdn3 => exact ((avoid_not_mem (trv_tdn_launch_avoids p.flip 10)) (tdm_has_tilde hm)).elim
    · exact ((avoid_not_mem (trv_port_avoids p k pi hp)) (tdm_has_tilde hm)).elim
  · exact ((avoid_not_mem (trv_route_reset_avoids p k)) (tdm_has_tilde hm)).elim


/-! ## LIFT1/COPY: exact source fields contain neither M nor Y

The second character invariant includes the genuine final DELAY launch:
its original DLY state field supplies Y, also under a source shear wrapper.
No claim about arbitrary replacement strings or unsupported launch faces is used.
-/
namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')
include hc

private theorem lit {s : String} (hM : Avoid 'M' s) (hY : Avoid 'Y' s) : Avoid c s := by
  rcases hc with rfl | rfl <;> assumption

private theorem par (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid c (paritySpell p) := by
  apply lit c hc <;> cases p <;> simp [Avoid, paritySpell]
private theorem bit (b : Bool) : Avoid c (bitSpell b) := by
  apply lit c hc <;> cases b <;> simp [Avoid, bitSpell]
private theorem edge (e : StoreEdge) : Avoid c (storeEdgeSpell e) := by
  apply lit c hc <;> cases e <;> simp [Avoid, storeEdgeSpell]
private theorem key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  apply lit c hc <;> cases k <;> simp
                                  [Avoid, Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]

private theorem digits (n : Nat) : Avoid c (toString n) :=
  avoid_nat c (by rcases hc with rfl | rfl <;> decide) n

elab "cross_lft_scalar" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
      `(tactic| apply avoid_append)
    else if s.isAppOf ``ToString.toString then
      `(tactic| exact digits c hc _)
    else if s.isAppOf ``ite then `(tactic| apply avoid_ite)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
            `(tactic| exact par c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then
            `(tactic| exact bit c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
            `(tactic| exact edge c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey then
            `(tactic| exact key c hc _)
    else if s.hasFVar || s.hasMVar then throwError "cross_lft_scalar: symbolic field {s}"
    else `(tactic| (apply lit c hc <;> simp [Avoid]))
  Lean.Elab.Tactic.evalTactic tac
macro "cross_lft_scalar_tac" : tactic => `(tactic| repeat' cross_lft_scalar)

private theorem state (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q n =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; cross_lft_scalar_tac
  | header =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; cross_lft_scalar_tac
  | final k =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; cross_lft_scalar_tac

private theorem scopedName (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (sourceStateName p s) := by
  dsimp only [sourceStateName]
  exact avoid_append (avoid_append (par c hc p) (lit c hc (by simp [Avoid]) (by simp [Avoid])))
    (state c hc s)

private theorem routeKey (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by
  apply lit c hc <;> cases k <;> simp [Avoid, Tile.Construction.Passes.Lift.Lft1Route.routeKeyName]

private theorem resetToken (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none => exact avoid_append (lit c hc (by simp [Avoid]) (by simp [Avoid])) (state c hc s)
  | some k =>
    cases k with
    | D => exact key c hc .D
    | T => exact key c hc .T
    | dormantBad => exact key c hc .dormantBad

private theorem copyName (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.passName j) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.passName]
  cross_lft_scalar_tac
private theorem copyKey (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.passKey]
  cross_lft_scalar_tac
private theorem copyMode (mu : Bool) : Avoid c (Tile.Construction.Passes.Lift.CopyFamily.modeName
    mu) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeName]
  cross_lft_scalar_tac

elab "cross_lft_field" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Control.sourceStateName then
        `(tactic| exact state c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName then
            `(tactic| exact scopedName c hc _ _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell then
            `(tactic| exact resetToken c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Route.routeKeyName then
            `(tactic| exact routeKey c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.CopyFamily.passName then
            `(tactic| exact copyName c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.CopyFamily.passKey then
            `(tactic| exact copyKey c hc _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.CopyFamily.modeName then
            `(tactic| exact copyMode c hc _)
    else `(tactic| cross_lft_scalar)
  Lean.Elab.Tactic.evalTactic tac
macro "cross_lft_field_tac" : tactic => `(tactic| repeat' cross_lft_field)

private theorem tuple (tr : Transition) : Avoid c (transitionTuple tr) := by
  dsimp only [transitionTuple]
  cross_lft_field_tac

elab "cross_lft_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact tuple c hc _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| cross_lft_field))
macro "cross_lft_tac" : tactic => `(tactic| repeat' cross_lft_step)

private theorem northBase (s : String) (hs : Avoid c s) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Spelling.northBase s) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northBase]
  repeat' first | exact hs | cross_lft_step
private theorem north (g : NorthPort) : Avoid c (northPortSpell g) := by
  cases g
  case bridge tr n out => dsimp only [northPortSpell]; cross_lft_tac
  all_goals
    dsimp only [northPortSpell]
    apply northBase c hc
    cross_lft_tac
private theorem guide (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : GuidePort) : Avoid c (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> cross_lft_tac
private theorem reset (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  cross_lft_tac
private theorem shear (s : String) (k : Nat) (hs : Avoid c s) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  repeat' first | exact hs | cross_lft_step

private theorem base (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (l : LL) : Avoid c (Tile.Construction.Passes.Lift.Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL]
  all_goals first
    | exact north c hc _
    | exact guide c hc _ _ _
    | exact reset c hc _ _
    | cross_lft_tac
private theorem station (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (l : LL) : Avoid c (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) := by
  induction l
  case shear l k ih => exact shear c hc _ k ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
        Tile.Construction.Passes.Lift.Lift1J.spellW]
    exact base c hc p s b _

private theorem routeBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (l : LR) :
        Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l
  case launch =>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    cases k <;> cross_lft_tac
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.resetStart,
      Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
          Tile.Construction.Passes.Lift.Lft1Route.tailFork,
          Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
      Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westIn,
          Tile.Construction.Passes.Lift.Lft1Route.westEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westArrive,
          Tile.Construction.Passes.Lift.Lft1Route.upperStart,
          Tile.Construction.Passes.Lift.Lft1Route.headEdge,
      Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    cross_lft_tac
private theorem route (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (l : LR) :
        Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    exact routeBase c hc p k _

private theorem copyBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu b : Bool) (l : LL) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.baseL p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b l)) := by
  rw [baseL_word, copySpell_word _ _ _ (baseWord_good p b l)]
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [baseWord, stateWord, transitionWord, renderW, pieceStr, List.map,
      concat_cons, concat_nil] <;> repeat' cross_lft_step

private theorem copyStation (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu b : Bool) (l : LL) : Avoid c
    (Tile.Construction.Passes.Lift.Lift1J.spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell
        j mu ∘
      Tile.Construction.Passes.Lift.Lift1J.baseL p
          Tile.Construction.Passes.Lift.CopyFamily.identityState b) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellW, Function.comp_apply]
    exact copyBase c hc p j mu b _

private theorem trvHeader (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Bool) : Avoid c
    (Tile.Construction.Travel.TrvRoute.trvLaunch p (if mu then .T else .D)) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
      Tile.Construction.Travel.TrvSpelling.northPortSpell,
    Tile.Construction.Travel.TrvSpelling.northBase,
        Tile.Construction.Travel.TrvSpelling.sourceStateName]
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.trv_source_mode]
  simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.trv_parity]
  repeat' cross_lft_step

private theorem copyLaunch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) : Avoid c (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    repeat' cross_lft_step
  · exact trvHeader c hc p.flip mu

private theorem copyRouteBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) (l : LR) : Avoid c (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu
        l) := by
  by_cases h : l = .launch
  · subst l
    exact copyLaunch c hc p j mu
  · rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne p j mu l h, baseR_word p l h,
      copySpell_word _ _ _ (routeBaseWord_good p l)]
    cases l <;> (try exact (h rfl).elim) <;>
      dsimp only [routeBaseWord, keyedWord, renderW, pieceStr, List.map,
        concat_cons, concat_nil]
    all_goals
      try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
      cross_lft_tac
private theorem copyRoute (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) (l : LR) : Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    exact copyRouteBase c hc p j mu _

/-- Both original LIFT1 and COPY, with their actual source-supported faces. -/
theorem receiving {L : String} {d : Direction 3} (h :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft L d) :
    Avoid c L := by
  rcases h with h | h
  · rcases h with ⟨gamma,⟨p,s,b,en,hen,e,he⟩,rfl,hd⟩ | ⟨p,k,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
      exact station c hc p s b l
    · exact route c hc p k l
  · rcases h with ⟨p,j,mu,b,gamma,⟨en,hen,e,he⟩,rfl,hd⟩ | ⟨p,j,mu,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag]
      exact copyStation c hc p j mu b l
    · exact copyRoute c hc p j mu l

end LftClean

/-! The original TDM pass fields contain M; only its genuine final DELAY
launch changes that field, to the original DLY state field containing Y. -/
private def HasM (s : String) : Prop := 'M' ∈ s.toList
private theorem hasM_left {a b : String} (h : HasM a) : HasM (a ++ b) := by
  simpa only [HasM, String.toList_append] using (List.mem_append_left b.toList h)
private theorem hasM_right {a b : String} (h : HasM b) : HasM (a ++ b) := by
  simpa only [HasM, String.toList_append] using (List.mem_append_right a.toList h)
private theorem hasM_mem {s : String} (h : HasM s) : 'M' ∈ s.toList := h
private theorem hasM_pass (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    HasM (Tile.Construction.Passes.Tdm.Core.passName j) := by
  change 'M' ∈ ("TDM." ++ toString (j.val+1)).toList
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (by decide)
private theorem hasM_key (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    HasM (Tile.Construction.Passes.Tdm.RouteFamily.routeKey j) := by
  change 'M' ∈ ("TDM" ++ toString (j.val+1)).toList
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (by decide)
attribute [local irreducible] HasM

/-- Walk the original serializer's append tree until a source pass/key field
or a fixed literal supplies M. Other symbolic fields are left untouched. -/
syntax "cross_M_tac" : tactic
elab_rules : tactic
  | `(tactic| cross_M_tac) => do
    let t ← Lean.Elab.Tactic.getMainTarget
    let s := t.consumeMData.appArg!
    let tac ←
      if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
        `(tactic| first | (apply hasM_left; cross_M_tac) | (apply hasM_right; cross_M_tac))
      else if s.isAppOf ``Tile.Construction.Passes.Tdm.Core.passName then
              `(tactic| exact hasM_pass _)
      else if s.isAppOf ``Tile.Construction.Passes.Tdm.RouteFamily.routeKey then
              `(tactic| exact hasM_key _)
      else if s.hasFVar || s.hasMVar then throwError "cross_M_tac: no source M field in {s}"
      else `(tactic| (unfold HasM; decide))
    Lean.Elab.Tactic.evalTactic tac

private theorem tdm_base_M (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (p b : Bool) (l : LL) (hl : Tile.Construction.Passes.Tdm.SpellInj.NS l) :
    HasM (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b l) := by
  cases l <;> (try exact (hl : False).elim) <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Tdm.StationRef.spellM,
        Tile.Construction.Passes.Tdm.StationRef.spellBaseM,
      Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
      Tile.Construction.Passes.Tdm.North.transitionFields,
          Tile.Construction.Passes.Tdm.North.bridgeLab,
      Tile.Construction.Passes.Tdm.North.sa, Tile.Construction.Passes.Tdm.North.baseLab,
          Tile.Construction.Passes.Tdm.North.rawLab,
      Tile.Construction.Passes.Tdm.North.stateName, Tile.Construction.Passes.Tdm.Core.modeSpell,
      Tile.Construction.Passes.Tdm.Core.guidePortSpell,
          Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
  all_goals
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
          Tile.Construction.Probe.SpellFaithful3.intercalate5,
      Tile.Construction.Probe.SpellFaithful3.intercalate6,
          Tile.Construction.Probe.SpellFaithful3.intercalate7]
    cross_M_tac

theorem tdm_station_M (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : GLab) (hg : CanonN gamma = true) : 'M' ∈ (spellGM j mu gamma).toList := by
  have hb (gamma : GLab) (hg : CanonN gamma = true) (hs : NSN gamma = true) :
      'M' ∈ (spellGM j mu gamma).toList := by
    obtain ⟨jN,p,b,l,hl,rfl | rfl⟩ := Tile.Construction.Passes.Tdm.LabelDir.ns_of_canon gamma hg hs
    · exact hasM_mem (tdm_base_M j mu p false l hl)
    · exact hasM_mem (tdm_base_M j mu p b l hl)
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    rw [Tile.Construction.Passes.Tdm.LabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _ (hb _ hbase.1 hbase.2))
  · exact hb gamma hg hs

private theorem delayBase_Y (p : Bool) :
    'Y' ∈ (Tile.Construction.Passes.Tdm.ComponentOrient.delayBase p).toList := by
  obtain ⟨tail,hs⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.delay_name_head
      Tile.Construction.Passes.Delay.Control.initial
  have hy : 'Y' ∈ ("DLY." : String).toList := by decide
  dsimp only [Tile.Construction.Passes.Tdm.ComponentOrient.delayBase,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Delay.Control.sourceStateName]
  rw [hs]
  simp only [String.toList_append, List.mem_append]
  tauto

theorem tdm_route_hit (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (p : Bool)
    (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'M' ∈ (spellTM j mu p l).toList ∨ 'Y' ∈ (spellTM j mu p l).toList := by
  cases l
  case missing => exact (hl : False).elim
  case shear a n =>
    have ih : 'M' ∈ (spellTM j mu p a).toList ∨ 'Y' ∈ (spellTM j mu p a).toList := by
      exact tdm_route_hit j mu p a
          (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear hl)
    dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
    simp only [String.toList_append, List.mem_append]
    tauto
  case launch =>
    by_cases hj : j.val < 2
    · left
      change 'M' ∈ (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p).toList
      dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
      rw [dif_pos hj]
      exact hasM_mem (tdm_base_M ⟨j.val+1,by omega⟩ mu (!p) false (.lo false 3) trivial)
    · right
      rw [Tile.Construction.Passes.Tdm.ComponentOrient.final_launch j mu p hj, String.toList_append]
      exact List.mem_append_left _ (delayBase_Y p)
  all_goals
    left
    apply hasM_mem
    dsimp only [spellTM, Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westIn,
          Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
          Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
      Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
      Tile.Construction.Passes.Tdm.RouteFamily.keyed, Tile.Construction.Passes.Tdm.Core.modeSpell]
    cross_M_tac
termination_by l

end Tile.Construction.Passes.Tdm.CrossOrient

#check @Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
#check @Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde
#check @Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch
#check @Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch

#check @Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree

#check @Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit
#print axioms Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit
