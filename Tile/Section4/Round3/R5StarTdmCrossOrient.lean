/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmComponentOrient
import Tile.Section4.Round3.R5StarLftCopyGrammar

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

namespace Tile.Section4.Round3.R5StarTdmCrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J (LL)
open R5Lift1RouteJ (LR)
open R5TdnStructJ (GLab)
open R5StarFOrientCore (Functional Safe OrientedBy)
open R5StarTdmComponentOrient (RecvTdm recvTdm_functional recvTdm_safe)
open R5StarTdnComponentOrient (RecvTdn recvTdn_functional recvTdn_safe)
open R5StarTdmLabelDir (spellGM RecvM)
open R5StarTdmRouteRef (spellTM RecvTMR)
open R5StarTdmSpellInj (phi modeStr)
open R5SpellFaithful3 (CanonN NSN)

private def Avoid (c : Char) (s : String) : Prop := c ∉ s.toList

private theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (R5SpellFaithful.digits_isDigit n c (by simpa using hn))

private theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

private theorem avoid_store (e : LiftLft1R5Spelling.StoreEdge) :
    Avoid '~' (LiftLft1R5Spelling.storeEdgeSpell e) := by
  cases e <;> simp [Avoid, LiftLft1R5Spelling.storeEdgeSpell]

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
    else if s.isAppOf ``LiftLft1R5Spelling.storeEdgeSpell then `(tactic| exact avoid_store _)
    else if s.hasFVar || s.hasMVar then throwError "cross_avoid_step: symbolic field {s}"
    else `(tactic| simp [Avoid])
  Lean.Elab.Tactic.evalTactic tac
macro "cross_avoid_tac" : tactic => `(tactic| repeat' cross_avoid_step)

private theorem tdn_base_avoids (j : TdnStructuralCore.Pass) (p b : Bool) (l : LL) :
    Avoid '~' (R5TdnStructJ.spellBase j p b l) := by
  cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›) <;>
    dsimp only [R5TdnStructJ.spellBase, TdnStructuralCore.lo,
      TdnStructuralCore.northBase, TdnStructuralCore.stateName,
      TdnStructuralCore.passName, TdnStructuralCore.parityName,
      TdnStructuralCore.bitName, TdnStructuralCore.guideIn,
      TdnStructuralCore.guideEdge, TdnStructuralCore.guideFork,
      TdnStructuralCore.resetStart, TdnStructuralCore.keyName,
      TdnStructuralStation.localLab, TdnStructuralStation.transitionLab,
      TdnStructuralStation.transitionFields, TdnStructuralStation.bridgeLab,
      TdnStructuralStation.sa, TdnStructuralStation.baseLab,
      TdnStructuralStation.rawLab]
  all_goals
    try simp only [List.cons_append, List.nil_append, R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      R5SpellFaithful3.intercalate5, R5SpellFaithful3.intercalate6,
      R5SpellFaithful3.intercalate7]
    cross_avoid_tac

private theorem tdn_station_avoids (j : TdnStructuralCore.Pass) (p b : Bool) (l : LL) :
    Avoid '~' (R5TdnStructJ.spellN j p b l) := by
  induction l
  case shear l n ih =>
    dsimp only [R5TdnStructJ.spellN, TdnStructuralCore.shearSpelling]
    repeat' first | assumption | cross_avoid_step
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [R5TdnStructJ.spellN]
    exact tdn_base_avoids j p b _

private theorem tdn_launch_avoids (j : TdnStructuralCore.Pass) (p : Bool) :
    Avoid '~' (TdnStructuralCore.nextLaunch j p) := by
  unfold TdnStructuralCore.nextLaunch
  split
  · dsimp only [TdnStructuralCore.lo, TdnStructuralCore.northBase,
      TdnStructuralCore.stateName, TdnStructuralCore.passName,
      TdnStructuralCore.parityName]
    cross_avoid_tac
  · dsimp only [TdnStructuralCore.q6serLaunch, TdnStructuralCore.northBase,
      TdnStructuralCore.parityName]
    cross_avoid_tac

private theorem tdn_route_avoids (j : TdnStructuralCore.Pass) (p : Bool) (l : LR) :
    Avoid '~' (R5TdnRouteJ.spellT j p l) := by
  induction l
  case shear l n ih =>
    dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.shearSpelling]
    repeat' first | assumption | cross_avoid_step
  case launch => exact tdn_launch_avoids j p
  case missing => change Avoid '~' "<missing-crossing>"; simp [Avoid]
  all_goals
    dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.resetStart,
      TdnStructuralRoute.tailEdge, TdnStructuralRoute.tailFork,
      TdnStructuralRoute.lowerStart, TdnStructuralRoute.lowerEdge,
      TdnStructuralRoute.westIn, TdnStructuralRoute.westEdge,
      TdnStructuralRoute.westArrive, TdnStructuralRoute.upperStart,
      TdnStructuralRoute.headEdge, TdnStructuralRoute.routeLabel,
      TdnStructuralRoute.keyed, TdnStructuralCore.keyName,
      TdnStructuralCore.parityName]
    try simp only [List.cons_append, List.nil_append, R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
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
    (mu : TdmStructuralCore.Mode)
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

private theorem tdm_station_tilde (j : TdmStructuralCore.Pass) (mu : TdmStructuralCore.Mode)
    (gamma : GLab) (hg : CanonN gamma = true) : '~' ∈ (spellGM j mu gamma).toList := by
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := R5SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, R5SpellFaithful2.privBase]
    rw [R5StarTdmLabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _
      (tilde_of_phi_suffix mu (R5StarTdmLabelDir.phi_spellGM j mu _ hbase.1 hbase.2)))
  · exact tilde_of_phi_suffix mu (R5StarTdmLabelDir.phi_spellGM j mu gamma hg hs)

private theorem tdm_route_base_tilde (j : TdmStructuralCore.Pass)
    (mu : TdmStructuralCore.Mode) (p : Bool) (l : LR) (hl : R5SpellFaithful.NotShear l) :
    '~' ∈ (spellTM j mu p l).toList := by
  by_cases he : l = .launch
  · subst l
    by_cases hj : j.val < 2
    · exact tilde_of_phi_suffix mu (R5StarTdmRouteDir.phi_launch j mu p hj)
    · rw [R5StarTdmComponentOrient.final_launch j mu p hj, String.toList_append]
      apply List.mem_append_right
      cases mu <;> simp [modeStr]
  · exact tilde_of_phi_suffix mu
      (R5StarTdmRouteDir.phi_spellTM j mu p l hl (fun h => (he h).elim))

private theorem tdm_route_tilde (j : TdmStructuralCore.Pass)
    (mu : TdmStructuralCore.Mode) (p : Bool) (l : LR) (hl : R5SpellFaithful.Shallow l) :
    '~' ∈ (spellTM j mu p l).toList := by
  cases l
  case shear a n =>
    dsimp only [spellTM, FamilyF0TdmStructural.shearSpelling]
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
  · exact tdm_route_tilde j mu p _ (R5StarTdnRouteOrient.inLab_shallow en hen)

/-- TDM and TDN use different original mode conventions, even at their
true final launches. No pass, parity or mode equality is assumed. -/
theorem tdm_tdn_agree {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (hn : RecvTdn L d') : d = d' :=
  (tdn_no_tilde hn (tdm_has_tilde hm)).elim

/-- The actual TRAVEL launch into TDM is received by the original first LU. -/
theorem trv_tdm_launch (p : DelayStructuralControl.Parity) (mu : TravelTrvR5Key.Mode) :
    RecvTdm (TravelTrvR5Route.tdmLaunch p mu) zm := by
  refine Or.inl ⟨0,TravelTrvR5Route.tdmMode mu,
    .rdr 0 (TravelTrvR5Route.boolParity p) (.lo false 3),rfl,?_,rfl⟩
  rfl

/-- The actual TRAVEL DELAY launch is also the final TDM gate's launch.
The reference LU supplies its direction, not physical TDM stock membership. -/
theorem trv_delay_launch (p : DelayStructuralControl.Parity) (mu : TravelTrvR5Key.Mode) :
    RecvTdm (TravelTrvR5Route.delayLaunch p mu) zm := by
  refine Or.inr ⟨2,TravelTrvR5Route.tdmMode mu,TravelTrvR5Route.boolParity p.flip,
    R5TdnRouteJ.luE,R5TdnRouteJ.luE_mem,?_,rfl⟩
  change TdmStructuralRouteFamily.nextLaunch 2 (TravelTrvR5Route.tdmMode mu)
      (TravelTrvR5Route.boolParity p.flip) = _
  dsimp only [TdmStructuralRouteFamily.nextLaunch]
  rw [dif_neg (by decide : ¬ (2 : TdmStructuralCore.Pass).val < 2)]
  cases p <;> cases mu <;> rfl

/-! ## TRAVEL: source words without modes, and the four genuine shared launches -/

private theorem trv_key_avoids (k : TravelTrvR5Key.Key) :
    Avoid '~' (TravelTrvR5Key.keyName k) := by
  cases k <;> simp [TravelTrvR5Key.keyName, Avoid]

private theorem trv_name_avoids (s : TravelTrvR5Control.State) :
    Avoid '~' (TravelTrvR5Control.sourceStateName s) := by
  unfold TravelTrvR5Control.sourceStateName
  cases TravelTrvR5Control.stateName s with
  | q n =>
    dsimp only [TravelTrvR5Control.renderStateName]
    cross_avoid_tac
  | header mu => cases mu <;> simp [TravelTrvR5Control.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ TravelTrvR5Key.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [TravelTrvR5Control.renderStateName,
        TravelTrvR5Control.renderFinalKey, Avoid]

private theorem trv_par_avoids (p : DelayStructuralControl.Parity) :
    Avoid '~' (TravelTrvR5Spelling.paritySpell p) := by
  cases p <;> simp [TravelTrvR5Spelling.paritySpell, Avoid]

private theorem trv_bit_avoids (b : Bool) : Avoid '~' (TravelTrvR5Spelling.bitSpell b) := by
  cases b <;> simp [TravelTrvR5Spelling.bitSpell, Avoid]

private theorem trv_store_avoids (e : TravelTrvR5Spelling.StoreEdge) :
    Avoid '~' (TravelTrvR5Spelling.storeEdgeSpell e) := by
  cases e <;> simp [TravelTrvR5Spelling.storeEdgeSpell, Avoid]

private theorem trv_scoped_avoids (p : DelayStructuralControl.Parity)
    (s : TravelTrvR5Control.State) : Avoid '~' (TravelTrvR5Spelling.sourceStateName p s) := by
  dsimp only [TravelTrvR5Spelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

elab "cross_trv_scalar" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``TravelTrvR5Control.sourceStateName then `(tactic| exact trv_name_avoids _)
    else if s.isAppOf ``TravelTrvR5Spelling.sourceStateName then `(tactic| exact trv_scoped_avoids _ _)
    else if s.isAppOf ``TravelTrvR5Spelling.paritySpell then `(tactic| exact trv_par_avoids _)
    else if s.isAppOf ``TravelTrvR5Spelling.bitSpell then `(tactic| exact trv_bit_avoids _)
    else if s.isAppOf ``TravelTrvR5Spelling.storeEdgeSpell then `(tactic| exact trv_store_avoids _)
    else if s.isAppOf ``TravelTrvR5Key.keyName then `(tactic| exact trv_key_avoids _)
    else `(tactic| cross_avoid_step)
  Lean.Elab.Tactic.evalTactic tac
macro "cross_trv_scalar_tac" : tactic => `(tactic| repeat' cross_trv_scalar)

private theorem trv_tuple_avoids (tr : TravelTrvR5Spelling.Transition) :
    Avoid '~' (TravelTrvR5Spelling.transitionTuple tr) := by
  dsimp only [TravelTrvR5Spelling.transitionTuple]
  cross_trv_scalar_tac

private theorem trv_reset_token_avoids (s : TravelTrvR5Control.State) :
    Avoid '~' (TravelTrvR5Spelling.resetTokenSpell s) := by
  unfold TravelTrvR5Spelling.resetTokenSpell
  cases TravelTrvR5Control.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

elab "cross_trv_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``TravelTrvR5Spelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact trv_tuple_avoids _))
  else if s.isAppOf ``TravelTrvR5Spelling.resetTokenSpell then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact trv_reset_token_avoids _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| cross_trv_scalar))
macro "cross_trv_tac" : tactic => `(tactic| repeat' cross_trv_step)

private theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (TravelTrvR5Spelling.northBase s) := by
  dsimp only [TravelTrvR5Spelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

private theorem trv_north_avoids (g : TravelTrvR5Spelling.NorthPort) :
    Avoid '~' (TravelTrvR5Spelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [TravelTrvR5Spelling.northPortSpell]
    cross_trv_tac
  all_goals
    dsimp only [TravelTrvR5Spelling.northPortSpell]
    apply trv_north_base_avoids
    cross_trv_tac

private theorem trv_guide_avoids (p : DelayStructuralControl.Parity)
    (s : TravelTrvR5Control.State) (g : TravelTrvR5Spelling.GuidePort) :
    Avoid '~' (TravelTrvR5Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [TravelTrvR5Spelling.guidePortSpell] <;> cross_trv_tac

private theorem trv_reset_avoids (p : DelayStructuralControl.Parity)
    (s : TravelTrvR5Control.State) : Avoid '~' (TravelTrvR5Spelling.resetStartSpell p s) := by
  dsimp only [TravelTrvR5Spelling.resetStartSpell]
  cross_trv_tac

theorem trv_station_avoids (gamma : R5TravelJ.GLab)
    (hg : R5SpellFaithful2.CanonT gamma = true) : Avoid '~' (R5TravelJ.spellG gamma) := by
  rcases R5StarTrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

theorem trv_route_reset_avoids (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) : Avoid '~' (TravelTrvR5Route.resetStart p k) := by
  dsimp only [TravelTrvR5Route.resetStart]
  cross_trv_tac

theorem trv_port_avoids (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) (pi : FamilySelectKeyedRouteStructural.Port)
    (hp : pi ≠ .launch) : Avoid '~' (R5TravelJ.portSpell p k pi) := by
  cases pi <;> (try cases ‹FamilySelectKeyedRouteStructural.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [R5TravelJ.portSpell, Function.comp_apply, R5TravelJ.portRL,
      R5TravelJ.spellRL, TravelTrvR5Route.tailEdge, TravelTrvR5Route.tailFork,
      TravelTrvR5Route.lowerStart, TravelTrvR5Route.lowerEdge,
      TravelTrvR5Route.westIn, TravelTrvR5Route.westEdge,
      TravelTrvR5Route.westArrive, TravelTrvR5Route.upperStart,
      TravelTrvR5Route.headEdge, TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed]
  all_goals
    try simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
    cross_trv_tac

private theorem trv_self_launch_avoids (p : DelayStructuralControl.Parity)
    (mu : TravelTrvR5Key.Mode) : Avoid '~' (TravelTrvR5Route.trvLaunch p mu) :=
  trv_north_avoids (.lo p (TravelTrvR5Control.initial mu) 3)

private theorem trv_tdn_launch_avoids (p : DelayStructuralControl.Parity) (n : Nat) :
    Avoid '~' (TravelTrvR5Route.tdnLaunch p n) := by
  dsimp only [TravelTrvR5Route.tdnLaunch]
  cross_trv_tac

/-- TRAVEL/TDM overlap is allowed at the four original TDM/DELAY launches;
their receiving direction is proved internally rather than excluded. -/
theorem tdm_trv_agree {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (ht : R5StarTrvLabelDir.RecvDir L d') : d = d' := by
  rcases ht with ⟨gamma,hg,rfl,rfl⟩ | ⟨p,k,pi,rfl,rfl⟩ | ⟨p,k,rfl,rfl⟩
  · exact ((avoid_not_mem (trv_station_avoids gamma hg)) (tdm_has_tilde hm)).elim
  · by_cases hp : pi = .launch
    · subst pi
      change RecvTdm (TravelTrvR5Route.nextLaunch p k) d at hm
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

open LiftLft1R5Spelling
open R5StarLftCopyGrammar.SourceWord
open R5StarReplaceChunks (concat_cons concat_nil)

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')
include hc

private theorem lit {s : String} (hM : Avoid 'M' s) (hY : Avoid 'Y' s) : Avoid c s := by
  rcases hc with rfl | rfl <;> assumption

private theorem par (p : DelayStructuralControl.Parity) : Avoid c (paritySpell p) := by
  apply lit c hc <;> cases p <;> simp [Avoid, paritySpell]
private theorem bit (b : Bool) : Avoid c (bitSpell b) := by
  apply lit c hc <;> cases b <;> simp [Avoid, bitSpell]
private theorem edge (e : StoreEdge) : Avoid c (storeEdgeSpell e) := by
  apply lit c hc <;> cases e <;> simp [Avoid, storeEdgeSpell]
private theorem key (k : LiftLft1R5Control.FinalKey) :
    Avoid c (LiftLft1R5Control.renderFinalKey k) := by
  apply lit c hc <;> cases k <;> simp [Avoid, LiftLft1R5Control.renderFinalKey]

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
    else if s.isAppOf ``LiftLft1R5Spelling.paritySpell then `(tactic| exact par c hc _)
    else if s.isAppOf ``LiftLft1R5Spelling.bitSpell then `(tactic| exact bit c hc _)
    else if s.isAppOf ``LiftLft1R5Spelling.storeEdgeSpell then `(tactic| exact edge c hc _)
    else if s.isAppOf ``LiftLft1R5Control.renderFinalKey then `(tactic| exact key c hc _)
    else if s.hasFVar || s.hasMVar then throwError "cross_lft_scalar: symbolic field {s}"
    else `(tactic| (apply lit c hc <;> simp [Avoid]))
  Lean.Elab.Tactic.evalTactic tac
macro "cross_lft_scalar_tac" : tactic => `(tactic| repeat' cross_lft_scalar)

private theorem state (s : LiftLft1R5Control.State) :
    Avoid c (LiftLft1R5Control.sourceStateName s) := by
  unfold LiftLft1R5Control.sourceStateName
  cases LiftLft1R5Control.stateName s with
  | q n => dsimp only [LiftLft1R5Control.renderStateName]; cross_lft_scalar_tac
  | header => dsimp only [LiftLft1R5Control.renderStateName]; cross_lft_scalar_tac
  | final k => dsimp only [LiftLft1R5Control.renderStateName]; cross_lft_scalar_tac

private theorem scopedName (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State) :
    Avoid c (sourceStateName p s) := by
  dsimp only [sourceStateName]
  exact avoid_append (avoid_append (par c hc p) (lit c hc (by simp [Avoid]) (by simp [Avoid])))
    (state c hc s)

private theorem routeKey (k : LiftLft1R5Route.RouteKey) :
    Avoid c (LiftLft1R5Route.routeKeyName k) := by
  apply lit c hc <;> cases k <;> simp [Avoid, LiftLft1R5Route.routeKeyName]

private theorem resetToken (s : LiftLft1R5Control.State) : Avoid c (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases LiftLft1R5Control.finalKey s with
  | none => exact avoid_append (lit c hc (by simp [Avoid]) (by simp [Avoid])) (state c hc s)
  | some k =>
    cases k with
    | D => exact key c hc .D
    | T => exact key c hc .T
    | dormantBad => exact key c hc .dormantBad

private theorem copyName (j : LiftCopyR5Family.Pass) : Avoid c (LiftCopyR5Family.passName j) := by
  dsimp only [LiftCopyR5Family.passName]
  cross_lft_scalar_tac
private theorem copyKey (j : LiftCopyR5Family.Pass) : Avoid c (LiftCopyR5Family.passKey j) := by
  dsimp only [LiftCopyR5Family.passKey]
  cross_lft_scalar_tac
private theorem copyMode (mu : Bool) : Avoid c (LiftCopyR5Family.modeName mu) := by
  dsimp only [LiftCopyR5Family.modeName]
  cross_lft_scalar_tac

elab "cross_lft_field" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOf ``LiftLft1R5Control.sourceStateName then `(tactic| exact state c hc _)
    else if s.isAppOf ``LiftLft1R5Spelling.sourceStateName then `(tactic| exact scopedName c hc _ _)
    else if s.isAppOf ``LiftLft1R5Spelling.resetTokenSpell then `(tactic| exact resetToken c hc _)
    else if s.isAppOf ``LiftLft1R5Route.routeKeyName then `(tactic| exact routeKey c hc _)
    else if s.isAppOf ``LiftCopyR5Family.passName then `(tactic| exact copyName c hc _)
    else if s.isAppOf ``LiftCopyR5Family.passKey then `(tactic| exact copyKey c hc _)
    else if s.isAppOf ``LiftCopyR5Family.modeName then `(tactic| exact copyMode c hc _)
    else `(tactic| cross_lft_scalar)
  Lean.Elab.Tactic.evalTactic tac
macro "cross_lft_field_tac" : tactic => `(tactic| repeat' cross_lft_field)

private theorem tuple (tr : Transition) : Avoid c (transitionTuple tr) := by
  dsimp only [transitionTuple]
  cross_lft_field_tac

elab "cross_lft_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``LiftLft1R5Spelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact tuple c hc _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| cross_lft_field))
macro "cross_lft_tac" : tactic => `(tactic| repeat' cross_lft_step)

private theorem northBase (s : String) (hs : Avoid c s) : Avoid c (LiftLft1R5Spelling.northBase s) := by
  dsimp only [LiftLft1R5Spelling.northBase]
  repeat' first | exact hs | cross_lft_step
private theorem north (g : NorthPort) : Avoid c (northPortSpell g) := by
  cases g
  case bridge tr n out => dsimp only [northPortSpell]; cross_lft_tac
  all_goals
    dsimp only [northPortSpell]
    apply northBase c hc
    cross_lft_tac
private theorem guide (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State)
    (g : GuidePort) : Avoid c (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> cross_lft_tac
private theorem reset (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State) :
    Avoid c (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  cross_lft_tac
private theorem shear (s : String) (k : Nat) (hs : Avoid c s) :
    Avoid c (LiftLft1R5Shear.shearLabel s k) := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  repeat' first | exact hs | cross_lft_step

private theorem base (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State)
    (b : Bool) (l : LL) : Avoid c (R5Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [R5Lift1J.baseL]
  all_goals first
    | exact north c hc _
    | exact guide c hc _ _ _
    | exact reset c hc _ _
    | cross_lft_tac
private theorem station (p : DelayStructuralControl.Parity) (s : LiftLft1R5Control.State)
    (b : Bool) (l : LL) : Avoid c (R5Lift1J.spellC p s b l) := by
  induction l
  case shear l k ih => exact shear c hc _ k ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [R5Lift1J.spellC, R5Lift1J.spellW]
    exact base c hc p s b _

private theorem routeBase (p : DelayStructuralControl.Parity)
    (k : LiftLft1R5Route.RouteKey) (l : LR) : Avoid c (R5Lift1RouteJ.baseR p k l) := by
  cases l
  case launch =>
    dsimp only [R5Lift1RouteJ.baseR, LiftLft1R5Route.nextLaunch]
    cases k <;> cross_lft_tac
  all_goals
    dsimp only [R5Lift1RouteJ.baseR, LiftLft1R5Route.resetStart,
      LiftLft1R5Route.tailEdge, LiftLft1R5Route.tailFork, LiftLft1R5Route.lowerStart,
      LiftLft1R5Route.lowerEdge, LiftLft1R5Route.westIn, LiftLft1R5Route.westEdge,
      LiftLft1R5Route.westArrive, LiftLft1R5Route.upperStart, LiftLft1R5Route.headEdge,
      LiftLft1R5Route.routeLabel, LiftLft1R5Route.keyed]
    try simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
    cross_lft_tac
private theorem route (p : DelayStructuralControl.Parity)
    (k : LiftLft1R5Route.RouteKey) (l : LR) : Avoid c (R5Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [R5Lift1RouteJ.spellR, R5Lift1RouteJ.spellWR]
    exact routeBase c hc p k _

private theorem copyBase (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass)
    (mu b : Bool) (l : LL) :
    Avoid c (LiftCopyR5Family.copySpell j mu (R5Lift1J.baseL p LiftCopyR5Family.identityState b l)) := by
  rw [baseL_word, copySpell_word _ _ _ (baseWord_good p b l)]
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [baseWord, stateWord, transitionWord, renderW, pieceStr, List.map,
      concat_cons, concat_nil] <;> cross_lft_tac

private theorem copyStation (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass)
    (mu b : Bool) (l : LL) : Avoid c
    (R5Lift1J.spellW (LiftCopyR5Family.copySpell j mu ∘
      R5Lift1J.baseL p LiftCopyR5Family.identityState b) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [R5Lift1J.spellW, Function.comp_apply]
    exact copyBase c hc p j mu b _

private theorem trvHeader (p : DelayStructuralControl.Parity) (mu : Bool) : Avoid c
    (TravelTrvR5Route.trvLaunch p (if mu then .T else .D)) := by
  dsimp only [TravelTrvR5Route.trvLaunch, TravelTrvR5Spelling.northPortSpell,
    TravelTrvR5Spelling.northBase, TravelTrvR5Spelling.sourceStateName]
  rw [R5StarLftCopyGrammar.SourceWord.trv_source_mode]
  simp only [R5StarLftCopyGrammar.SourceWord.trv_parity]
  cross_lft_tac

private theorem copyLaunch (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass)
    (mu : Bool) : Avoid c (LiftCopyR5Family.nextLaunch p j mu) := by
  unfold LiftCopyR5Family.nextLaunch
  split
  · dsimp only [LiftCopyR5Family.modeSpell]
    cross_lft_tac
  · exact trvHeader c hc p.flip mu

private theorem copyRouteBase (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass)
    (mu : Bool) (l : LR) : Avoid c (G10PaintLiftCopy.copyBase p j mu l) := by
  by_cases h : l = .launch
  · subst l
    exact copyLaunch c hc p j mu
  · rw [G10PaintLiftCopy.copyBase_ne p j mu l h, baseR_word p l h,
      copySpell_word _ _ _ (routeBaseWord_good p l)]
    cases l <;> (try exact (h rfl).elim) <;>
      dsimp only [routeBaseWord, keyedWord, renderW, pieceStr, List.map,
        concat_cons, concat_nil]
    all_goals
      try simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
      cross_lft_tac
private theorem copyRoute (p : DelayStructuralControl.Parity) (j : LiftCopyR5Family.Pass)
    (mu : Bool) (l : LR) : Avoid c (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; cross_lft_tac
  all_goals
    dsimp only [R5Lift1RouteJ.spellWR]
    exact copyRouteBase c hc p j mu _

/-- Both original LIFT1 and COPY, with their actual source-supported faces. -/
theorem receiving {L : String} {d : Direction 3} (h : R5StarLftCopyGrammar.RecvLft L d) :
    Avoid c L := by
  rcases h with h | h
  · rcases h with ⟨gamma,⟨p,s,b,en,hen,e,he⟩,rfl,hd⟩ | ⟨p,k,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [R5Lift1J.spellG_tag]
      exact station c hc p s b l
    · exact route c hc p k l
  · rcases h with ⟨p,j,mu,b,gamma,⟨en,hen,e,he⟩,rfl,hd⟩ | ⟨p,j,mu,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [R5Lift1J.spellG2_tag]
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
private theorem hasM_pass (j : TdmStructuralCore.Pass) : HasM (TdmStructuralCore.passName j) := by
  change 'M' ∈ ("TDM." ++ toString (j.val+1)).toList
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (by decide)
private theorem hasM_key (j : TdmStructuralCore.Pass) : HasM (TdmStructuralRouteFamily.routeKey j) := by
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
      else if s.isAppOf ``TdmStructuralCore.passName then `(tactic| exact hasM_pass _)
      else if s.isAppOf ``TdmStructuralRouteFamily.routeKey then `(tactic| exact hasM_key _)
      else if s.hasFVar || s.hasMVar then throwError "cross_M_tac: no source M field in {s}"
      else `(tactic| (unfold HasM; decide))
    Lean.Elab.Tactic.evalTactic tac

private theorem tdm_base_M (j : TdmStructuralCore.Pass) (mu : Bool)
    (p b : Bool) (l : LL) (hl : R5StarTdmSpellInj.NS l) :
    HasM (R5StarTdmStationRef.spellM j mu p b l) := by
  cases l <;> (try exact (hl : False).elim) <;> (try cases ‹LiftLft1R5Spelling.GuidePort›) <;>
    dsimp only [R5StarTdmStationRef.spellM, R5StarTdmStationRef.spellBaseM,
      TdmStructuralNorth.lo, TdmStructuralNorth.localLab, TdmStructuralNorth.transitionLab,
      TdmStructuralNorth.transitionFields, TdmStructuralNorth.bridgeLab,
      TdmStructuralNorth.sa, TdmStructuralNorth.baseLab, TdmStructuralNorth.rawLab,
      TdmStructuralNorth.stateName, TdmStructuralCore.modeSpell,
      TdmStructuralCore.guidePortSpell, TdmStructuralForkFamily.resetStartForkSpelling]
  all_goals
    try simp only [List.cons_append, List.nil_append, R5SpellFaithful.intercalate1,
      R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
      R5SpellFaithful.intercalate4, R5SpellFaithful3.intercalate5,
      R5SpellFaithful3.intercalate6, R5SpellFaithful3.intercalate7]
    cross_M_tac

theorem tdm_station_M (j : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : GLab) (hg : CanonN gamma = true) : 'M' ∈ (spellGM j mu gamma).toList := by
  have hb (gamma : GLab) (hg : CanonN gamma = true) (hs : NSN gamma = true) :
      'M' ∈ (spellGM j mu gamma).toList := by
    obtain ⟨jN,p,b,l,hl,rfl | rfl⟩ := R5StarTdmLabelDir.ns_of_canon gamma hg hs
    · exact hasM_mem (tdm_base_M j mu p false l hl)
    · exact hasM_mem (tdm_base_M j mu p b l hl)
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := R5SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, R5SpellFaithful2.privBase]
    rw [R5StarTdmLabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _ (hb _ hbase.1 hbase.2))
  · exact hb gamma hg hs

private theorem delayBase_Y (p : Bool) :
    'Y' ∈ (R5StarTdmComponentOrient.delayBase p).toList := by
  obtain ⟨tail,hs⟩ := R5StarTdmComponentOrient.delay_name_head DelayStructuralControl.initial
  have hy : 'Y' ∈ ("DLY." : String).toList := by decide
  dsimp only [R5StarTdmComponentOrient.delayBase, DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase, DelayStructuralControl.sourceStateName]
  rw [hs]
  simp only [String.toList_append, List.mem_append]
  tauto

theorem tdm_route_hit (j : TdmStructuralCore.Pass) (mu : Bool) (p : Bool)
    (l : LR) (hl : R5SpellFaithful.Shallow l) :
    'M' ∈ (spellTM j mu p l).toList ∨ 'Y' ∈ (spellTM j mu p l).toList := by
  cases l
  case missing => exact (hl : False).elim
  case shear a n =>
    have ih : 'M' ∈ (spellTM j mu p a).toList ∨ 'Y' ∈ (spellTM j mu p a).toList := by
      exact tdm_route_hit j mu p a (R5SpellFaithful2.shallow_of_notShear hl)
    dsimp only [spellTM, FamilyF0TdmStructural.shearSpelling]
    simp only [String.toList_append, List.mem_append]
    tauto
  case launch =>
    by_cases hj : j.val < 2
    · left
      change 'M' ∈ (TdmStructuralRouteFamily.nextLaunch j mu p).toList
      dsimp only [TdmStructuralRouteFamily.nextLaunch]
      rw [dif_pos hj]
      exact hasM_mem (tdm_base_M ⟨j.val+1,by omega⟩ mu (!p) false (.lo false 3) trivial)
    · right
      rw [R5StarTdmComponentOrient.final_launch j mu p hj, String.toList_append]
      exact List.mem_append_left _ (delayBase_Y p)
  all_goals
    left
    apply hasM_mem
    dsimp only [spellTM, TdmStructuralRouteFamily.resetStart,
      TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
      TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
      TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
      TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
      TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
      TdmStructuralRouteFamily.keyed, TdmStructuralCore.modeSpell]
    cross_M_tac
termination_by l

/-- Same-label direction agreement on the entire original LIFT1/COPY relation.
The genuine final DELAY launch and all crossed labels remain in the domain. -/
theorem tdm_lft_agree {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (hl : R5StarLftCopyGrammar.RecvLft L d') : d = d' := by
  have hM := avoid_not_mem (LftClean.receiving 'M' (Or.inl rfl) hl)
  have hY := avoid_not_mem (LftClean.receiving 'Y' (Or.inr rfl) hl)
  rcases hm with ⟨j,mu,gamma,hg,rfl,hd⟩ | ⟨j,mu,p,en,hen,rfl,hd⟩
  · exact (hM (tdm_station_M j mu gamma hg)).elim
  · exact (tdm_route_hit j mu p _ (R5StarTdnRouteOrient.inLab_shallow en hen)).elim
      (fun h => (hM h).elim) (fun h => (hY h).elim)

private def RecvML (L : String) (d : Direction 3) : Prop :=
  RecvTdm L d ∨ R5StarLftCopyGrammar.RecvLft L d
private theorem recvML_fun : Functional RecvML := by
  intro L d d' h h'
  rcases h with hm | hl <;> rcases h' with hm' | hl'
  · exact recvTdm_functional L d d' hm hm'
  · exact tdm_lft_agree hm hl'
  · exact (tdm_lft_agree hm' hl).symm
  · exact R5StarLftCopyGrammar.recvLft_functional L d d' hl hl'
private theorem recvML_safe : Safe RecvML := by
  intro L d h
  exact h.elim (recvTdm_safe L d) (R5StarLftCopyGrammar.recvLft_safe L d)

/-- Contact between an original TDM tile and an arbitrary original LIFT1/COPY tile. -/
theorem tdm_lft_framed (T U : PhysicalTile 3 String)
    (hT : T ∈ TdmStructuralPassFamily.componentFamily.stock)
    (hU : U ∈ LiftCopyR5Family.lftFamily.stock) :
    ∃ i i', (T i).isSome = true ∧ (U i').isSome = true ∧
      ∀ (f f' : Fin 4) (e : Direction 3) (L : String),
        FrozenFrames.tile f T e = some L → FrozenFrames.tile f' U e.opposite = some L →
        e ≠ R5StarTrvStationOrient.rot f i →
        f = f' ∧ e.opposite = R5StarTrvStationOrient.rot f' i' := by
  obtain ⟨i,hi,hsi⟩ := R5StarTdmComponentOrient.tdm_oriented T hT
  obtain ⟨i',hi',hsi'⟩ := R5StarLftCopyGrammar.lftFamily_oriented U hU
  refine ⟨i,i',hsi,hsi',?_⟩
  intro f f' e L h1 h2 he
  exact R5StarFOrientCore.framed recvML_fun recvML_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inl h) hi)
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) hi') f f' e L h1 h2 he

private def RecvMP (L : String) (d : Direction 3) : Prop :=
  RecvTdm L d ∨ R5StarTrvLabelDir.RecvDir L d

private theorem recvMP_fun : Functional RecvMP := by
  intro L d d' h h'
  rcases h with hm | hp <;> rcases h' with hm' | hp'
  · exact recvTdm_functional L d d' hm hm'
  · exact tdm_trv_agree hm hp'
  · exact (tdm_trv_agree hm' hp).symm
  · exact R5StarTrvLabelDir.recvDir_functional hp hp'

private theorem recvMP_safe : Safe RecvMP := by
  intro L d h
  exact h.elim (recvTdm_safe L d) (fun h => R5StarTrvComponentOrient.recvDir_fs h)

/-- Actual TDM/TRAVEL stock contact, including genuine shared launches. -/
theorem tdm_trv_framed (T U : PhysicalTile 3 String)
    (hT : T ∈ TdmStructuralPassFamily.componentFamily.stock)
    (hU : U ∈ TravelTrvR5Family.trvFamily.stock) :
    ∃ i i', (T i).isSome = true ∧ (U i').isSome = true ∧
      ∀ (f f' : Fin 4) (e : Direction 3) (L : String),
        FrozenFrames.tile f T e = some L → FrozenFrames.tile f' U e.opposite = some L →
        e ≠ R5StarTrvStationOrient.rot f i →
        f = f' ∧ e.opposite = R5StarTrvStationOrient.rot f' i' := by
  obtain ⟨i,hi,hsi⟩ := R5StarTdmComponentOrient.tdm_oriented T hT
  obtain ⟨i',hi',hsi'⟩ := R5StarTrvComponentOrient.trv_oriented U hU
  refine ⟨i,i',hsi,hsi',?_⟩
  intro f f' e L h1 h2 he
  exact R5StarFOrientCore.framed recvMP_fun recvMP_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inl h) hi)
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) hi') f f' e L h1 h2 he

private def RecvMN (L : String) (d : Direction 3) : Prop := RecvTdm L d ∨ RecvTdn L d

private theorem recvMN_fun : Functional RecvMN := by
  intro L d d' h h'
  rcases h with hm | hn <;> rcases h' with hm' | hn'
  · exact recvTdm_functional L d d' hm hm'
  · exact tdm_tdn_agree hm hn'
  · exact (tdm_tdn_agree hm' hn).symm
  · exact recvTdn_functional L d d' hn hn'

private theorem recvMN_safe : Safe RecvMN := by
  intro L d h
  exact h.elim (recvTdm_safe L d) (recvTdn_safe L d)

/-- Actual mixed original TDM/TDN tiles have compatible frames and inputs. -/
theorem tdm_tdn_framed (T U : PhysicalTile 3 String)
    (hT : T ∈ TdmStructuralPassFamily.componentFamily.stock)
    (hU : U ∈ FamilyF0TdnStructural.componentFamily.stock) :
    ∃ i i', (T i).isSome = true ∧ (U i').isSome = true ∧
      ∀ (f f' : Fin 4) (e : Direction 3) (L : String),
        FrozenFrames.tile f T e = some L → FrozenFrames.tile f' U e.opposite = some L →
        e ≠ R5StarTrvStationOrient.rot f i →
        f = f' ∧ e.opposite = R5StarTrvStationOrient.rot f' i' := by
  obtain ⟨i,hi,hsi⟩ := R5StarTdmComponentOrient.tdm_oriented T hT
  obtain ⟨i',hi',hsi'⟩ := R5StarTdnComponentOrient.tdn_oriented U hU
  refine ⟨i,i',hsi,hsi',?_⟩
  intro f f' e L h1 h2 he
  exact R5StarFOrientCore.framed recvMN_fun recvMN_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inl h) hi)
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) hi') f f' e L h1 h2 he

end Tile.Section4.Round3.R5StarTdmCrossOrient

#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdn_no_tilde
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdn_no_tilde
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_has_tilde
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_has_tilde
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_tdn_agree
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_tdn_agree
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.trv_tdm_launch
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.trv_tdm_launch
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.trv_delay_launch
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.trv_delay_launch
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_tdn_framed
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_tdn_framed

#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_trv_agree
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_trv_agree

#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_trv_framed
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_trv_framed

#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_lft_agree
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_lft_agree
#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_lft_framed
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_lft_framed

#check @Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_route_hit
#print axioms Tile.Section4.Round3.R5StarTdmCrossOrient.tdm_route_hit
