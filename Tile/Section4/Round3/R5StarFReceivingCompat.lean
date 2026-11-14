/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLft1ComponentOrient
import Tile.Section4.Round3.R5StarTdnComponentOrient

/-!
# Receiving compatibility of original TRAVEL, LIFT1 and TDN

Adapted from the source-grounded the source analysis answer at
24dcb64bbd4c0217e4593032359b7e1b9c4514d8. All original raw receiving
relations remain unchanged, including arbitrary shallow LIFT1 indices,
the genuine shared reset spellings and all receiver-owned launches.
Helper hypotheses are discharged internally; the final consumer uses
the literal union of the three original source stocks. COPY and whole-U*
compatibility are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.R5Lift1J (LL)
open Tile.Section4.U4.TdnStructuralCore (Pass)

theorem lft_name_hasL (s : LiftLft1R5Control.State) :
    'L' ∈ (LiftLft1R5Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := R5SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : LiftLft1R5Spelling.NorthPort) :
    'L' ∈ (LiftLft1R5Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [LiftLft1R5Spelling.northPortSpell, LiftLft1R5Spelling.northBase,
      LiftLft1R5Spelling.transitionTuple, LiftLft1R5Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : R5Lift1J.Parity) (s : LiftLft1R5Control.State)
    (g : LiftLft1R5Spelling.GuidePort) :
    'L' ∈ (LiftLft1R5Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [LiftLft1R5Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (LiftLft1R5Shear.shearLabel x n).toList := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : R5Lift1J.GLab)
    (hγ : R5SpellFaithful2.CanonB γ = true) :
    'L' ∈ (R5Lift1J.spellG γ).toList ∨
      (R5Lift1J.dirG γ = ym ∧ ∃ p s,
        R5Lift1J.spellG γ = LiftLft1R5Spelling.resetStartSpell p s) := by
  rcases R5StarLft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : LiftLft1R5Route.RouteKey) :
    'L' ∈ (LiftLft1R5Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : LiftLft1R5Route.RouteKey) (base : String) :
    'L' ∈ (LiftLft1R5Route.keyed k base).toList := by
  dsimp only [LiftLft1R5Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : R5Lift1J.Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (hl : R5SpellFaithful.NotShear l) :
    'L' ∈ (R5Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (LiftLft1R5Route.resetStart p k).toList
    dsimp only [LiftLft1R5Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (LiftLft1R5Route.nextLaunch p k).toList
    dsimp only [LiftLft1R5Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : R5Lift1J.Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (hl : R5SpellFaithful.Shallow l) :
    'L' ∈ (R5Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl
end Tile.Section4.Round3.R5StarFReceivingCompat

namespace Tile.Section4.Round3.R5StarFReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.R5Lift1J (LL)
open Tile.Section4.U4.TdnStructuralCore (Pass)

def AvoidsLV (s : String) : Prop :=
  'L' ∉ s.toList ∧ 'V' ∉ s.toList

instance (s : String) : Decidable (AvoidsLV s) := by
  unfold AvoidsLV
  infer_instance

theorem avoidsLV_append (s t : String) :
    AvoidsLV (s ++ t) ↔ AvoidsLV s ∧ AvoidsLV t := by
  simp only [AvoidsLV, String.toList_append, List.mem_append, not_or]
  constructor
  · rintro ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩
    exact ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
  · rintro ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
    exact ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩

theorem nat_avoidsLV (n : Nat) : AvoidsLV (toString n) := by
  constructor
  · intro h
    have hh := R5SpellFaithful.digits_isDigit n 'L' (by simpa using h)
    simp at hh
  · intro h
    have hh := R5SpellFaithful.digits_isDigit n 'V' (by simpa using h)
    simp at hh

theorem tdn_par_avoids (p : Bool) : AvoidsLV (TdnStructuralCore.parityName p) := by
  cases p <;> decide

theorem tdn_bit_avoids (b : Bool) : AvoidsLV (TdnStructuralCore.bitName b) := by
  cases b <;> decide

theorem tdn_pass_avoids (j : Pass) : AvoidsLV (TdnStructuralCore.passName j) := by
  dsimp only [TdnStructuralCore.passName]
  simp only [avoidsLV_append, nat_avoidsLV, and_true]
  decide

theorem tdn_state_avoids (j : Pass) (p : Bool) :
    AvoidsLV (TdnStructuralCore.stateName j p) := by
  dsimp only [TdnStructuralCore.stateName]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_pass_avoids, true_and, and_true]
  decide

theorem tdn_key_avoids (j : Pass) : AvoidsLV (TdnStructuralCore.keyName j) := by
  dsimp only [TdnStructuralCore.keyName]
  split
  · simp only [avoidsLV_append, nat_avoidsLV, and_true]
    decide
  · decide

theorem store_edge_avoids (e : LiftLft1R5Spelling.StoreEdge) :
    AvoidsLV (LiftLft1R5Spelling.storeEdgeSpell e) := by
  cases e <;> decide

theorem inout_avoids (b : Bool) :
    AvoidsLV (if b then "out" else "in") := by
  cases b <;> decide

theorem first_middle_avoids (b : Bool) :
    AvoidsLV (if b then "first" else "middle") := by
  cases b <;> decide

theorem tdn_lo_avoids (j : Pass) (p : Bool) (n : Nat) :
    AvoidsLV (TdnStructuralCore.lo j p n) := by
  dsimp only [TdnStructuralCore.lo, TdnStructuralCore.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_state_avoids, nat_avoidsLV,
    true_and, and_true]
  decide

theorem tdn_q6_avoids (p : Bool) : AvoidsLV (TdnStructuralCore.q6serLaunch p) := by
  dsimp only [TdnStructuralCore.q6serLaunch, TdnStructuralCore.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, true_and, and_true]
  decide

theorem tdn_next_avoids (j : Pass) (p : Bool) :
    AvoidsLV (TdnStructuralCore.nextLaunch j p) := by
  dsimp only [TdnStructuralCore.nextLaunch]
  split
  · exact tdn_lo_avoids _ _ _
  · exact tdn_q6_avoids _

theorem tdn_base_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (R5TdnStructJ.spellBase j p b l) := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [R5TdnStructJ.spellBase, TdnStructuralCore.lo, TdnStructuralCore.northBase,
      TdnStructuralCore.guideIn, TdnStructuralCore.guideEdge, TdnStructuralCore.guideFork,
      TdnStructuralCore.resetStart, TdnStructuralStation.localLab,
      TdnStructuralStation.transitionLab, TdnStructuralStation.transitionFields,
      TdnStructuralStation.bridgeLab, TdnStructuralStation.sa,
      TdnStructuralStation.baseLab, TdnStructuralStation.rawLab]) <;>
    (try simp only [List.cons_append, List.nil_append,
      R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      R5SpellFaithful3.intercalate5, R5SpellFaithful3.intercalate6,
      R5SpellFaithful3.intercalate7, avoidsLV_append,
      tdn_par_avoids, tdn_state_avoids, tdn_pass_avoids, tdn_key_avoids,
      tdn_bit_avoids, nat_avoidsLV, store_edge_avoids, inout_avoids,
      true_and, and_true]) <;>
    decide

theorem tdn_spellN_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (R5TdnStructJ.spellN j p b l) := by
  induction l with
  | shear l n ih =>
    dsimp only [R5TdnStructJ.spellN, TdnStructuralCore.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ => exact tdn_base_avoids j p b _

theorem tdn_spellT_avoids (j : Pass) (p : Bool) (l : R5Lift1RouteJ.LR) :
    AvoidsLV (R5TdnRouteJ.spellT j p l) := by
  induction l with
  | shear l n ih =>
    dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | launch => exact tdn_next_avoids j p
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ =>
    dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.resetStart,
      TdnStructuralRoute.tailEdge, TdnStructuralRoute.tailFork,
      TdnStructuralRoute.lowerStart, TdnStructuralRoute.lowerEdge,
      TdnStructuralRoute.westIn, TdnStructuralRoute.westEdge,
      TdnStructuralRoute.westArrive, TdnStructuralRoute.upperStart,
      TdnStructuralRoute.headEdge, TdnStructuralRoute.routeLabel,
      TdnStructuralRoute.keyed]
    try simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4,
      avoidsLV_append, tdn_par_avoids, tdn_key_avoids, nat_avoidsLV,
      first_middle_avoids, true_and, and_true]
    decide

theorem recvTdn_avoids {L : String} {d : Direction 3}
    (h : R5StarTdnComponentOrient.RecvTdn L d) : AvoidsLV L := by
  rcases h with ⟨γ, hγ, rfl, hd⟩ | ⟨j, p, en, hen, rfl, hd⟩
  · cases γ <;> exact tdn_spellN_avoids _ _ _ _
  · exact tdn_spellT_avoids _ _ _

theorem tdn_reset_head {L : String} {d : Direction 3}
    (h : R5StarTdnComponentOrient.RecvTdn L d)
    (hhead : ∃ rest, L.toList = "c43-r1-reset-start[".toList ++ rest) :
    d = ym := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨j, p, en, hen, rfl, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hc : R5SpellFaithful3.codeG γ = 18 :=
      R5StarTdnComponentOrient.code_of_head (k := 18) (by decide) hr
    have hs : R5SpellFaithful3.NSN γ = true :=
      R5StarTdnComponentOrient.nsn_of_code hγ (by omega)
    have hsh : R5SpellFaithful3.Shp 18 γ :=
      hc ▸ R5SpellFaithful3.shp_of_code γ hγ hs
    obtain ⟨j, p, rfl⟩ := hsh
    rfl
  · obtain ⟨rest, hr⟩ := hhead
    have hs := R5StarTdnRouteOrient.inLab_shallow en hen
    obtain ⟨r, hr0⟩ := R5SpellFaithful2.spellT_tag j p (R5TdnRouteJ.inLabR en) hs
    have hc : R5SpellFaithful2.codeT (R5TdnRouteJ.inLabR en) = 0 :=
      R5SpellFaithful2.sep_of_pairwise R5SpellFaithful2.tagsT_pairwise
        (R5SpellFaithful2.codeT_lt hs) (j := 0) (by decide) (hr0.symm.trans hr)
    have hl : R5TdnRouteJ.inLabR en = .resetStart := by
      cases hli : R5TdnRouteJ.inLabR en <;>
        simp only [hli, R5SpellFaithful2.codeT] at hc <;>
        first | rfl | omega
    exact R5StarTdnComponentOrient.rst_ind en hen hl

theorem lft_tdn_compatible {L : String} {d d' : Direction 3}
    (hl : R5StarLft1LabelDir.RecvL L d)
    (hn : R5StarTdnComponentOrient.RecvTdn L d') : d = d' := by
  have hav := (recvTdn_avoids hn).1
  rcases hl with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, l, hsh, rfl, rfl⟩
  · rcases lft_station_marker γ hγ with hL | ⟨hd, p, s, hreset⟩
    · exact (hav hL).elim
    · have hn' : d' = ym := tdn_reset_head hn (by
        rw [hreset]
        refine ⟨(LiftLft1R5Spelling.paritySpell p).toList ++ ",".toList ++
          (LiftLft1R5Spelling.resetTokenSpell s).toList ++ "]".toList, ?_⟩
        dsimp only [LiftLft1R5Spelling.resetStartSpell]
        simp only [String.toList_append, List.append_assoc])
      exact hd.trans hn'.symm
  · exact (hav (lft_route_hasL p k l hsh)).elim
end Tile.Section4.Round3.R5StarFReceivingCompat

namespace Tile.Section4.Round3.R5StarFReceivingCompat
open Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarTrvLabelDir (Char7 char7_eq)
open R5StarTrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := R5SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_digits_noL (n : Nat) : 'L' ∉ Nat.toDigits 10 n := by
  intro h
  have hd := R5SpellFaithful.digits_isDigit n 'L' h
  simp at hd

theorem trv_parity_noL (p : DelayStructuralControl.Parity) :
    'L' ∉ (TravelTrvR5Spelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_bit_noL (b : Bool) :
    'L' ∉ (TravelTrvR5Spelling.bitSpell b).toList := by
  cases b <;> decide

theorem trv_inout_noL (b : Bool) :
    'L' ∉ (if b then ("out" : String) else "in").toList := by
  cases b <;> decide

theorem trv_store_noL (e : TravelTrvR5Spelling.StoreEdge) :
    'L' ∉ (TravelTrvR5Spelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem trv_key_noL (k : TravelTrvR5Key.Key) :
    'L' ∉ (TravelTrvR5Key.keyName k).toList := by
  cases k <;> decide

theorem trv_name_noL (s : TravelTrvR5Control.State) :
    'L' ∉ (TravelTrvR5Control.sourceStateName s).toList := by
  unfold TravelTrvR5Control.sourceStateName
  rcases TravelTrvR5Control.stateName s with n | μ | k
  · simp [TravelTrvR5Control.renderStateName, String.toList_append,
      trv_nat_noL, trv_digits_noL]
  · cases μ <;> decide
  · cases k with
    | live k =>
      simp [TravelTrvR5Control.renderStateName, TravelTrvR5Control.renderFinalKey,
        String.toList_append, trv_key_noL]
    | dormantBad => decide


private def NoL (s : String) : Prop := 'L' ∉ s.toList
private theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h
private theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht
private theorem noL_ite (P : Prop) [Decidable P] {s t : String} (hs : NoL s) (ht : NoL t) :
    NoL (if P then s else t) := by split <;> assumption
private theorem noL_name (s : TravelTrvR5Control.State) :
    NoL (TravelTrvR5Control.sourceStateName s) := trv_name_noL s
private theorem noL_parity (p : DelayStructuralControl.Parity) :
    NoL (TravelTrvR5Spelling.paritySpell p) := trv_parity_noL p
private theorem noL_bit (b : Bool) : NoL (TravelTrvR5Spelling.bitSpell b) := trv_bit_noL b
private theorem noL_store (e : TravelTrvR5Spelling.StoreEdge) :
    NoL (TravelTrvR5Spelling.storeEdgeSpell e) := trv_store_noL e
private theorem noL_nat (n : Nat) : NoL (toString n) := trv_nat_noL n
private theorem noL_key (k : TravelTrvR5Key.Key) : NoL (TravelTrvR5Key.keyName k) := trv_key_noL k
attribute [local irreducible] NoL

elab "source_noL_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then `(tactic| apply noL_append)
    else if s.isAppOf ``ToString.toString then `(tactic| exact noL_nat _)
    else if s.isAppOf ``ite then `(tactic| apply noL_ite)
    else if s.isAppOf ``TravelTrvR5Control.sourceStateName then `(tactic| exact noL_name _)
    else if s.isAppOf ``TravelTrvR5Spelling.paritySpell then `(tactic| exact noL_parity _)
    else if s.isAppOf ``TravelTrvR5Spelling.bitSpell then `(tactic| exact noL_bit _)
    else if s.isAppOf ``TravelTrvR5Spelling.storeEdgeSpell then `(tactic| exact noL_store _)
    else if s.isAppOf ``TravelTrvR5Key.keyName then `(tactic| exact noL_key _)
    else if s.hasFVar || s.hasMVar then throwError "source_noL_step: symbolic source field {s}"
    else `(tactic| simp [NoL])
  Lean.Elab.Tactic.evalTactic tac
macro "source_noL_tac" : tactic => `(tactic| repeat' source_noL_step)

private theorem noL_scoped (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) :
    NoL (TravelTrvR5Spelling.sourceStateName p s) := by
  dsimp only [TravelTrvR5Spelling.sourceStateName]
  source_noL_tac
private theorem noL_tuple (tr : TravelTrvR5Spelling.Transition) :
    NoL (TravelTrvR5Spelling.transitionTuple tr) := by
  dsimp only [TravelTrvR5Spelling.transitionTuple, TravelTrvR5Spelling.sourceStateName]
  source_noL_tac

elab "source_noL_field" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``TravelTrvR5Spelling.sourceStateName then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact noL_scoped _ _))
  else if s.isAppOf ``TravelTrvR5Spelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact noL_tuple _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| source_noL_step))
macro "source_noL_fields" : tactic => `(tactic| repeat' source_noL_field)

private theorem noL_northBase (s : String) (hs : NoL s) :
    NoL (TravelTrvR5Spelling.northBase s) := by
  dsimp only [TravelTrvR5Spelling.northBase]
  repeat' first | exact hs | source_noL_field

theorem trv_north_noL (g : TravelTrvR5Spelling.NorthPort) :
    'L' ∉ (TravelTrvR5Spelling.northPortSpell g).toList := by
  apply noL_not_mem
  cases g
  case bridge tr n out =>
    dsimp only [TravelTrvR5Spelling.northPortSpell]
    source_noL_fields
  all_goals
    dsimp only [TravelTrvR5Spelling.northPortSpell]
    apply noL_northBase
    source_noL_fields

theorem trv_guide_noL (p : DelayStructuralControl.Parity)
    (s : TravelTrvR5Control.State) (g : TravelTrvR5Spelling.GuidePort) :
    'L' ∉ (TravelTrvR5Spelling.guidePortSpell p s g).toList := by
  apply noL_not_mem
  cases g <;> dsimp only [TravelTrvR5Spelling.guidePortSpell] <;> source_noL_fields

theorem trv_resetToken_noL (s : TravelTrvR5Control.State) :
    'L' ∉ (TravelTrvR5Spelling.resetTokenSpell s).toList := by
  unfold TravelTrvR5Spelling.resetTokenSpell
  cases h : TravelTrvR5Control.finalKey s with
  | none => simp [String.toList_append, trv_name_noL]
  | some k =>
    cases k with
    | live k => exact trv_key_noL k
    | dormantBad => change 'L' ∉ ("dormant-bad" : String).toList; decide

theorem trv_reset_noL (p : DelayStructuralControl.Parity)
    (s : TravelTrvR5Control.State) :
    'L' ∉ (TravelTrvR5Spelling.resetStartSpell p s).toList := by
  have hs : NoL (TravelTrvR5Spelling.resetTokenSpell s) := by
    unfold NoL
    exact trv_resetToken_noL s
  apply noL_not_mem
  dsimp only [TravelTrvR5Spelling.resetStartSpell]
  repeat' first | exact hs | source_noL_field

theorem trv_station_noL (γ : R5TravelJ.GLab)
    (hγ : R5SpellFaithful2.CanonT γ = true) :
    'L' ∉ (R5TravelJ.spellG γ).toList := by
  rcases R5StarTrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨_, p, s, hg⟩ <;> rw [hg]
  · exact trv_north_noL g
  · exact trv_guide_noL p s g
  · exact trv_reset_noL p s

theorem trv_routeReset_noL (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) :
    'L' ∉ (TravelTrvR5Route.resetStart p k).toList := by
  apply noL_not_mem
  dsimp only [TravelTrvR5Route.resetStart]
  source_noL_fields

theorem trv_port_noL (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) (pi : FamilySelectKeyedRouteStructural.Port)
    (hp : pi ≠ .launch) : 'L' ∉ (R5TravelJ.portSpell p k pi).toList := by
  apply noL_not_mem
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
    source_noL_fields

theorem trv_tdnLaunch_noL (p : DelayStructuralControl.Parity) (n : Nat) :
    'L' ∉ (TravelTrvR5Route.tdnLaunch p n).toList := by
  apply noL_not_mem
  dsimp only [TravelTrvR5Route.tdnLaunch]
  source_noL_fields

/- DELAY's original initial name contains L. Its original suffix is
excluded here only because an EndsBr fact has already been derived. -/
theorem trv_launch_Br_noL (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) (h : EndsBr (TravelTrvR5Route.nextLaunch p k)) :
    'L' ∉ (TravelTrvR5Route.nextLaunch p k).toList := by
  cases k with
  | contD => exact trv_north_noL (.lo p.flip (TravelTrvR5Control.initial .D) 3)
  | contT => exact trv_north_noL (.lo p.flip (TravelTrvR5Control.initial .T) 3)
  | nextD => exact trv_north_noL (.lo p.flip (TravelTrvR5Control.initial .D) 3)
  | nextT => exact trv_north_noL (.lo p.flip (TravelTrvR5Control.initial .T) 3)
  | delayD => exact (R5StarTrvLabelDir.not_endsBr_notBr h
      (R5StarTrvLabelDir.delayLaunch_notBr p.flip .D)).elim
  | delayT => exact (R5StarTrvLabelDir.not_endsBr_notBr h
      (R5StarTrvLabelDir.delayLaunch_notBr p.flip .T)).elim
  | tdmD => exact (R5StarTrvLabelDir.not_endsBr_notBr h
      (R5StarTrvLabelDir.tdmLaunch_notBr p.flip .D)).elim
  | tdmT => exact (R5StarTrvLabelDir.not_endsBr_notBr h
      (R5StarTrvLabelDir.tdmLaunch_notBr p.flip .T)).elim
  | tdn0 => exact trv_tdnLaunch_noL p.flip 1
  | tdn1 => exact trv_tdnLaunch_noL p.flip 4
  | tdn3 => exact trv_tdnLaunch_noL p.flip 10

theorem trv_station_r (γ : R5TravelJ.GLab)
    (hγ : R5SpellFaithful2.CanonT γ = true)
    (hr : Char7 'r' (R5TravelJ.spellG γ)) : R5TravelJ.dirG γ = ym := by
  rcases R5StarTrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩
  · rw [hg] at hr
    exact absurd (char7_eq (R5StarTrvLabelDir.northPort_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases R5StarTrvLabelDir.guidePort_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd

theorem lft_station_r (γ : R5Lift1J.GLab)
    (hγ : R5SpellFaithful2.CanonB γ = true)
    (hr : Char7 'r' (R5Lift1J.spellG γ)) : R5Lift1J.dirG γ = ym := by
  rcases R5StarLft1LabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩ | ⟨g, n, hg⟩
  · rw [hg] at hr
    exact absurd (char7_eq (R5StarLft1LabelDir.north_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases R5StarLft1LabelDir.guide_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd
  · rw [hg] at hr
    exact absurd (char7_eq (R5StarLft1LabelDir.shear_c7 _ n) hr) (by decide)

/-- The north class of any raw LIFT route label is exactly launch. -/
theorem lft_route_north_launch (p : DelayStructuralControl.Parity)
    (k : LiftLft1R5Route.RouteKey) (l : R5Lift1RouteJ.LR)
    (hn : Char7 'n' (R5Lift1RouteJ.spellR p k l)) : l = .launch := by
  cases l with
  | launch => rfl
  | shear l n =>
    exact absurd (char7_eq (R5StarLft1LabelDir.shear_c7 (R5Lift1RouteJ.spellR p k l) n) hn)
      (by decide)
  | _ =>
    obtain ⟨rest, hn⟩ := hn
    dsimp only [R5Lift1RouteJ.spellR, R5Lift1RouteJ.spellWR,
      R5Lift1RouteJ.baseR, LiftLft1R5Route.resetStart,
      LiftLft1R5Route.tailEdge, LiftLft1R5Route.tailFork,
      LiftLft1R5Route.lowerStart, LiftLft1R5Route.lowerEdge,
      LiftLft1R5Route.westIn, LiftLft1R5Route.westEdge,
      LiftLft1R5Route.westArrive, LiftLft1R5Route.upperStart,
      LiftLft1R5Route.headEdge, LiftLft1R5Route.routeLabel,
      LiftLft1R5Route.keyed] at hn
    simp at hn

theorem lft_launch_dir (p : DelayStructuralControl.Parity)
    (k : LiftLft1R5Route.RouteKey) :
    R5Lift1RouteJ.dirR (p, k, .launch) = zm := by
  simpa [R5Lift1RouteJ.tagR, R5Lift1RouteJ.inLabR,
    R5Lift1RouteJ.luE, R5Lift1RouteJ.luTileR] using
    (R5Lift1RouteJ.recvR_in p k R5Lift1RouteJ.luE R5Lift1RouteJ.luE_mem).2

theorem trv_port_lft_station_ne (p : DelayStructuralControl.Parity)
    (k : TravelTrvR5Key.Key) (π : FamilySelectKeyedRouteStructural.Port)
    (γ : R5Lift1J.GLab) (hγ : R5SpellFaithful2.CanonB γ = true) :
    R5TravelJ.portSpell p k π ≠ R5Lift1J.spellG γ := by
  intro he
  have hb : EndsBr (R5TravelJ.portSpell p k π) := by
    rw [he]
    exact R5StarLft1LabelDir.station_endsBr γ hγ
  by_cases hπ : π = .launch
  · subst π
    change TravelTrvR5Route.nextLaunch p k = R5Lift1J.spellG γ at he
    have hnL : 'L' ∉ (R5Lift1J.spellG γ).toList := by
      rw [← he]
      exact trv_launch_Br_noL p k hb
    rcases lft_station_marker γ hγ with hL | ⟨_, q, s, hs⟩
    · exact hnL hL
    · have hr := R5StarLft1LabelDir.reset_c7 q s
      rw [← hs, ← he] at hr
      exact absurd (char7_eq (R5StarTrvLabelDir.launch_c7 p k) hr) (by decide)
  · exact R5StarTrvLabelDir.not_endsBr_notBr hb
      (R5StarTrvLabelDir.port_notBr p k π hπ)

theorem trv_lft_compatible {L : String} {d d' : Direction 3}
    (ht : R5StarTrvLabelDir.RecvDir L d)
    (hl : R5StarLft1LabelDir.RecvL L d') : d = d' := by
  rcases ht with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;>
  rcases hl with ⟨γ', hγ', he, rfl⟩ | ⟨q, c, l, hsh, he, rfl⟩
  · rcases lft_station_marker γ' hγ' with hL | ⟨hd, p', s, hs⟩
    · exact (trv_station_noL γ hγ (he ▸ hL)).elim
    · have hr := R5StarLft1LabelDir.reset_c7 p' s
      rw [← hs, he] at hr
      exact (trv_station_r γ hγ hr).trans hd.symm
  · exact (trv_station_noL γ hγ (he ▸ lft_route_hasL q c l hsh)).elim
  · exact (trv_port_lft_station_ne p k π γ' hγ' he.symm).elim
  · by_cases hπ : π = .launch
    · subst π
      have hn : Char7 'n' (R5Lift1RouteJ.spellR q c l) := by
        rw [he]
        exact R5StarTrvLabelDir.launch_c7 p k
      have hll := lft_route_north_launch q c l hn
      subst l
      exact (lft_launch_dir q c).symm
    · exact (trv_port_noL p k π hπ (he ▸ lft_route_hasL q c l hsh)).elim
  · have hr : Char7 'r' (R5Lift1J.spellG γ') := by
      rw [he]
      exact R5StarTrvLabelDir.rst_c7 p k
    exact (lft_station_r γ' hγ' hr).symm
  · exact (trv_routeReset_noL p k (he ▸ lft_route_hasL q c l hsh)).elim

end Tile.Section4.Round3.R5StarFReceivingCompat

namespace Tile.Section4.Round3.R5StarFReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarTrvLabelDir
  (Char7 launch_c7 port_keyed delayLaunch_notBr tdmLaunch_notBr)
open Tile.Section4.Round3.R5StarTrvStationOrient
  (EndsBr endsBr_append endsBr_brbr)
open Tile.Section4.Round3.R5StarTdnComponentOrient (RecvTdn recvTdn_functional)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port)
open Tile.Section4.Round3.R5OutBtermLiftJ (inDir)

theorem trv_name_hasV (s : TravelTrvR5Control.State) :
    'V' ∈ (TravelTrvR5Control.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := R5SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : R5TravelJ.Parity)
    (s : TravelTrvR5Control.State) :
    'V' ∈ (TravelTrvR5Spelling.sourceStateName p s).toList := by
  dsimp only [TravelTrvR5Spelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : TravelTrvR5Spelling.Transition) :
    'V' ∈ (TravelTrvR5Spelling.transitionTuple tr).toList := by
  dsimp only [TravelTrvR5Spelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : TravelTrvR5Spelling.NorthPort) :
    'V' ∈ (TravelTrvR5Spelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [TravelTrvR5Spelling.northPortSpell,
      TravelTrvR5Spelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : R5TravelJ.Parity)
    (s : TravelTrvR5Control.State) (g : TravelTrvR5Spelling.GuidePort) :
    'V' ∈ (TravelTrvR5Spelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [TravelTrvR5Spelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

theorem trv_key_hasV (k : TravelTrvR5Key.Key) :
    'V' ∈ (TravelTrvR5Key.keyName k).toList := by
  obtain ⟨r, hr⟩ := R5SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : TravelTrvR5Key.Key) (base : String) :
    'V' ∈ (TravelTrvR5Route.keyed k base).toList := by
  dsimp only [TravelTrvR5Route.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

theorem trv_reset_head (p : R5TravelJ.Parity)
    (s : TravelTrvR5Control.State) :
    ∃ rest, (TravelTrvR5Spelling.resetStartSpell p s).toList =
      "c43-r1-reset-start[".toList ++ rest := by
  dsimp only [TravelTrvR5Spelling.resetStartSpell]
  simp only [String.toList_append, List.append_assoc]
  exact ⟨_, rfl⟩

/-- This includes all raw route constructors; only launch has the north head. -/
theorem tdn_route_north_is_launch (j : TdnStructuralCore.Pass) (p : Bool)
    (l : R5Lift1RouteJ.LR)
    (h : Char7 'n' (R5TdnRouteJ.spellT j p l)) : l = .launch := by
  cases l <;> first
  | rfl
  | (
    obtain ⟨rest, h⟩ := h
    dsimp only [R5TdnRouteJ.spellT,
      TdnStructuralCore.resetStart, TdnStructuralCore.shearSpelling,
      TdnStructuralRoute.tailEdge, TdnStructuralRoute.tailFork,
      TdnStructuralRoute.lowerStart, TdnStructuralRoute.lowerEdge,
      TdnStructuralRoute.westIn, TdnStructuralRoute.westEdge,
      TdnStructuralRoute.westArrive, TdnStructuralRoute.upperStart,
      TdnStructuralRoute.headEdge, TdnStructuralRoute.routeLabel,
      TdnStructuralRoute.keyed] at h
    simp at h)

/-- Both original nextLaunch branches, including final Q6SER, end in brackets. -/
theorem tdn_nextLaunch_endsBr (j : TdnStructuralCore.Pass) (p : Bool) :
    EndsBr (TdnStructuralCore.nextLaunch j p) := by
  unfold TdnStructuralCore.nextLaunch
  split
  · dsimp only [TdnStructuralCore.lo, TdnStructuralCore.northBase]
    apply endsBr_append
    exact endsBr_brbr
  · dsimp only [TdnStructuralCore.q6serLaunch, TdnStructuralCore.northBase]
    apply endsBr_append
    exact endsBr_brbr

theorem tdn_north_endsBr {L : String} {d : Direction 3}
    (h : RecvTdn L d) (hn : Char7 'n' L) : EndsBr L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩
  · exact R5StarTdnComponentOrient.station_endsBr γ hγ
  · have hl := tdn_route_north_is_launch j p (R5TdnRouteJ.inLabR en) hn
    rw [hl]
    exact tdn_nextLaunch_endsBr j p

theorem trv_station_tdn (γ : R5TravelJ.GLab)
    (hγ : R5SpellFaithful2.CanonT γ = true) {d : Direction 3}
    (h : RecvTdn (R5TravelJ.spellG γ) d) : R5TravelJ.dirG γ = d := by
  rcases R5StarTrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_north_hasV g)).elim
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_guide_hasV p s g)).elim
  · have hr : d = ym := tdn_reset_head h (by rw [hg]; exact trv_reset_head p s)
    exact hd.trans hr.symm

/-- Checked original source seam: key TDN0 launches pass one. -/
theorem trv_tdn0_recv (p : R5TravelJ.Parity) :
    RecvTdn (R5TravelJ.portSpell p .tdn0 .launch) zm := by
  exact Or.inl ⟨.rdr 0 (R5TdnStructJ.parB p.flip) (.lo false 3),
    rfl, (R5TdnStructJ.trv_tdn_launch_struct p).1.symm, rfl⟩

/-- Checked original source seam: key TDN1 launches pass four. -/
theorem trv_tdn1_recv (p : R5TravelJ.Parity) :
    RecvTdn (R5TravelJ.portSpell p .tdn1 .launch) zm := by
  exact Or.inl ⟨.rdr 3 (R5TdnStructJ.parB p.flip) (.lo false 3),
    rfl, (R5TdnStructJ.trv_tdn_launch_struct p).2.1.symm, rfl⟩

/-- Checked original source seam: key TDN3 launches pass ten. -/
theorem trv_tdn3_recv (p : R5TravelJ.Parity) :
    RecvTdn (R5TravelJ.portSpell p .tdn3 .launch) zm := by
  exact Or.inl ⟨.rdr 9 (R5TdnStructJ.parB p.flip) (.lo false 3),
    rfl, (R5TdnStructJ.trv_tdn_launch_struct p).2.2.symm, rfl⟩

/-- All original launches remain: TRV, DELAY, TDM, and the three TDN seams. -/
theorem trv_launch_tdn (p : R5TravelJ.Parity) (k : TravelTrvR5Key.Key)
    {d : Direction 3} (h : RecvTdn (R5TravelJ.portSpell p k .launch) d) :
    inDir .launch = d := by
  have hn : Char7 'n' (R5TravelJ.portSpell p k .launch) := launch_c7 p k
  have hb := tdn_north_endsBr h hn
  cases k with
  | contD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (TravelTrvR5Control.initial .D) 3))).elim
  | nextD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (TravelTrvR5Control.initial .D) 3))).elim
  | contT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (TravelTrvR5Control.initial .T) 3))).elim
  | nextT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (TravelTrvR5Control.initial .T) 3))).elim
  | delayD => exact (delayLaunch_notBr p.flip .D hb).elim
  | delayT => exact (delayLaunch_notBr p.flip .T hb).elim
  | tdmD => exact (tdmLaunch_notBr p.flip .D hb).elim
  | tdmT => exact (tdmLaunch_notBr p.flip .T hb).elim
  | tdn0 => exact recvTdn_functional _ zm d (trv_tdn0_recv p) h
  | tdn1 => exact recvTdn_functional _ zm d (trv_tdn1_recv p) h
  | tdn3 => exact recvTdn_functional _ zm d (trv_tdn3_recv p) h

theorem trv_tdn_compatible {L : String} {d d' : Direction 3}
    (h : R5StarTrvLabelDir.RecvDir L d) (h' : RecvTdn L d') : d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩
  · exact trv_station_tdn γ hγ h'
  · by_cases hπ : π = .launch
    · subst hπ
      exact trv_launch_tdn p k h'
    · obtain ⟨base, hb⟩ := port_keyed p k π hπ
      have hv : 'V' ∈ (R5TravelJ.portSpell p k π).toList := by
        rw [hb]
        exact trv_keyed_hasV k base
      exact ((recvTdn_avoids h').2 hv).elim
  · have hv : 'V' ∈ (TravelTrvR5Route.resetStart p k).toList := by
      dsimp only [TravelTrvR5Route.resetStart]
      simp only [String.toList_append, List.mem_append,
        trv_key_hasV, or_true, true_or]
    exact ((recvTdn_avoids h').2 hv).elim

end Tile.Section4.Round3.R5StarFReceivingCompat

-- Union and frame corollaries, after the three derived pairwise lemmas.
namespace Tile.Section4.Round3.R5StarFReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open R5StarFOrientCore (Functional Safe OrientedBy)

def Recv (L : String) (d : Direction 3) : Prop :=
  R5StarTrvLabelDir.RecvDir L d ∨
  R5StarLft1LabelDir.RecvL L d ∨
  R5StarTdnComponentOrient.RecvTdn L d

theorem functional : Functional Recv := by
  intro L d d' h h'
  rcases h with ht | hl | hn
  · rcases h' with ht' | hl' | hn'
    · exact R5StarFOrientCore.trv_functional L d d' ht ht'
    · exact trv_lft_compatible ht hl'
    · exact trv_tdn_compatible ht hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_lft_compatible ht' hl).symm
    · exact R5StarLft1ComponentOrient.recvL_fun L d d' hl hl'
    · exact lft_tdn_compatible hl hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_tdn_compatible ht' hn).symm
    · exact (lft_tdn_compatible hl' hn).symm
    · exact R5StarTdnComponentOrient.recvTdn_functional L d d' hn hn'

theorem three_functional :
    Functional (fun L d =>
      R5StarTrvLabelDir.RecvDir L d ∨
      R5StarLft1LabelDir.RecvL L d ∨
      R5StarTdnComponentOrient.RecvTdn L d) :=
  functional

theorem safe : Safe Recv := by
  rintro L d (ht | hl | hn)
  · exact R5StarFOrientCore.trv_safe L d ht
  · exact R5StarLft1ComponentOrient.recvL_safe L d hl
  · exact R5StarTdnComponentOrient.recvTdn_safe L d hn

theorem trv_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : R5StarTrvComponentOrient.Oriented T i) :
    OrientedBy Recv T i :=
  R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
    (R5StarFOrientCore.of_trv h)

theorem lft_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy R5StarLft1LabelDir.RecvL T i) :
    OrientedBy Recv T i :=
  R5StarFOrientCore.mono (fun _ _ h => Or.inr (Or.inl h)) h

theorem tdn_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy R5StarTdnComponentOrient.RecvTdn T i) :
    OrientedBy Recv T i :=
  R5StarFOrientCore.mono (fun _ _ h => Or.inr (Or.inr h)) h

theorem three_pair {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy Recv T i) (hU : OrientedBy Recv U i')
    (e : Direction 3) (L : String)
    (h1 : T e = some L) (h2 : U e.opposite = some L)
    (he : e ≠ i) : e.opposite = i' :=
  R5StarFOrientCore.pair functional hT hU e L h1 h2 he

theorem three_framed {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy Recv T i) (hU : OrientedBy Recv U i')
    (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : FrozenFrames.tile j T e = some L)
    (h2 : FrozenFrames.tile j' U e.opposite = some L)
    (he : e ≠ R5StarTrvStationOrient.rot j i) :
    j = j' ∧ e.opposite = R5StarTrvStationOrient.rot j' i' :=
  R5StarFOrientCore.framed functional safe hT hU j j' e L h1 h2 he

end Tile.Section4.Round3.R5StarFReceivingCompat



namespace Tile.Section4.Round3.R5StarFReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarFOrientCore (OrientedBy)

/-- Recover actual nonempty inputs and complete orientation from the original
source stock producers; no caller orientation or occurrence cover is assumed. -/
theorem three_stock_oriented (T : PhysicalTile 3 String)
    (hT : T ∈ (Family.union TravelTrvR5Family.trvFamily
      (Family.union LiftLft1R5Shear.lift1Family
        FamilyF0TdnStructural.componentFamily)).stock) :
    ∃ i, OrientedBy Recv T i ∧ (T i).isSome = true := by
  simp only [Family.stock_union, Finset.mem_union] at hT
  rcases hT with ht | hl | hn
  · obtain ⟨i,hi,hsi⟩ := R5StarTrvComponentOrient.trv_oriented T ht
    exact ⟨i,trv_mono hi,hsi⟩
  · obtain ⟨i,hi,hsi⟩ := R5StarLft1ComponentOrient.lift1_oriented T hl
    exact ⟨i,lft_mono hi,hsi⟩
  · obtain ⟨i,hi,hsi⟩ := R5StarTdnComponentOrient.tdn_oriented T hn
    exact ⟨i,tdn_mono hi,hsi⟩

/-- Arbitrary mixed original TRAVEL/LIFT1/TDN tiles obey the same framed
outgoing-input law, with both inputs supplied by actual source producers. -/
theorem three_stock_framed (T U : PhysicalTile 3 String)
    (hT : T ∈ (Family.union TravelTrvR5Family.trvFamily
      (Family.union LiftLft1R5Shear.lift1Family
        FamilyF0TdnStructural.componentFamily)).stock)
    (hU : U ∈ (Family.union TravelTrvR5Family.trvFamily
      (Family.union LiftLft1R5Shear.lift1Family
        FamilyF0TdnStructural.componentFamily)).stock) :
    ∃ i i', (T i).isSome = true ∧ (U i').isSome = true ∧
      ∀ (f f' : Fin 4) (e : Direction 3) (L : String),
        FrozenFrames.tile f T e = some L → FrozenFrames.tile f' U e.opposite = some L →
        e ≠ R5StarTrvStationOrient.rot f i →
        f = f' ∧ e.opposite = R5StarTrvStationOrient.rot f' i' := by
  obtain ⟨i,hi,hsi⟩ := three_stock_oriented T hT
  obtain ⟨i',hi',hsi'⟩ := three_stock_oriented U hU
  exact ⟨i,i',hsi,hsi',three_framed hi hi'⟩

end Tile.Section4.Round3.R5StarFReceivingCompat

#check @Tile.Section4.Round3.R5StarFReceivingCompat.trv_lft_compatible
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.trv_lft_compatible

#check @Tile.Section4.Round3.R5StarFReceivingCompat.lft_tdn_compatible
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.lft_tdn_compatible

#check @Tile.Section4.Round3.R5StarFReceivingCompat.trv_tdn_compatible
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.trv_tdn_compatible

#check @Tile.Section4.Round3.R5StarFReceivingCompat.three_functional
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.three_functional

#check @Tile.Section4.Round3.R5StarFReceivingCompat.safe
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.safe

#check @Tile.Section4.Round3.R5StarFReceivingCompat.three_stock_oriented
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.three_stock_oriented

#check @Tile.Section4.Round3.R5StarFReceivingCompat.three_stock_framed
#print axioms Tile.Section4.Round3.R5StarFReceivingCompat.three_stock_framed
