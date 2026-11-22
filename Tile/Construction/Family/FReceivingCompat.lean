/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.Lft1ComponentOrient
import Tile.Construction.Passes.Tdn.ComponentOrient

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

namespace Tile.Construction.Family.FReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL)
open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_name_hasL (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList ∨
      (Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym ∧ ∃ p s,
        Tile.Construction.Passes.Lift.Lift1J.spellG γ =
            Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl
end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL)
open Tile.Construction.Passes.Tdn.Core (Pass)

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
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
    simp at hh
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h)
    simp at hh

theorem tdn_par_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.parityName p) := by
  cases p <;> decide

theorem tdn_bit_avoids (b : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.bitName b) := by
  cases b <;> decide

theorem tdn_pass_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.passName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  simp only [avoidsLV_append, nat_avoidsLV, and_true]
  decide

theorem tdn_state_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.stateName j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_pass_avoids, true_and, and_true]
  decide

theorem tdn_key_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.keyName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.keyName]
  split
  · simp only [avoidsLV_append, nat_avoidsLV, and_true]
    decide
  · decide

theorem store_edge_avoids (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    AvoidsLV (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> decide

theorem inout_avoids (b : Bool) :
    AvoidsLV (if b then "out" else "in") := by
  cases b <;> decide

theorem first_middle_avoids (b : Bool) :
    AvoidsLV (if b then "first" else "middle") := by
  cases b <;> decide

theorem tdn_lo_avoids (j : Pass) (p : Bool) (n : Nat) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_state_avoids, nat_avoidsLV,
    true_and, and_true]
  decide

theorem tdn_q6_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, true_and, and_true]
  decide

theorem tdn_next_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch]
  split
  · exact tdn_lo_avoids _ _ _
  · exact tdn_q6_avoids _

theorem tdn_base_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
          Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
          Tile.Construction.Passes.Tdn.Station.transitionFields,
      Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab,
          Tile.Construction.Passes.Tdn.Station.rawLab]) <;>
    (try simp only [List.cons_append, List.nil_append,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7, avoidsLV_append,
      tdn_par_avoids, tdn_state_avoids, tdn_pass_avoids, tdn_key_avoids,
      tdn_bit_avoids, nat_avoidsLV, store_edge_avoids, inout_avoids,
      true_and, and_true]) <;>
    decide

theorem tdn_spellN_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ => exact tdn_base_avoids j p b _

theorem tdn_spellT_avoids (j : Pass) (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    AvoidsLV (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | launch => exact tdn_next_avoids j p
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      avoidsLV_append, tdn_par_avoids, tdn_key_avoids, nat_avoidsLV,
      first_middle_avoids, true_and, and_true]
    decide

theorem recvTdn_avoids {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) : AvoidsLV L := by
  rcases h with ⟨γ, hγ, rfl, hd⟩ | ⟨j, p, en, hen, rfl, hd⟩
  · cases γ <;> exact tdn_spellN_avoids _ _ _ _
  · exact tdn_spellT_avoids _ _ _

theorem tdn_reset_head {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d)
    (hhead : ∃ rest, L.toList = "c43-r1-reset-start[".toList ++ rest) :
    d = ym := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨j, p, en, hen, rfl, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hc : Tile.Construction.Probe.SpellFaithful3.codeG γ = 18 :=
      Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) hr
    have hs : Tile.Construction.Probe.SpellFaithful3.NSN γ = true :=
      Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hγ (by omega)
    have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 γ :=
      hc ▸ Tile.Construction.Probe.SpellFaithful3.shp_of_code γ hγ hs
    obtain ⟨j, p, rfl⟩ := hsh
    rfl
  · obtain ⟨rest, hr⟩ := hhead
    have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
    obtain ⟨r, hr0⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
    have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
      Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
          Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
            (hr0.symm.trans hr)
    have hl : Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
      cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
        simp only [hli, Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
        first | rfl | omega
    exact Tile.Construction.Passes.Tdn.ComponentOrient.rst_ind en hen hl

theorem lft_tdn_compatible {L : String} {d d' : Direction 3}
    (hl : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d)
    (hn : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d') : d = d' := by
  have hav := (recvTdn_avoids hn).1
  rcases hl with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, l, hsh, rfl, rfl⟩
  · rcases lft_station_marker γ hγ with hL | ⟨hd, p, s, hreset⟩
    · exact (hav hL).elim
    · have hn' : d' = ym := tdn_reset_head hn (by
        rw [hreset]
        refine ⟨(Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ ",".toList ++
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s).toList ++ "]".toList, ?_⟩
        dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
        simp only [String.toList_append, List.append_assoc])
      exact hd.trans hn'.symm
  · exact (hav (lft_route_hasL p k l hsh)).elim
end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat
open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)
open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_digits_noL (n : Nat) : 'L' ∉ Nat.toDigits 10 n := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' h
  simp at hd

theorem trv_parity_noL (p : Tile.Construction.Passes.Delay.Control.Parity) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_bit_noL (b : Bool) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList := by
  cases b <;> decide

theorem trv_store_noL (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem trv_key_noL (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  cases k <;> decide

theorem trv_name_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases Tile.Construction.Travel.TrvControl.stateName s with n | μ | k
  · simp [Tile.Construction.Travel.TrvControl.renderStateName, String.toList_append,
      trv_nat_noL, trv_digits_noL]
  · have header : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
      (.header μ)).toList := by
      cases μ <;> decide
    exact header
  · cases k with
    | live k =>
      simp [Tile.Construction.Travel.TrvControl.renderStateName,
          Tile.Construction.Travel.TrvControl.renderFinalKey,
        String.toList_append, trv_key_noL]
    | dormantBad =>
      have bad : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
          (.final .dormantBad)).toList := by
        decide
      exact bad


private def NoL (s : String) : Prop := 'L' ∉ s.toList
private theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h
private theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht
private theorem noL_ite (P : Prop) [Decidable P] {s t : String} (hs : NoL s) (ht : NoL t) :
    NoL (if P then s else t) := by split <;> assumption
private theorem noL_name (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvControl.sourceStateName s) := trv_name_noL s
private theorem noL_parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoL (Tile.Construction.Travel.TrvSpelling.paritySpell p) := trv_parity_noL p
private theorem noL_bit (b : Bool) : NoL (Tile.Construction.Travel.TrvSpelling.bitSpell b) :=
    trv_bit_noL b
private theorem noL_store (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    NoL (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := trv_store_noL e
private theorem noL_nat (n : Nat) : NoL (toString n) := trv_nat_noL n
private theorem noL_key (k : Tile.Construction.Travel.TrvKey.Key) :
    NoL (Tile.Construction.Travel.TrvKey.keyName k) := trv_key_noL k
attribute [local irreducible] NoL

elab "source_noL_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
        `(tactic| apply noL_append)
    else if s.isAppOf ``ToString.toString then `(tactic| exact noL_nat _)
    else if s.isAppOf ``ite then `(tactic| apply noL_ite)
    else if s.isAppOf ``Tile.Construction.Travel.TrvControl.sourceStateName then
            `(tactic| exact noL_name _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.paritySpell then
            `(tactic| exact noL_parity _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.bitSpell then
            `(tactic| exact noL_bit _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.storeEdgeSpell then
            `(tactic| exact noL_store _)
    else if s.isAppOf ``Tile.Construction.Travel.TrvKey.keyName then `(tactic| exact noL_key _)
    else if s.hasFVar || s.hasMVar then throwError "source_noL_step: symbolic source field {s}"
    else `(tactic| simp [NoL])
  Lean.Elab.Tactic.evalTactic tac
macro "source_noL_tac" : tactic => `(tactic| repeat' source_noL_step)

private theorem noL_scoped (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  source_noL_tac
private theorem noL_tuple (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    NoL (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple,
      Tile.Construction.Travel.TrvSpelling.sourceStateName]
  source_noL_tac

elab "source_noL_field" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.sourceStateName then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact noL_scoped _ _))
  else if s.isAppOf ``Tile.Construction.Travel.TrvSpelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact noL_tuple _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| source_noL_step))
macro "source_noL_fields" : tactic => `(tactic| repeat' source_noL_field)

private theorem noL_northBase (s : String) (hs : NoL s) :
    NoL (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  repeat' first | exact hs | source_noL_field

theorem trv_north_noL (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  apply noL_not_mem
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    source_noL_fields
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply noL_northBase
    source_noL_fields

theorem trv_guide_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  apply noL_not_mem
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> source_noL_fields

theorem trv_resetToken_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s).toList := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases h : Tile.Construction.Travel.TrvControl.finalKey s with
  | none => simp [String.toList_append, trv_name_noL]
  | some k =>
    cases k with
    | live k => exact trv_key_noL k
    | dormantBad => change 'L' ∉ ("dormant-bad" : String).toList; decide

theorem trv_reset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList := by
  have hs : NoL (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
    unfold NoL
    exact trv_resetToken_noL s
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  repeat' first | exact hs | source_noL_field

theorem trv_station_noL (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true) :
    'L' ∉ (Tile.Construction.Travel.J.spellG γ).toList := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨_, p, s, hg⟩ <;> rw [hg]
  · exact trv_north_noL g
  · exact trv_guide_noL p s g
  · exact trv_reset_noL p s

theorem trv_routeReset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  source_noL_fields

theorem trv_port_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : 'L' ∉ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  apply noL_not_mem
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
    source_noL_fields

theorem trv_tdnLaunch_noL (p : Tile.Construction.Passes.Delay.Control.Parity) (n : Nat) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.tdnLaunch p n).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
  source_noL_fields

/- DELAY's original initial name contains L. Its original suffix is
excluded here only because an EndsBr fact has already been derived. -/
theorem trv_launch_Br_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (h : EndsBr
        (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList := by
  cases k with
  | contD => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)
  | contT => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)
  | nextD => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3)
  | nextT => exact trv_north_noL (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3)
  | delayD => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr p.flip .D)).elim
  | delayT => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr p.flip .T)).elim
  | tdmD => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr p.flip .D)).elim
  | tdmT => exact (Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr h
      (Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr p.flip .T)).elim
  | tdn0 => exact trv_tdnLaunch_noL p.flip 1
  | tdn1 => exact trv_tdnLaunch_noL p.flip 4
  | tdn3 => exact trv_tdnLaunch_noL p.flip 10

theorem trv_station_r (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true)
    (hr : Char7 'r' (Tile.Construction.Travel.J.spellG γ)) : Tile.Construction.Travel.J.dirG γ =
        ym := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Travel.TrvLabelDir.northPort_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases Tile.Construction.Travel.TrvLabelDir.guidePort_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd

theorem lft_station_r (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true)
    (hr : Char7 'r' (Tile.Construction.Passes.Lift.Lift1J.spellG γ)) :
        Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, _⟩ | ⟨g, n, hg⟩
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 g) hr) (by decide)
  · rw [hg] at hr
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p s g with hg | hg <;>
      exact absurd (char7_eq hg hr) (by decide)
  · exact hd
  · rw [hg] at hr
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ n) hr) (by decide)

/-- The north class of any raw LIFT route label is exactly launch. -/
theorem lft_route_north_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hn : Char7 'n' (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l)) : l = .launch := by
  cases l with
  | launch => rfl
  | shear l n =>
    exact absurd (char7_eq (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) n) hn)
      (by decide)
  | _ =>
    obtain ⟨rest, hn⟩ := hn
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR,
      Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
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
      Tile.Construction.Passes.Lift.Lft1Route.keyed] at hn
    simp at hn

theorem lft_launch_dir (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, k, .launch) = zm := by
  simpa [Tile.Construction.Passes.Lift.Lift1RouteJ.tagR,
      Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR,
    Tile.Construction.Passes.Lift.Lift1RouteJ.luE,
        Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR] using
    (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k
        Tile.Construction.Passes.Lift.Lift1RouteJ.luE
        Tile.Construction.Passes.Lift.Lift1RouteJ.luE_mem).2

theorem trv_port_lft_station_ne (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (π : Tile.Construction.Family.SelectKeyedRoute.Port)
    (γ : Tile.Construction.Passes.Lift.Lift1J.GLab) (hγ :
        Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    Tile.Construction.Travel.J.portSpell p k π ≠ Tile.Construction.Passes.Lift.Lift1J.spellG γ := by
  intro he
  have hb : EndsBr (Tile.Construction.Travel.J.portSpell p k π) := by
    rw [he]
    exact Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ
  by_cases hπ : π = .launch
  · subst π
    change Tile.Construction.Travel.TrvRoute.nextLaunch p k =
        Tile.Construction.Passes.Lift.Lift1J.spellG γ at he
    have hnL : 'L' ∉ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList := by
      rw [← he]
      exact trv_launch_Br_noL p k hb
    rcases lft_station_marker γ hγ with hL | ⟨_, q, s, hs⟩
    · exact hnL hL
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q s
      rw [← hs, ← he] at hr
      exact absurd (char7_eq (Tile.Construction.Travel.TrvLabelDir.launch_c7 p k) hr) (by decide)
  · exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr hb
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k π hπ)

theorem trv_lft_compatible {L : String} {d d' : Direction 3}
    (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d)
    (hl : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d') : d = d' := by
  rcases ht with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;>
  rcases hl with ⟨γ', hγ', he, rfl⟩ | ⟨q, c, l, hsh, he, rfl⟩
  · rcases lft_station_marker γ' hγ' with hL | ⟨hd, p', s, hs⟩
    · exact (trv_station_noL γ hγ (he ▸ hL)).elim
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p' s
      rw [← hs, he] at hr
      exact (trv_station_r γ hγ hr).trans hd.symm
  · exact (trv_station_noL γ hγ (he ▸ lft_route_hasL q c l hsh)).elim
  · exact (trv_port_lft_station_ne p k π γ' hγ' he.symm).elim
  · by_cases hπ : π = .launch
    · subst π
      have hn : Char7 'n' (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q c l) := by
        rw [he]
        exact Tile.Construction.Travel.TrvLabelDir.launch_c7 p k
      have hll := lft_route_north_launch q c l hn
      subst l
      exact (lft_launch_dir q c).symm
    · exact (trv_port_noL p k π hπ (he ▸ lft_route_hasL q c l hsh)).elim
  · have hr : Char7 'r' (Tile.Construction.Passes.Lift.Lift1J.spellG γ') := by
      rw [he]
      exact Tile.Construction.Travel.TrvLabelDir.rst_c7 p k
    exact (lft_station_r γ' hγ' hr).symm
  · exact (trv_routeReset_noL p k (he ▸ lft_route_hasL q c l hsh)).elim

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvLabelDir
  (Char7 launch_c7 port_keyed delayLaunch_notBr tdmLaunch_notBr)
open Tile.Construction.Travel.TrvStationOrient
  (EndsBr endsBr_append endsBr_brbr)
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_functional)
open Tile.Construction.Family.SelectKeyedRoute (Port)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_name_hasV (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.sourceStateName p s).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.transitionTuple tr).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

theorem trv_key_hasV (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.keyed k base).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

theorem trv_reset_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ rest, (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList =
      "c43-r1-reset-start[".toList ++ rest := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  simp only [String.toList_append, List.append_assoc]
  exact ⟨_, rfl⟩

/-- This includes all raw route constructors; only launch has the north head. -/
theorem tdn_route_north_is_launch (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (h : Char7 'n' (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l)) : l = .launch := by
  cases l <;> first
  | rfl
  | (
    obtain ⟨rest, h⟩ := h
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Core.shearSpelling,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed] at h
    simp at h)

/-- Both original nextLaunch branches, including final Q6SER, end in brackets. -/
theorem tdn_nextLaunch_endsBr (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr
  · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr

theorem tdn_north_endsBr {L : String} {d : Direction 3}
    (h : RecvTdn L d) (hn : Char7 'n' L) : EndsBr L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.station_endsBr γ hγ
  · have hl := tdn_route_north_is_launch j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hn
    rw [hl]
    exact tdn_nextLaunch_endsBr j p

theorem trv_station_tdn (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true) {d : Direction 3}
    (h : RecvTdn (Tile.Construction.Travel.J.spellG γ) d) : Tile.Construction.Travel.J.dirG γ =
        d := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_north_hasV g)).elim
  · exact ((recvTdn_avoids h).2 (by rw [hg]; exact trv_guide_hasV p s g)).elim
  · have hr : d = ym := tdn_reset_head h (by rw [hg]; exact trv_reset_head p s)
    exact hd.trans hr.symm

/-- Checked original source seam: key TDN0 launches pass one. -/
theorem trv_tdn0_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn0 .launch) zm := by
  exact Or.inl ⟨.rdr 0 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).1.symm, rfl⟩

/-- Checked original source seam: key TDN1 launches pass four. -/
theorem trv_tdn1_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn1 .launch) zm := by
  exact Or.inl ⟨.rdr 3 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).2.1.symm, rfl⟩

/-- Checked original source seam: key TDN3 launches pass ten. -/
theorem trv_tdn3_recv (p : Tile.Construction.Travel.J.Parity) :
    RecvTdn (Tile.Construction.Travel.J.portSpell p .tdn3 .launch) zm := by
  exact Or.inl ⟨.rdr 9 (Tile.Construction.Passes.Tdn.StructJ.parB p.flip) (.lo false 3),
    rfl, (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct p).2.2.symm, rfl⟩

/-- All original launches remain: TRV, DELAY, TDM, and the three TDN seams. -/
theorem trv_launch_tdn (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key)
    {d : Direction 3} (h : RecvTdn (Tile.Construction.Travel.J.portSpell p k .launch) d) :
    inDir .launch = d := by
  have hn : Char7 'n' (Tile.Construction.Travel.J.portSpell p k .launch) := launch_c7 p k
  have hb := tdn_north_endsBr h hn
  cases k with
  | contD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))).elim
  | nextD =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))).elim
  | contT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))).elim
  | nextT =>
    exact ((recvTdn_avoids h).2
      (trv_north_hasV (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))).elim
  | delayD => exact (delayLaunch_notBr p.flip .D hb).elim
  | delayT => exact (delayLaunch_notBr p.flip .T hb).elim
  | tdmD => exact (tdmLaunch_notBr p.flip .D hb).elim
  | tdmT => exact (tdmLaunch_notBr p.flip .T hb).elim
  | tdn0 => exact recvTdn_functional _ zm d (trv_tdn0_recv p) h
  | tdn1 => exact recvTdn_functional _ zm d (trv_tdn1_recv p) h
  | tdn3 => exact recvTdn_functional _ zm d (trv_tdn3_recv p) h

theorem trv_tdn_compatible {L : String} {d d' : Direction 3}
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir L d) (h' : RecvTdn L d') : d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩
  · exact trv_station_tdn γ hγ h'
  · by_cases hπ : π = .launch
    · subst hπ
      exact trv_launch_tdn p k h'
    · obtain ⟨base, hb⟩ := port_keyed p k π hπ
      have hv : 'V' ∈ (Tile.Construction.Travel.J.portSpell p k π).toList := by
        rw [hb]
        exact trv_keyed_hasV k base
      exact ((recvTdn_avoids h').2 hv).elim
  · have hv : 'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
      dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
      simp only [String.toList_append, List.mem_append,
        trv_key_hasV, or_true, true_or]
    exact ((recvTdn_avoids h').2 hv).elim

end Tile.Construction.Family.FReceivingCompat

-- Union and frame corollaries, after the three derived pairwise lemmas.
namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

def Recv (L : String) (d : Direction 3) : Prop :=
  Tile.Construction.Travel.TrvLabelDir.RecvDir L d ∨
  Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d ∨
  Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d

theorem functional : Functional Recv := by
  intro L d d' h h'
  rcases h with ht | hl | hn
  · rcases h' with ht' | hl' | hn'
    · exact Tile.Construction.Family.FOrientCore.trv_functional L d d' ht ht'
    · exact trv_lft_compatible ht hl'
    · exact trv_tdn_compatible ht hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_lft_compatible ht' hl).symm
    · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_fun L d d' hl hl'
    · exact lft_tdn_compatible hl hn'
  · rcases h' with ht' | hl' | hn'
    · exact (trv_tdn_compatible ht' hn).symm
    · exact (lft_tdn_compatible hl' hn).symm
    · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional L d d' hn hn'

theorem safe : Safe Recv := by
  rintro L d (ht | hl | hn)
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe L d hl
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe L d hn

theorem trv_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
    (Tile.Construction.Family.FOrientCore.of_trv h)

theorem lft_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr (Or.inl h)) h

theorem tdn_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr (Or.inr h)) h

end Tile.Construction.Family.FReceivingCompat



#check @Tile.Construction.Family.FReceivingCompat.trv_lft_compatible
#print axioms Tile.Construction.Family.FReceivingCompat.trv_lft_compatible

#check @Tile.Construction.Family.FReceivingCompat.lft_tdn_compatible
#print axioms Tile.Construction.Family.FReceivingCompat.lft_tdn_compatible

#check @Tile.Construction.Family.FReceivingCompat.trv_tdn_compatible
#print axioms Tile.Construction.Family.FReceivingCompat.trv_tdn_compatible

#check @Tile.Construction.Family.FReceivingCompat.safe
#print axioms Tile.Construction.Family.FReceivingCompat.safe
