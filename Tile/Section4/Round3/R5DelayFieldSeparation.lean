/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib
import Tile.Section4.Round3.R5DelayStageJ
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.U4.DelayStructuralSpellingFields
import Tile.Section4.U4.TdmStructuralRouteFamily
import Tile.Section4.U4.Q6ESourceLabels
import Tile.Section4.U4.DelayDepositTravelQueries
import Tile.Section4.U4.LiftCopyR5Family
import Tile.Section4.U4.LiftLft1R5Route
import Tile.Section4.U4.TdnStructuralCore
import Tile.Section4.Round3.Q6eTypedProbe
import Tile.Section4.Round3.R5DelayCensus0

/-! The only decisions below concern fixed characters/literal
constructor prefixes. No state, stock, path, or codebook is enumerated. -/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5DelayFieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralWestSpelling
  (modeSpell paritySpell bitSpell keySpell)
open Tile.Section4.U4.DelayStructuralFrameExclusion

/-! The one shared source-field grammar. -/

theorem firstChar_ne (c d : Char) (hcd : c ≠ d) (a b : String) :
    String.singleton c ++ a ≠ String.singleton d ++ b := by
  intro h
  have hp := (DelayStructuralSpellingFields.string_fixed_prefix_inj
    (String.singleton c) a (String.singleton d) b
    (by simp only [String.toList_singleton, List.length_singleton]) h).1
  have hh : [c] = [d] := by
    simpa only [String.toList_singleton] using congrArg String.toList hp
  exact hcd (List.cons.inj hh).1

theorem fixedPrefix_ne (a b x y : String)
    (hlen : a.toList.length = b.toList.length) (hxy : x ≠ y) :
    a ++ x ≠ b ++ y := by
  intro h
  exact hxy
    (DelayStructuralSpellingFields.string_fixed_prefix_inj a x b y hlen h).2


theorem state_head (s : DState) :
    ∃ tail : String, stateName s = String.singleton 'D' ++ tail := by
  cases hv : s.val with
  | idle phase =>
    refine ⟨"LY.I" ++ toString phase.val, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val)
        (show "DLY.I" = String.singleton 'D' ++ "LY.I" from rfl)
  | output phase first held seen =>
    refine ⟨"LY.O" ++ toString phase.val ++ (if first then "F" else "") ++
      "p" ++ bitName held ++ "s" ++ bitName seen, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val ++
        (if first then "F" else "") ++ "p" ++ bitName held ++ "s" ++ bitName seen)
        (show "DLY.O" = String.singleton 'D' ++ "LY.O" from rfl)

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

theorem reset_head (token : ResetToken) :
    (∃ tail : String, DelayStructuralNorthSpelling.resetTokenSpell token =
      String.singleton 'D' ++ tail) ∨
    DelayStructuralNorthSpelling.resetTokenSpell token =
      "INVALID-DORMANT-STATE" := by
  cases token with
  | live k => exact Or.inl (key_head k)
  | dormant s =>
    cases hv : DelayStructuralStateView.view s with
    | idle phase =>
      exact Or.inr (by
        simp only [DelayStructuralNorthSpelling.resetTokenSpell, hv])
    | output phase first held seen =>
      cases seen with
      | true =>
        exact Or.inr (by
          simp only [DelayStructuralNorthSpelling.resetTokenSpell, hv])
      | false =>
        cases held with
        | true =>
          apply Or.inl
          refine ⟨"LYdormantFZ", ?_⟩
          simpa only [DelayStructuralNorthSpelling.resetTokenSpell,
            hv, ↓reduceIte] using
            (show "DLYdormantFZ" =
              String.singleton 'D' ++ "LYdormantFZ" from rfl)
        | false =>
          apply Or.inl
          refine ⟨"LYdormant" ++ toString phase.val ++
            (if first then "F" else ""), ?_⟩
          simpa only [DelayStructuralNorthSpelling.resetTokenSpell, hv,
            Bool.false_eq_true, ↓reduceIte, String.append_assoc] using
            congrArg (fun x : String => x ++ toString phase.val ++
              (if first then "F" else ""))
              (show "DLYdormant" =
                String.singleton 'D' ++ "LYdormant" from rfl)

theorem stateField_ne (s : DState) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    stateName s ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := state_head s
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem keyField_ne (k : DKey) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    keySpell k ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := key_head k
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem resetField_ne (token : ResetToken) (c : Char)
    (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    DelayStructuralNorthSpelling.resetTokenSpell token ++ u ≠
      String.singleton c ++ v := by
  rcases reset_head token with ⟨tail, ht⟩ | ht
  · rw [ht, String.append_assoc]
    exact firstChar_ne 'D' c hD (tail ++ u) v
  · rw [ht, show "INVALID-DORMANT-STATE" =
      String.singleton 'I' ++ "NVALID-DORMANT-STATE" from rfl,
      String.append_assoc]
    exact firstChar_ne 'I' c hI ("NVALID-DORMANT-STATE" ++ u) v

/-- A proof-side dispatcher over the three original source field types.
This is not a tile alphabet or a replacement spelling function. -/
abbrev InternalField := DState ⊕ (DKey ⊕ ResetToken)

def fieldSpell : InternalField → String
  | .inl s => stateName s
  | .inr (.inl k) => keySpell k
  | .inr (.inr token) => DelayStructuralNorthSpelling.resetTokenSpell token

/-- Character-level helper for the public source-field lemma. A source DELAY state/key/reset field cannot agree with a
foreign field beginning outside D/I, after arbitrary equal-width prefixes
and before arbitrary suffixes. The I alternative preserves the actual raw
dormant-token fallback; no StockLabel assumption is hidden here. -/
theorem structuralField_ne (field : InternalField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (c : Char) (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ String.singleton c ++ v := by
  have hfield : fieldSpell field ++ u ≠ String.singleton c ++ v := by
    rcases field with s | (k | token)
    · exact stateField_ne s c hD u v
    · exact keyField_ne k c hD u v
    · exact resetField_ne token c hD hI u v
  simpa only [String.append_assoc] using
    fixedPrefix_ne a b _ _ hlen hfield

theorem sourceStateName_eq (p : Parity) (s : DState) :
    sourceStateName p s = paritySpell p ++ ":k" ++ stateName s := by
  cases p <;> rfl

theorem parity_length (p : Parity) :
    (paritySpell p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_parity_length (p : TdmStructuralCore.Parity) :
    (TdmStructuralCore.parityName p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_pass_head (j : TdmStructuralCore.Pass) :
    TdmStructuralCore.passName j =
      String.singleton 'T' ++ ("DM." ++ toString (j.val + 1)) := by
  simpa only [TdmStructuralCore.passName, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM." = String.singleton 'T' ++ "DM." from rfl)


/-- Source route-key field; the pass number stays symbolic. -/
theorem tdm_key_head (j : TdmStructuralCore.Pass) :
    TdmStructuralRouteFamily.routeKey j =
      String.singleton 'T' ++ ("DM" ++ toString (j.val + 1)) := by
  simpa only [TdmStructuralRouteFamily.routeKey, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM" = String.singleton 'T' ++ "DM" from rfl)


/-! The public API ranges over actual other-family field renderers. -/

inductive ForeignField where
  | trvState (s : TravelTrvR5Control.State)
  | lft1State (s : LiftLft1R5Control.State)
  | lftCopyState (j : LiftCopyR5Family.Pass)
  | tdmState (j : TdmStructuralCore.Pass)
  | tdnState (j : TdnStructuralCore.Pass)
  | q6State (s : Q6StructuralState.State)
  | probeState (s : Q6StructuralProbeState.State)
  | trvKey (k : TravelTrvR5Key.Key)
  | trvReset (s : TravelTrvR5Control.State)
  | lft1Key (k : LiftLft1R5Route.RouteKey)
  | lft1Reset (s : LiftLft1R5Control.State)
  | lftCopyKey (j : LiftCopyR5Family.Pass)
  | tdmKey (j : TdmStructuralCore.Pass)
  | tdnKey (j : TdnStructuralCore.Pass)
  | q6Reset (k : Q6StructuralReader.ResetKey)
  | probeReset (k : Q6StructuralProbeReader.ResetKey)

/-- Direct dispatch to the original source functions. This does not
classify a component's launch functions as foreign state fields. -/
def foreignSpell : ForeignField → String
  | .trvState s => TravelTrvR5Control.sourceStateName s
  | .lft1State s => LiftLft1R5Control.sourceStateName s
  | .lftCopyState j => LiftCopyR5Family.passName j
  | .tdmState j => TdmStructuralCore.passName j
  | .tdnState j => TdnStructuralCore.passName j
  | .q6State s => Q6StructuralState.sourceName s
  | .probeState s => Q6StructuralProbeState.sourceName s
  | .trvKey k => TravelTrvR5Key.keyName k
  | .trvReset s => TravelTrvR5Spelling.resetTokenSpell s
  | .lft1Key k => LiftLft1R5Route.routeKeyName k
  | .lft1Reset s => LiftLft1R5Spelling.resetTokenSpell s
  | .lftCopyKey j => LiftCopyR5Family.passKey j
  | .tdmKey j => TdmStructuralRouteFamily.routeKey j
  | .tdnKey j => TdnStructuralCore.keyName j
  | .q6Reset k => Q6StructuralSpelling.resetKeySpell k
  | .probeReset k => Q6StructuralProbeReader.resetKeySpell k

def ForeignHead (s : String) : Prop :=
  ∃ (c : Char) (tail : String),
    'D' ≠ c ∧ 'I' ≠ c ∧ s = String.singleton c ++ tail

theorem ForeignHead.append {s : String} (h : ForeignHead s)
    (x : String) : ForeignHead (s ++ x) := by
  obtain ⟨c, tail, hD, hI, hs⟩ := h
  refine ⟨c, tail ++ x, hD, hI, ?_⟩
  simp only [hs, String.append_assoc]

/-- Case analysis of the semantic renderer, not the TRAVEL state table. -/
theorem trv_render_head (a : TravelTrvR5Control.StateName) :
    ForeignHead (TravelTrvR5Control.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "TRV.q" from
      ⟨'T', "RV.q", by decide, by decide, by decide⟩).append (toString n)
  | header mu =>
    cases mu with
    | D => exact ⟨'T', "RV.HD", by decide, by decide, by decide⟩
    | T => exact ⟨'T', "RV.HT", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "TRV.END." from
      ⟨'T', "RV.END.", by decide, by decide, by decide⟩).append
      (TravelTrvR5Control.renderFinalKey key)

/-- Case analysis of the semantic renderer, not the LFT1 state table. -/
theorem lft1_render_head (a : LiftLft1R5Control.StateName) :
    ForeignHead (LiftLft1R5Control.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "LFT1.q" from
      ⟨'L', "FT1.q", by decide, by decide, by decide⟩).append (toString n)
  | header => exact ⟨'L', "FT1.H", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "LFT1.END." from
      ⟨'L', "FT1.END.", by decide, by decide, by decide⟩).append
      (LiftLft1R5Control.renderFinalKey key)

theorem trv_key_head (k : TravelTrvR5Key.Key) :
    ForeignHead (TravelTrvR5Key.keyName k) := by
  obtain ⟨tail, hk⟩ := DelayDepositTravelQueries.key_prefix k
  simpa only [hk] using
    (show ForeignHead "TRV" from
      ⟨'T', "RV", by decide, by decide, by decide⟩).append tail

theorem lft1_key_head (k : LiftLft1R5Route.RouteKey) :
    ForeignHead (LiftLft1R5Route.routeKeyName k) := by
  cases k with
  | D => exact ⟨'L', "FT1D", by decide, by decide, by decide⟩
  | T => exact ⟨'L', "FT1T", by decide, by decide, by decide⟩

theorem dormant_field_head (s : String) :
    ForeignHead ("dormant-" ++ s) :=
  (show ForeignHead "dormant-" from
    ⟨'d', "ormant-", by decide, by decide, by decide⟩).append s

theorem dormant_bad_head : ForeignHead "dormant-bad" :=
  ⟨'d', "ormant-bad", by decide, by decide, by decide⟩

/-- Only the Option/FinalKey result is destructed, not the state. -/
theorem trv_reset_head (s : TravelTrvR5Control.State) :
    ForeignHead (TravelTrvR5Spelling.resetTokenSpell s) := by
  cases hf : TravelTrvR5Control.finalKey s with
  | none =>
    simpa only [TravelTrvR5Spelling.resetTokenSpell, hf] using
      dormant_field_head (TravelTrvR5Control.sourceStateName s)
  | some key =>
    cases key with
    | live k =>
      simpa only [TravelTrvR5Spelling.resetTokenSpell, hf] using trv_key_head k
    | dormantBad =>
      simpa only [TravelTrvR5Spelling.resetTokenSpell, hf] using dormant_bad_head

theorem lft1_reset_head (s : LiftLft1R5Control.State) :
    ForeignHead (LiftLft1R5Spelling.resetTokenSpell s) := by
  cases hf : LiftLft1R5Control.finalKey s with
  | none =>
    simpa only [LiftLft1R5Spelling.resetTokenSpell, hf] using
      dormant_field_head (LiftLft1R5Control.sourceStateName s)
  | some key =>
    cases key with
    | D =>
      simpa only [LiftLft1R5Spelling.resetTokenSpell, hf,
        LiftLft1R5Route.routeKeyName] using lft1_key_head .D
    | T =>
      simpa only [LiftLft1R5Spelling.resetTokenSpell, hf,
        LiftLft1R5Route.routeKeyName] using lft1_key_head .T
    | dormantBad =>
      simpa only [LiftLft1R5Spelling.resetTokenSpell, hf] using dormant_bad_head

theorem q6_reset_head (k : Q6StructuralReader.ResetKey) :
    ForeignHead (Q6StructuralSpelling.resetKeySpell k) := by
  cases k with
  | complete => exact ⟨'Q', "6SER-complete", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Q6StructuralState.sourceName s)

theorem probe_reset_head (k : Q6StructuralProbeReader.ResetKey) :
    ForeignHead (Q6StructuralProbeReader.resetKeySpell k) := by
  cases k with
  | continueKey => exact ⟨'c', "ontinue", by decide, by decide, by decide⟩
  | terminalKey => exact ⟨'t', "erminal", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Q6StructuralProbeState.sourceName s)

theorem foreign_head (f : ForeignField) :
    ForeignHead (foreignSpell f) := by
  cases f with
  | trvState s => exact trv_render_head (TravelTrvR5Control.stateName s)
  | lft1State s => exact lft1_render_head (LiftLft1R5Control.stateName s)
  | lftCopyState j =>
    exact (show ForeignHead "LFT." from
      ⟨'L', "FT.", by decide, by decide, by decide⟩).append
      (toString (LiftCopyR5Family.passNumber j))
  | tdmState j =>
    exact ⟨'T', "DM." ++ toString (j.val + 1),
      by decide, by decide, tdm_pass_head j⟩
  | tdnState j =>
    exact (show ForeignHead "TDN." from
      ⟨'T', "DN.", by decide, by decide, by decide⟩).append
      (toString (j.val + 1))
  | q6State s =>
    obtain ⟨tail, hs⟩ := Q6ESourceLabels.q6ser_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "Q6SER." from
        ⟨'Q', "6SER.", by decide, by decide, by decide⟩).append tail
  | probeState s =>
    obtain ⟨tail, hs⟩ := Q6eTypedProbe.probe_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "P" from
        ⟨'P', "", by decide, by decide, by decide⟩).append tail
  | trvKey k => exact trv_key_head k
  | trvReset s => exact trv_reset_head s
  | lft1Key k => exact lft1_key_head k
  | lft1Reset s => exact lft1_reset_head s
  | lftCopyKey j =>
    exact (show ForeignHead "LFT" from
      ⟨'L', "FT", by decide, by decide, by decide⟩).append
      (toString (LiftCopyR5Family.passNumber j))
  | tdmKey j =>
    exact ⟨'T', "DM" ++ toString (j.val + 1),
      by decide, by decide, tdm_key_head j⟩
  | tdnKey j =>
    by_cases hj : j.val < 11
    · simpa only [foreignSpell, TdnStructuralCore.keyName, if_pos hj] using
        (show ForeignHead "TDN" from
          ⟨'T', "DN", by decide, by decide, by decide⟩).append (toString (j.val + 1))
    · simpa only [foreignSpell, TdnStructuralCore.keyName, if_neg hj] using
        (show ForeignHead "Q6SER-land" from
          ⟨'Q', "6SER-land", by decide, by decide, by decide⟩)
  | q6Reset k => exact q6_reset_head k
  | probeReset k => exact probe_reset_head k

/-- PRIMARY SHARED LEMMA: actual source field separation, with no
foreign-head, stock, codebook, or separation premise. Prefix lengths
specify where the fields begin; both tails remain arbitrary. -/
theorem structuralField_ne_foreign
    (field : InternalField) (foreign : ForeignField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ foreignSpell foreign ++ v := by
  obtain ⟨c, tail, hD, hI, hs⟩ := foreign_head foreign
  have h := structuralField_ne field a b hlen c hD hI u (tail ++ v)
  simpa only [hs, String.append_assoc] using h

theorem prefixed_state_ne_tdm (a b : String)
    (hlen : a.toList.length = b.toList.length) (s : DState)
    (j : TdmStructuralCore.Pass) (u v : String) :
    a ++ stateName s ++ u ≠ b ++ TdmStructuralCore.passName j ++ v := by
  exact structuralField_ne_foreign (.inl s) (.tdmState j) a b hlen u v

theorem parity_state_ne_tdm (head : String) (p : Parity)
    (q : TdmStructuralCore.Parity) (s : DState)
    (j : TdmStructuralCore.Pass) (u v : String) :
    head ++ paritySpell p ++ "," ++ stateName s ++ u ≠
      head ++ TdmStructuralCore.parityName q ++ "," ++
        TdmStructuralCore.passName j ++ v := by
  apply prefixed_state_ne_tdm
  simp only [String.toList_append, List.length_append,
    parity_length, tdm_parity_length]

/-- Concrete native north spellings, with all state/pass/index fields
symbolic. This is about TDM's own LO, not nextLaunch's DELAY override. -/
theorem north_lo_ne_tdm_lo
    (mu : Mode) (p : Parity) (s : DState) (n : Nat)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) (m : Nat) :
    DelayStructuralNorthSpelling.spell mu (.lo p s n) ≠
      TdmStructuralNorth.lo j nu q m := by
  let a := "c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++
    "," ++ paritySpell p ++ ":k"
  let b := "c43-r1-north[north17[base," ++ "lo[" ++
    TdmStructuralCore.parityName q ++ "," ++
    TdmStructuralCore.parityName q ++ ":k"
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, tdm_parity_length]
  have h := prefixed_state_ne_tdm a b hlen s j
    ("," ++ toString n ++ "]" ++ "]]" ++ "~" ++ modeSpell mu)
    ("," ++ toString m ++ "]" ++ "]]" ++ (if nu then "~T" else "~D"))
  dsimp only [DelayStructuralNorthSpelling.spell,
    DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase,
    TdmStructuralNorth.lo, TdmStructuralNorth.localLab,
    TdmStructuralNorth.baseLab, TdmStructuralNorth.rawLab,
    TdmStructuralNorth.stateName, TdmStructuralCore.modeSpell]
  simpa only [a, b, sourceStateName_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
    ← String.append_assoc, String.reduceAppend] using h

theorem guide_entrance_ne_tdm
    (mu : Mode) (p : Parity) (s : DState)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) :
    DelayStructuralNorthSpelling.guidePortSpell mu p s .entrance ≠
      TdmStructuralCore.modeSpell nu
        (TdmStructuralCore.guidePortSpell j q .entrance) := by
  dsimp only [DelayStructuralNorthSpelling.guidePortSpell,
    DelayStructuralStateView.stateName,
    TdmStructuralCore.guidePortSpell, TdmStructuralCore.modeSpell]
  simpa only [String.append_assoc] using
    parity_state_ne_tdm "c43-r1-guide-in[" p q s j
      ("]~" ++ modeSpell mu) ("]" ++ (if nu then "~T" else "~D"))

theorem guide_edge_ne_tdm
    (mu : Mode) (p : Parity) (s : DState) (i : Fin 62)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) (k : Fin 62) :
    DelayStructuralNorthSpelling.guidePortSpell mu p s (.edge i) ≠
      TdmStructuralCore.modeSpell nu
        (TdmStructuralCore.guidePortSpell j q (.edge k)) := by
  dsimp only [DelayStructuralNorthSpelling.guidePortSpell,
    DelayStructuralStateView.stateName,
    TdmStructuralCore.guidePortSpell, TdmStructuralCore.modeSpell]
  simpa only [String.append_assoc] using
    parity_state_ne_tdm "c43-r1-edge[guide," p q s j
      ("," ++ toString i.val ++ "]~" ++ modeSpell mu)
      ("," ++ toString k.val ++ "]" ++ (if nu then "~T" else "~D"))

theorem guide_fork_ne_tdm
    (mu : Mode) (p : Parity) (s : DState)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) :
    DelayStructuralNorthSpelling.guidePortSpell mu p s .fork ≠
      TdmStructuralCore.modeSpell nu
        (TdmStructuralCore.guidePortSpell j q .fork) := by
  dsimp only [DelayStructuralNorthSpelling.guidePortSpell,
    DelayStructuralStateView.stateName,
    TdmStructuralCore.guidePortSpell, TdmStructuralCore.modeSpell]
  simpa only [String.append_assoc] using
    parity_state_ne_tdm "c43-r1-guide-fork[" p q s j
      ("]~" ++ modeSpell mu) ("]" ++ (if nu then "~T" else "~D"))

theorem resetStart_ne_tdm
    (mu : Mode) (p : Parity) (token : ResetToken)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) :
    DelayStructuralNorthSpelling.resetStartSpell mu p token ≠
      TdmStructuralRouteFamily.resetStart j nu q := by
  let a := "c43-r1-reset-start[" ++ paritySpell p ++ ","
  let b := "c43-r1-reset-start[" ++ TdmStructuralCore.parityName q ++ ","
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, tdm_parity_length]
  have h := structuralField_ne_foreign (.inr (.inr token)) (.tdmKey j)
    a b hlen ("]~" ++ modeSpell mu) ("]" ++ (if nu then "~T" else "~D"))
  dsimp only [DelayStructuralNorthSpelling.resetStartSpell,
    TdmStructuralRouteFamily.resetStart, TdmStructuralCore.modeSpell]
  simpa only [a, b, fieldSpell, foreignSpell, String.append_assoc] using h


theorem q6_parity_length (q : Q6StructuralReader.Parity) :
    (Q6StructuralSpelling.paritySpell q).toList.length = 1 := by
  cases q <;> decide

theorem north_lo_ne_q6_lo
    (μ : Mode) (p : Parity) (s : DState) (n : Nat)
    (q : Q6StructuralReader.Parity)
    (t : Q6StructuralState.State) (m : Nat) :
    DelayStructuralNorthSpelling.spell μ (.lo p s n) ≠
      Q6StructuralSpelling.northPortSpell (.lo q t m) := by
  let a :=
    "c43-r1-north[north17[base," ++ "lo[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":k"
  let b :=
    "c43-r1-north[north17[base," ++ "lo[" ++
      Q6StructuralSpelling.paritySpell q ++ "," ++
      Q6StructuralSpelling.paritySpell q ++ ":k"
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, q6_parity_length]
  have h := structuralField_ne_foreign
    (.inl s) (.q6State t) a b hlen
    ("," ++ toString n ++ "]" ++ "]]" ++ "~" ++ modeSpell μ)
    ("," ++ toString m ++ "]" ++ "]]")
  dsimp only [a, b, fieldSpell, foreignSpell] at h
  dsimp only [
    DelayStructuralNorthSpelling.spell,
    DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase,
    Q6StructuralSpelling.northPortSpell,
    Q6StructuralSpelling.northBase,
    Q6StructuralSpelling.stateSpell]
  simpa only [sourceStateName_eq, String.append_assoc] using h

theorem guide_entrance_ne_q6_entrance
    (μ : Mode) (p : Parity) (s : DState)
    (q : Q6StructuralReader.Parity) (t : Q6StructuralState.State) :
    DelayStructuralNorthSpelling.guidePortSpell μ p s .entrance ≠
      Q6StructuralSpelling.guidePortSpell q t .entrance := by
  let a := "c43-r1-guide-in[" ++ paritySpell p ++ ","
  let b := "c43-r1-guide-in[" ++
    Q6StructuralSpelling.paritySpell q ++ ","
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, q6_parity_length]
  have h := structuralField_ne_foreign
    (.inl s) (.q6State t) a b hlen ("]~" ++ modeSpell μ) "]"
  dsimp only [a, b, fieldSpell, foreignSpell] at h
  dsimp only [
    DelayStructuralNorthSpelling.guidePortSpell,
    DelayStructuralStateView.stateName,
    Q6StructuralSpelling.guidePortSpell]
  simpa only [String.append_assoc] using h

theorem resetStart_ne_q6_resetStart
    (μ : Mode) (p : Parity) (k : ResetToken)
    (q : Q6StructuralReader.Parity) (r : Q6StructuralReader.ResetKey) :
    DelayStructuralNorthSpelling.resetStartSpell μ p k ≠
      Q6StructuralSpelling.labelSpell (.resetStart q r) := by
  let a := "c43-r1-reset-start[" ++ paritySpell p ++ ","
  let b := "c43-r1-reset-start[" ++
    Q6StructuralSpelling.paritySpell q ++ ","
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, q6_parity_length]
  have h := structuralField_ne_foreign
    (.inr (.inr k)) (.q6Reset r) a b hlen
    ("]~" ++ modeSpell μ) "]"
  dsimp only [a, b, fieldSpell, foreignSpell] at h
  dsimp only [
    DelayStructuralNorthSpelling.resetStartSpell,
    Q6StructuralSpelling.labelSpell]
  simpa only [String.append_assoc] using h

def loHead : String := "c43-r1-north[north17[base,lo["
def loChars : List Char := chars% "c43-r1-north[north17[base,lo["

theorem loHead_eq_chars : loHead = String.ofList loChars := rfl

def LoApartC (pc : List Char) : Prop :=
  ¬ pc <+: loChars ∧ ¬ loChars <+: pc

instance (pc : List Char) : Decidable (LoApartC pc) := by
  unfold LoApartC
  infer_instance

def LoApart (s : String) : Prop :=
  ∃ pc : List Char, LoApartC pc ∧ pc <+: s.toList

theorem LoApart.append {s : String} (h : LoApart s) (tail : String) :
    LoApart (s ++ tail) := by
  obtain ⟨pc, hc, hp⟩ := h
  refine ⟨pc, hc, hp.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem loApart_of_chars (s : String) (pc : List Char)
    (hs : s = String.ofList pc) (hc : LoApartC pc) : LoApart s := by
  subst hs
  refine ⟨pc, hc, ?_⟩
  rw [String.toList_ofList]

theorem LoApart.ne {s : String} (h : LoApart s) (tail : String) :
    s ≠ loHead ++ tail := by
  obtain ⟨pc, hc, hp⟩ := h
  intro he
  rw [he, loHead_eq_chars, String.toList_append, String.toList_ofList] at hp
  have hq : loChars <+: loChars ++ tail.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h | h
  · exact hc.1 h
  · exact hc.2 h

open Lean Elab Tactic Meta in
/-- Inspect only one fixed literal constructor prefix. -/
elab "dly_lo_apart_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``LoApart 1 do throwError "expected LoApart"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "expected string literal"
  let cs := toExpr s.toList
  let h ← mkDecideProof (mkApp (mkConst ``LoApartC) cs)
  check h
  g.assign (mkApp4 (mkConst ``loApart_of_chars) lit cs (← mkEqRefl lit) h)

macro "dly_lo_apart" : tactic =>
  `(tactic|
    (try simp only [← String.append_assoc, String.reduceAppend]
     repeat (first | dly_lo_apart_lit | apply LoApart.append)))

theorem north_lo_or_apart (μ : Mode) (a : NorthPort) :
    (∃ p s n, a = .lo p s n) ∨
      LoApart (DelayStructuralNorthSpelling.spell μ a) := by
  cases a
  case lo p s n => exact Or.inl ⟨p, s, n, rfl⟩
  all_goals
    apply Or.inr
    dsimp only [DelayStructuralNorthSpelling.spell,
      DelayStructuralNorthSpelling.portSpell,
      DelayStructuralNorthSpelling.northBase]
    dly_lo_apart

theorem internal_lo_or_apart {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) :
    (∃ μ p s n, g = .north μ (.lo p s n)) ∨
      LoApart (DelayStructuralSpelling.spell g) := by
  cases hq with
  | north μ a =>
    rcases north_lo_or_apart μ a with ⟨p, s, n, rfl⟩ | ha
    · exact Or.inl ⟨μ, p, s, n, rfl⟩
    · exact Or.inr ha
  | guide μ p s a =>
    apply Or.inr
    cases a <;>
      dsimp only [DelayStructuralSpelling.spell,
        DelayStructuralNorthSpelling.guidePortSpell] <;> dly_lo_apart
  | resetStart μ p token =>
    apply Or.inr
    dsimp only [DelayStructuralSpelling.spell,
      DelayStructuralNorthSpelling.resetStartSpell]
    dly_lo_apart
  | west w =>
    apply Or.inr
    rcases w with ⟨μ, p, k, a⟩
    cases a <;>
      dsimp only [DelayStructuralSpelling.spell,
        DelayStructuralWestSpelling.spell,
        DelayStructuralWestSpelling.portSpell] <;> dly_lo_apart
  | route μ p k a =>
    apply Or.inr
    cases a <;>
      dsimp only [DelayStructuralSpelling.spell,
        DelayStructuralSpelling.routeSpell,
        DelayStructuralSpelling.routePortSpell] <;> dly_lo_apart

theorem internal_eq_loHead {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (tail : String)
    (h : DelayStructuralSpelling.spell g = loHead ++ tail) :
    ∃ μ p s n, g = .north μ (.lo p s n) := by
  rcases internal_lo_or_apart hq with hg | ha
  · exact hg
  · exact False.elim (ha.ne tail h)


/-! Only the final LO index is reflected; no global spelling injectivity. -/

theorem final_nat_field_inj (a b : String) (m n : Nat)
    (h : a ++ "," ++ toString m = b ++ "," ++ toString n) : m = n := by
  have hr := congrArg (fun x : String => x.toList.reverse) h
  simp only [String.toList_append, List.reverse_append,
    List.append_assoc] at hr
  change (Nat.repr m).toList.reverse ++ ',' :: a.toList.reverse =
    (Nat.repr n).toList.reverse ++ ',' :: b.toList.reverse at hr
  have hm0 : ',' ∉ (Nat.repr m).toList :=
    DelayStructuralSpellingFields.nat_separator_absent m ',' (by decide)
  have hm : ',' ∉ (Nat.repr m).toList.reverse := by
    simpa only [List.mem_reverse] using hm0
  have hn0 : ',' ∉ (Nat.repr n).toList :=
    DelayStructuralSpellingFields.nat_separator_absent n ',' (by decide)
  have hn : ',' ∉ (Nat.repr n).toList.reverse := by
    simpa only [List.mem_reverse] using hn0
  obtain ⟨hnum, _⟩ := DelayStructuralSpellingFields.list_separator_inj ','
    (Nat.repr m).toList.reverse a.toList.reverse
    (Nat.repr n).toList.reverse b.toList.reverse hm hn hr
  exact Nat.repr_injective
    (String.toList_injective (List.reverse_injective hnum))

theorem lo_index_of_spell_eq
    (mu nu : Mode) (p q : Parity) (s t : DState) (n m : Nat)
    (h : DelayStructuralNorthSpelling.spell mu (.lo p s n) =
      DelayStructuralNorthSpelling.spell nu (.lo q t m)) : n = m := by
  have hlen : (modeSpell mu).toList.length = (modeSpell nu).toList.length := by
    cases mu <;> cases nu <;> decide
  have hmode :
      (DelayStructuralNorthSpelling.portSpell (.lo p s n) ++ "~") ++ modeSpell mu =
      (DelayStructuralNorthSpelling.portSpell (.lo q t m) ++ "~") ++ modeSpell nu := by
    dsimp only [DelayStructuralNorthSpelling.spell] at h
    simpa only [String.append_assoc] using h
  obtain ⟨hbody, _⟩ := DelayStructuralSpellingFields.string_fixed_suffix_inj
    (DelayStructuralNorthSpelling.portSpell (.lo p s n) ++ "~") (modeSpell mu)
    (DelayStructuralNorthSpelling.portSpell (.lo q t m) ++ "~") (modeSpell nu)
    hlen hmode
  have hp : DelayStructuralNorthSpelling.portSpell (.lo p s n) =
      DelayStructuralNorthSpelling.portSpell (.lo q t m) :=
    (String.append_left_inj "~").mp hbody
  dsimp only [DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase] at hp
  apply final_nat_field_inj
    ("lo[" ++ paritySpell p ++ "," ++ sourceStateName p s)
    ("lo[" ++ paritySpell q ++ "," ++ sourceStateName q t) n m
  apply (String.append_left_inj "]").mp
  apply (String.append_right_inj "c43-r1-north[north17[base,").mp
  apply (String.append_left_inj "]]").mp
  simpa only [String.append_assoc] using hp


/-! Exact source LO renderings and the actual TRAVEL family consumer. -/

theorem dly_lo_head (mu : Mode) (p : Parity) (s : DState) (n : Nat) :
    ∃ tail : String,
      DelayStructuralNorthSpelling.spell mu (.lo p s n) = loHead ++ tail := by
  refine ⟨paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
    toString n ++ "]" ++ "]]" ++ "~" ++ modeSpell mu, ?_⟩
  dsimp only [DelayStructuralNorthSpelling.spell,
    DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase, loHead]
  simp only [← String.append_assoc, String.reduceAppend]

theorem tdm_lo_head
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) (m : Nat) :
    ∃ tail : String, TdmStructuralNorth.lo j nu q m = loHead ++ tail := by
  refine ⟨TdmStructuralCore.parityName q ++ "," ++
    TdmStructuralNorth.stateName j q ++ "," ++ toString m ++ "]" ++ "]]" ++
    (if nu then "~T" else "~D"), ?_⟩
  dsimp only [TdmStructuralNorth.lo, TdmStructuralNorth.localLab,
    TdmStructuralNorth.baseLab, TdmStructuralNorth.rawLab,
    TdmStructuralCore.modeSpell, loHead]
  simp only [String.intercalate_cons_cons, String.intercalate_singleton,
    ← String.append_assoc, String.reduceAppend]

/-- All raw internal query constructors are covered, not only north queries. -/
theorem internal_ne_tdm_lo {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g)
    (j : TdmStructuralCore.Pass) (nu : TdmStructuralCore.Mode)
    (q : TdmStructuralCore.Parity) (m : Nat) :
    DelayStructuralSpelling.spell g ≠ TdmStructuralNorth.lo j nu q m := by
  intro h
  obtain ⟨tail, ht⟩ := tdm_lo_head j nu q m
  obtain ⟨mu, p, s, n, rfl⟩ := internal_eq_loHead hq tail (h.trans ht)
  exact north_lo_ne_tdm_lo mu p s n j nu q m h

/-- Recover precisely the LO3 property consumed by the exemption.
No claim about the queried state's identity is needed. -/
theorem internal_eq_dly_lo3 {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (mu : Mode) (p : Parity) (s : DState)
    (h : DelayStructuralSpelling.spell g =
      DelayStructuralNorthSpelling.spell mu (.lo p s 3)) :
    R5DelayCensus0.IsLo3 g := by
  obtain ⟨tail, ht⟩ := dly_lo_head mu p s 3
  obtain ⟨nu, q, t, n, rfl⟩ := internal_eq_loHead hq tail (h.trans ht)
  have hn := lo_index_of_spell_eq nu mu q p t s n 3 h
  subst n
  exact ⟨nu, q, t, rfl⟩

theorem trv_tdmLaunch_ne {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g)
    (p : Parity) (mu : TravelTrvR5Key.Mode) :
    DelayStructuralSpelling.spell g ≠ TravelTrvR5Route.tdmLaunch p mu := by
  exact internal_ne_tdm_lo hq ⟨0, by decide⟩
    (TravelTrvR5Route.tdmMode mu) (TravelTrvR5Route.boolParity p) 3

/-- The exact old residual field is now a source theorem; in fact its equality
antecedent is impossible. The unused stock input matches the current API. -/
theorem trvTdm_source (g : Label) (p : Parity)
    (mu : TravelTrvR5Key.Mode)
    (hq : InternalReceiverQuery zp g) (_hst : R5DelaySpellFacts.StockLabel g)
    (h : DelayStructuralSpelling.spell g = TravelTrvR5Route.tdmLaunch p mu) :
    R5DelayCensus0.IsLo3 g :=
  False.elim (trv_tdmLaunch_ne hq p mu h)

/-- All eleven source launch branches remain. Only the two real DELAY branches
can match; their LO index is reflected without SpellFacts.north_pre. -/
theorem trv_launch_lo3_source {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (q : Parity) (k : TravelTrvR5Key.Key)
    (h : DelayStructuralSpelling.spell g = TravelTrvR5Route.nextLaunch q k) :
    R5DelayCensus0.IsLo3 g := by
  have hcl : ∀ s : String, DelayStructuralSpelling.spell g ≠ s ++ "]" :=
    fun s => DelayStructuralOriginBoundary.query_ne_closed_port hq s
  have htrv : ∀ q' mu,
      DelayStructuralSpelling.spell g ≠ TravelTrvR5Route.trvLaunch q' mu := by
    intro q' mu h'
    exact hcl _ (h'.trans (by
      dsimp only [TravelTrvR5Route.trvLaunch, TravelTrvR5Spelling.northPortSpell]
      exact R5DelayCensus0.northBase_closed _))
  have htdn : ∀ q' n,
      DelayStructuralSpelling.spell g ≠ TravelTrvR5Route.tdnLaunch q' n := by
    intro q' n h'
    exact hcl _ (h'.trans (by
      dsimp only [TravelTrvR5Route.tdnLaunch]
      rw [show (",3]]]" : String) = ",3]]" ++ "]" from rfl,
        ← String.append_assoc]))
  have hdly : ∀ q' mu,
      DelayStructuralSpelling.spell g = TravelTrvR5Route.delayLaunch q' mu →
        R5DelayCensus0.IsLo3 g := by
    intro q' mu h'
    exact internal_eq_dly_lo3 hq (TravelTrvR5Route.delayMode mu) q'
      DelayStructuralControl.initial h'
  cases k
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact hdly _ _ h
  · exact hdly _ _ h
  · exact absurd h (trv_tdmLaunch_ne hq _ _)
  · exact absurd h (trv_tdmLaunch_ne hq _ _)
  · exact absurd h (htdn _ _)
  · exact absurd h (htdn _ _)
  · exact absurd h (htdn _ _)

/-- Actual family instantiation: reuse the existing station exclusion and
route handoff theorem. This adds the missing source label classification. -/
theorem trv_internal_receiver_source {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.fibre e
      (some (DelayStructuralSpelling.spell g))) :
    e = zp ∧ R5DelayCensus0.IsLo3 g := by
  rw [DelayStructuralTrvStationExclusion.trv_internal_receiver_iff hq] at ht
  obtain ⟨hrs, hrf⟩ := Family.mem_fibre.mp ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hrs
  obtain ⟨hz, hl⟩ :=
    DelayStructuralTrvRouteExclusion.routeTile_query_handoff i hq hrf
  exact ⟨hz, trv_launch_lo3_source hq _ _ hl⟩


end Tile.Section4.Round3.R5DelayFieldGrammar

namespace Tile.Section4.Round3.R5DelayFieldGrammar

#check @structuralField_ne_foreign
#print axioms structuralField_ne_foreign

#check @north_lo_ne_tdm_lo
#print axioms north_lo_ne_tdm_lo

#check @resetStart_ne_tdm
#print axioms resetStart_ne_tdm

#check @north_lo_ne_q6_lo
#print axioms north_lo_ne_q6_lo

#check @resetStart_ne_q6_resetStart
#print axioms resetStart_ne_q6_resetStart

#check @lo_index_of_spell_eq
#print axioms lo_index_of_spell_eq

#check @trvTdm_source
#print axioms trvTdm_source

#check @trv_internal_receiver_source
#print axioms trv_internal_receiver_source

end Tile.Section4.Round3.R5DelayFieldGrammar
