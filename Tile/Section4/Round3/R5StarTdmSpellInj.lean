/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmStationRef

/-!
# The TDM station spelling, transported to the TDN spelling

A non-shear TDM station label is a TDN station label with the pass token `TDM.` (and the key
`TDM`) in place of `TDN.` (`TDN`), followed by the mode suffix `~D`/`~T`.  With `phi` the
character map `M ↦ N` (no other `M` occurs in a TDM station label):

* **`phi_spellM`**: `(spellM jm μ p b l).toList.map phi = (spellN jm p b l).toList ++ modeStr μ`
  for every non-shear local label `l` (the TDM pass `jm` read as a TDN pass).

Hence equal TDM station labels have equal modes and equal TDN spellings, and the TDN station
spelling is injective on canonical labels (`R5SpellFaithful3.spellN_inj`).  `RecvM L d`: `L` is
the TDM spelling of a canonical TDN-reference label received on `d`;
**`recvM_functional`**.

No `sorry`, `axiom` or `native_decide`; `decide` only on characters and literal heads.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmSpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore (Pass Mode)
open Tile.Section4.Round3.R5Lift1J (LL)
open Tile.Section4.Round3.R5TdnStructJ (GLab spellG spellN dirG)
open Tile.Section4.Round3.R5StarTdmStationRef (spellM spellBaseM)
open Tile.Section4.Round3.R5StarFOrientCore (Functional)

/-- The character map `M ↦ N`. -/
def phi (c : Char) : Char := if c = 'M' then 'N' else c

theorem phi_digits (n : ℕ) : (Nat.toDigits 10 n).map phi = Nat.toDigits 10 n := by
  have h : ∀ c ∈ Nat.toDigits 10 n, phi c = c := by
    intro c hc
    have hd := R5SpellFaithful.digits_isDigit n c hc
    unfold phi
    split_ifs with hm
    · subst hm; exact absurd hd (by decide)
    · rfl
  exact (List.map_congr_left h).trans (List.map_id' _)

theorem phi_bit (v : Bool) :
    (if v = true then "1" else "0").toList.map phi = (if v = true then "1" else "0").toList := by
  cases v <;> decide

theorem phi_store (e : LiftLft1R5Spelling.StoreEdge) :
    (LiftLft1R5Spelling.storeEdgeSpell e).toList.map phi =
      (LiftLft1R5Spelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem phi_inout (o : Bool) :
    (if o = true then "out" else "in").toList.map phi = (if o = true then "out" else "in").toList := by
  cases o <;> decide

theorem pass_lt (x : Pass) : x.val < 11 := by omega

/-- A TDM pass read as a TDN pass. -/
def castP (jm : Pass) : Tile.Section4.U4.TdnStructuralCore.Pass := ⟨jm.val, by omega⟩

/-- The mode suffix. -/
def modeStr (μ : Mode) : String := if μ then "~T" else "~D"

/-- Not a shear or missing label. -/
def NS : LL → Prop
  | .shear _ _ => False
  | .missing => False
  | _ => True

/-- Unfold both spellings of one constructor and compare them character by character. -/
local syntax "tdm_phi" ident ident ident : tactic
macro_rules
  | `(tactic| tdm_phi $p:ident $b:ident $μ:ident) => `(tactic| (
    dsimp only [spellM, spellBaseM, spellN, R5TdnStructJ.spellBase, modeStr,
      TdmStructuralNorth.lo, TdmStructuralNorth.localLab, TdmStructuralNorth.transitionLab,
      TdmStructuralNorth.transitionFields, TdmStructuralNorth.bridgeLab, TdmStructuralNorth.sa,
      TdmStructuralNorth.baseLab, TdmStructuralNorth.rawLab, TdmStructuralNorth.stateName,
      TdmStructuralNorth.bitName, TdmStructuralCore.modeSpell, TdmStructuralCore.passName,
      TdmStructuralCore.parityName, TdmStructuralCore.guidePortSpell,
      TdmStructuralForkFamily.resetStartForkSpelling,
      Tile.Section4.U4.TdnStructuralCore.lo, Tile.Section4.U4.TdnStructuralCore.northBase,
      Tile.Section4.U4.TdnStructuralCore.stateName, Tile.Section4.U4.TdnStructuralCore.passName,
      Tile.Section4.U4.TdnStructuralCore.parityName, Tile.Section4.U4.TdnStructuralCore.bitName,
      Tile.Section4.U4.TdnStructuralCore.guideIn, Tile.Section4.U4.TdnStructuralCore.guideEdge,
      Tile.Section4.U4.TdnStructuralCore.guideFork, Tile.Section4.U4.TdnStructuralCore.resetStart,
      Tile.Section4.U4.TdnStructuralCore.keyName,
      Tile.Section4.U4.TdnStructuralStation.localLab,
      Tile.Section4.U4.TdnStructuralStation.transitionLab,
      Tile.Section4.U4.TdnStructuralStation.transitionFields,
      Tile.Section4.U4.TdnStructuralStation.bridgeLab, Tile.Section4.U4.TdnStructuralStation.sa,
      Tile.Section4.U4.TdnStructuralStation.baseLab, Tile.Section4.U4.TdnStructuralStation.rawLab,
      R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
      R5SpellFaithful.intercalate4, R5SpellFaithful3.intercalate5, R5SpellFaithful3.intercalate6,
      R5SpellFaithful3.intercalate7, castP]
    cases $p:ident <;> cases $b:ident <;> cases $μ:ident <;>
      simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt]))

theorem phi_lo (jm : Pass) (μ : Mode) (p b : Bool) (nxt : Bool) (n : ℕ) :
    (spellM jm μ p b (.lo nxt n)).toList.map phi =
      (spellN (castP jm) p b (.lo nxt n)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_ln (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.ln e)).toList.map phi =
      (spellN (castP jm) p b (.ln e)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_bi (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.bi)).toList.map phi =
      (spellN (castP jm) p b (.bi)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_cp (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.cp)).toList.map phi =
      (spellN (castP jm) p b (.cp)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_branch (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.branch v)).toList.map phi =
      (spellN (castP jm) p b (.branch v)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_q (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.q v)).toList.map phi =
      (spellN (castP jm) p b (.q v)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_d (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.d v)).toList.map phi =
      (spellN (castP jm) p b (.d v)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_sa (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.sa v)).toList.map phi =
      (spellN (castP jm) p b (.sa v)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_store' (jm : Pass) (μ : Mode) (p b : Bool) (e : LiftLft1R5Spelling.StoreEdge) :
    (spellM jm μ p b (.store e)).toList.map phi =
      (spellN (castP jm) p b (.store e)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_northPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.northPath k)).toList.map phi =
      (spellN (castP jm) p b (.northPath k)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_evenJog (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenJog e)).toList.map phi =
      (spellN (castP jm) p b (.evenJog e)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_evenDrop (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenDrop e)).toList.map phi =
      (spellN (castP jm) p b (.evenDrop e)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_oddRepair (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.oddRepair k)).toList.map phi =
      (spellN (castP jm) p b (.oddRepair k)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_returnPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.returnPath k)).toList.map phi =
      (spellN (castP jm) p b (.returnPath k)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_bridge (jm : Pass) (μ : Mode) (p b : Bool) (k : Fin 2) (o : Bool) :
    (spellM jm μ p b (.bridge k o)).toList.map phi =
      (spellN (castP jm) p b (.bridge k o)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_guideIn (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .entrance)).toList.map phi =
      (spellN (castP jm) p b (.guide .entrance)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_guideEdge (jm : Pass) (μ : Mode) (p b : Bool) (i : Fin 62) :
    (spellM jm μ p b (.guide (.edge i))).toList.map phi =
      (spellN (castP jm) p b (.guide (.edge i))).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_guideFork (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .fork)).toList.map phi =
      (spellN (castP jm) p b (.guide .fork)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_reset (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.reset)).toList.map phi =
      (spellN (castP jm) p b (.reset)).toList ++ (modeStr μ).toList := by
  tdm_phi p b μ

theorem phi_spellM (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : NS l) :
    (spellM jm μ p b l).toList.map phi =
      (spellN (castP jm) p b l).toList ++ (modeStr μ).toList := by
  cases l with
  | shear l k => exact hl.elim
  | missing => exact hl.elim
  | lo nxt n => exact phi_lo jm μ p b nxt n
  | ln e => exact phi_ln jm μ p b e
  | bi => exact phi_bi jm μ p b
  | cp => exact phi_cp jm μ p b
  | branch v => exact phi_branch jm μ p b v
  | q v => exact phi_q jm μ p b v
  | d v => exact phi_d jm μ p b v
  | sa v => exact phi_sa jm μ p b v
  | store e => exact phi_store' jm μ p b e
  | northPath k => exact phi_northPath jm μ p b k
  | evenJog e => exact phi_evenJog jm μ p b e
  | evenDrop e => exact phi_evenDrop jm μ p b e
  | oddRepair k => exact phi_oddRepair jm μ p b k
  | returnPath k => exact phi_returnPath jm μ p b k
  | bridge k o => exact phi_bridge jm μ p b k o
  | guide g =>
    cases g with
    | entrance => exact phi_guideIn jm μ p b
    | edge i => exact phi_guideEdge jm μ p b i
    | fork => exact phi_guideFork jm μ p b
  | reset => exact phi_reset jm μ p b

end Tile.Section4.Round3.R5StarTdmSpellInj

#print axioms Tile.Section4.Round3.R5StarTdmSpellInj.phi_spellM
