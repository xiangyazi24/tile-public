/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositPrefixForeign
public import Tile.Construction.Labels.LabelOwnershipCBP
public import Tile.Construction.Select.SpellHead

@[expose] public section


/-! All-face exclusions for the actual SELECT/CBP family. Successful station
lookups retain the namespace of their descriptor before and after placeholder
replacement. Private LFT entries and the invalid-code fallback are retained
as explicit grammar alternatives. The keyed route uses its source Port
constructors, including its bare LFT1.H terminal launch. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositSelectForeign
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositPrefixForeign
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Passes.Cbp.DescriptorFacts

/-- Placeholder replacement cannot start inside the fixed BF0 namespace,
including its delimiter; variable payloads remain unrestricted. -/
theorem template_replacements_native (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (v : String)
    (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar,km,t))
    (hv : nativeSpell? odd l = some v) : Pre "c43-r1-BF0:" v := by
  obtain ⟨rest,hr⟩ := cbpCodebookNamespaced.1 odd l.1 (ar,km,t) ht
  have h0 : NoStartIn "c43-r1-BF0:" "{0}" := by decide
  have h1 : NoStartIn "c43-r1-BF0:" "{1}" := by decide
  rcases nativeSpell_of_template odd l (ar,km,t) v ht hv with
      h | ⟨x,h⟩ | ⟨x,y,h⟩
  · exact ⟨rest, h.trans hr⟩
  · rw [h,hr]
    exact replace_keep _ rest "{0}" x (by decide) h0
  · rw [h,hr]
    obtain ⟨rest0,he⟩ := replace_keep "c43-r1-BF0:" rest "{0}" x (by decide) h0
    rw [he]
    exact replace_keep _ rest0 "{1}" y (by decide) h1

/-- Every successful raw station lookup has the descriptor namespace. This
uses the actual descriptor-array lookup theorem, without reading its rows. -/
theorem native_spell_native (odd : Bool) (l : Tile.Construction.Select.Select.Label)
    (v : String) (hv : nativeSpell? odd l = some v) : CBPNative v := by
  rcases nativeSpell_some odd l v hv with ⟨ar,km,t,ht,_⟩ | ⟨j,hj⟩
  · exact Or.inl (template_replacements_native odd l v ar km t ht hv)
  · exact cbpCodebookNamespaced.2 odd j v hj

/-- A BF side replacement retains its literal B prefix, independently of
all payload and decimal side characters. -/
theorem side_bf_prefix (side : Fin 4) (rest : String) :
    PrefixHead (sideSpell side ("c43-r1-BF0:" ++ rest)) := by
  have he : "c43-r1-BF0:" ++ rest = "c43-r1-BF0" ++ ":" ++ rest := by
    simp only [String.reduceAppend]
  rw [he]
  obtain ⟨r,hr⟩ := side_bf side ":" rest (by decide) (by decide)
  rw [hr]
  q6foreign_prefix_tac

/-- A FUP side replacement retains its literal F prefix. -/
theorem side_fup_prefix (side : Fin 4) (rest : String) :
    PrefixHead (sideSpell side ("c43-r1-FUP0:" ++ rest)) := by
  have he : "c43-r1-FUP0:" ++ rest = "c43-r1-FUP0" ++ (":" ++ rest) := by
    simp only [← String.append_assoc, String.reduceAppend]
  rw [he]
  obtain ⟨r,hr⟩ := side_fup side (":" ++ rest)
  rw [hr]
  q6foreign_prefix_tac

/-- The bare private LFT launch has its actual LFT1.H state prefix. Side
replacement keeps that entire prefix; it is distinct from TRAVEL.H. -/
theorem side_lft_prefix (side : Fin 4) (odd : Bool) :
    PrefixHead (sideSpell side (cbpLft odd)) := by
  cases odd
  · change PrefixHead (sideSpell side
      ("c43-r1-north[north17[base,lo[e,e:kLFT1.H" ++ ",3]]]"))
    obtain ⟨r,hr⟩ := side_keep side
      "c43-r1-north[north17[base,lo[e,e:kLFT1.H" ",3]]]" (by decide) (by decide)
    rw [hr]
    q6foreign_prefix_tac
  · change PrefixHead (sideSpell side
      ("c43-r1-north[north17[base,lo[o,o:kLFT1.H" ++ ",3]]]"))
    obtain ⟨r,hr⟩ := side_keep side
      "c43-r1-north[north17[base,lo[o,o:kLFT1.H" ",3]]]" (by decide) (by decide)
    rw [hr]
    q6foreign_prefix_tac

/-- Side substitution preserves the stronger separating-prefix conclusion
for every constructor of the successful native spelling grammar. -/
theorem native_side_prefix (side : Fin 4) (v : String) (hv : CBPNative v) :
    PrefixHead (sideSpell side v) := by
  rcases hv with ⟨rest,rfl⟩ | ⟨rest,rfl⟩ | rfl | rfl
  · exact side_bf_prefix side rest
  · exact side_fup_prefix side rest
  · exact side_lft_prefix side false
  · exact side_lft_prefix side true

/-- The unguarded getD fallback remains part of the real spelling function.
Its leading tilde survives side replacement, for any invalid code. -/
theorem invalid_side_prefix (side : Fin 4) (code : Nat) :
    PrefixHead (sideSpell side ("~CBP-invalid:" ++ toString code)) := by
  have he : "~CBP-invalid:" ++ toString code =
      "~" ++ ("CBP-invalid:" ++ toString code) := by
    simp only [← String.append_assoc, String.reduceAppend]
  rw [he]
  obtain ⟨r,hr⟩ := side_keep side "~" ("CBP-invalid:" ++ toString code)
    (by decide) (by decide)
  rw [hr]
  q6foreign_prefix_tac

/-- Every station spelling, including failed raw lookups, has a separating
prefix. This is stronger than restricting the result to installed raw codes. -/
theorem station_spell_prefix (side : Fin 4) (raw : Bool × Tile.Construction.Select.Select.Label) :
    PrefixHead (Tile.Construction.Family.SelectSpelling.spell side raw) := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  cases hv : nativeSpell? raw.1 raw.2 with
  | none =>
    rw [Option.getD_none]
    exact invalid_side_prefix side raw.2.1
  | some v =>
    rw [Option.getD_some]
    exact native_side_prefix side v (native_spell_native raw.1 raw.2 v hv)

/-- All ordinary keyed-route ports keep the BF namespace. Its final-launch
constructor has three prefixed states and the explicit bare LFT1.H state. -/
theorem keyed_port_prefix (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (port : Tile.Construction.Family.SelectKeyedRoute.Port) :
    PrefixHead (Tile.Construction.Family.SelectKeyedRoute.spell side parity key port) := by
  have string_toString (s : String) : toString s = s := rfl
  cases port
  case launch =>
    cases key <;> cases parity <;>
      dsimp only [Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell,
        Tile.Construction.Family.SelectKeyedRoute.parityName, Bool.not] <;>
      simp only [string_toString] <;> q6foreign_prefix_tac
  all_goals
    dsimp only [Tile.Construction.Family.SelectKeyedRoute.spell]
    simp only [string_toString]
    q6foreign_prefix_tac

/-- Every real station/elbow face is spelled by the actual source function. -/
theorem station_head (side : Fin 4) :
    FaceHead (Tile.Construction.Family.Select.stationStringFamily side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨raw,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Head.of_prefix (station_spell_prefix side raw)

/-- The keyed route's grammar exposes an actual semantic port, on its
source face, rather than a table index. -/
theorem keyed_head (side : Fin 4) :
    FaceHead (Tile.Construction.Family.SelectKeyedRoute.stringFamily side) := by
  intro i e s h
  obtain ⟨parity,key,port,_,rfl⟩ :=
    Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h
  exact Head.of_prefix (keyed_port_prefix side parity key port)

/-- The complete source union retains both station and keyed-return rows. -/
theorem native_head (side : Fin 4) : FaceHead (Tile.Construction.Family.Select.stringFamily side) :=
  faceHead_union (station_head side) (keyed_head side)

#print axioms template_replacements_native
#print axioms native_spell_native
#print axioms side_bf_prefix
#print axioms side_fup_prefix
#print axioms side_lft_prefix
#print axioms native_side_prefix
#print axioms invalid_side_prefix
#print axioms station_spell_prefix
#print axioms keyed_port_prefix
#print axioms station_head
#print axioms keyed_head
#print axioms native_head
end Tile.Construction.Passes.Delay.DepositSelectForeign
