/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositQ6Foreign
public import Tile.Section4.U4.R5LabelOwnershipCBP
public import Tile.Section4.U4.SelectSpellHead

@[expose] public section


/-! All-face exclusions for the actual SELECT/CBP family. Successful station
lookups retain the namespace of their descriptor before and after placeholder
replacement. Private LFT entries and the invalid-code fallback are retained
as explicit grammar alternatives. The keyed route uses its source Port
constructors, including its bare LFT1.H terminal launch. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositSelectForeign
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.Round3
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayDepositQ6Foreign
open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.U4.SelectStoreSpelling
open Tile.Section4.U4.CBPDescriptorFacts

/-- Placeholder replacement cannot start inside the fixed BF0 namespace,
including its delimiter; variable payloads remain unrestricted. -/
theorem template_replacements_native (odd : Bool)
    (l : PassDriverSelect.Label) (v : String)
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
theorem native_spell_native (odd : Bool) (l : PassDriverSelect.Label)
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
theorem station_spell_prefix (side : Fin 4) (raw : Bool × PassDriverSelect.Label) :
    PrefixHead (FamilySelectSpelling.spell side raw) := by
  unfold FamilySelectSpelling.spell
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
    (key : FamilySelectKeyedRouteStructural.Key)
    (port : FamilySelectKeyedRouteStructural.Port) :
    PrefixHead (FamilySelectKeyedRouteStructural.spell side parity key port) := by
  have string_toString (s : String) : toString s = s := rfl
  cases port
  case launch =>
    cases key <;> cases parity <;>
      dsimp only [FamilySelectKeyedRouteStructural.spell,
        FamilySelectKeyedRouteStructural.launchSpell,
        FamilySelectKeyedRouteStructural.parityName, Bool.not] <;>
      simp only [string_toString] <;> q6foreign_prefix_tac
  all_goals
    dsimp only [FamilySelectKeyedRouteStructural.spell]
    simp only [string_toString]
    q6foreign_prefix_tac

/-- Every real station/elbow face is spelled by the actual source function. -/
theorem station_head (side : Fin 4) :
    FaceHead (FamilySelect.stationStringFamily side) := by
  intro i e s h
  change ((CBPElbow.cbp side).gen i e).map
    (FamilySelectSpelling.spell side) = some s at h
  obtain ⟨raw,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Head.of_prefix (station_spell_prefix side raw)

/-- The keyed route's grammar exposes an actual semantic port, on its
source face, rather than a table index. -/
theorem keyed_head (side : Fin 4) :
    FaceHead (FamilySelectKeyedRouteStructural.stringFamily side) := by
  intro i e s h
  obtain ⟨parity,key,port,_,rfl⟩ :=
    FamilySelectKeyedRouteStructural.stringFamily_faceLabelsIn side i e s h
  exact Head.of_prefix (keyed_port_prefix side parity key port)

/-- The complete source union retains both station and keyed-return rows. -/
theorem native_head (side : Fin 4) : FaceHead (FamilySelect.stringFamily side) :=
  faceHead_union (station_head side) (keyed_head side)

/-- No actual physical SELECT face is a rendered DELAY reset, continuing
tail, deposit excursion or gate query. The registered CBP frame is retained. -/
theorem select_face_ne (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilySelect.physicalFamily side).stock)
    (e : Direction 3) (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    t e ≠ some (FamilyF0DelayTagged.render (g,j)) := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  intro h
  exact (framed_head _ (native_head side) (CBPElbow.cbpFrameIndex side) i e _ h).ne_query
    (foreign_query_rendered μ p g hg j) rfl

/-- The actual pre-P5 catalog entry has precisely the same physical-family
exclusion, with no additional station-validity or noncollision premise. -/
theorem cbp_face_ne (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.cbp side)).stock)
    (e : Direction 3) (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    t e ≠ some (FamilyF0DelayTagged.render (g,j)) := by
  change t ∈ (FamilySelect.physicalFamily side).stock at ht
  exact select_face_ne side t ht e μ p g hg j

#check @select_face_ne
#check @cbp_face_ne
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
#print axioms select_face_ne
#print axioms cbp_face_ne
end Tile.Section4.U4.DelayDepositSelectForeign
