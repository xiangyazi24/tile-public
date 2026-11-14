/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Per-constructor facts for the actual Q6 odd-station serializer. -/
module
public import Tile.Section4.U4.OddStationNorthBase

@[expose] public section

set_option autoImplicit false
namespace Tile.Section4.U4.OddStationPrivateExclusion
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

theorem north_store_prefix (tr : Transition) (edge : StoreEdge) :
    ∃ rest : String, northPortSpell (.store tr edge) = "c43-r1-n" ++ rest := by
  cases edge with
  | saSa2 => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sa2" ++ "]")
  | saSb => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sb" ++ "]")
  | sbSc => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sb-sc" ++ "]")

#print axioms north_store_prefix

theorem north_northPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.northPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

#print axioms north_northPath_prefix

theorem north_evenJog_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenJog tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

#print axioms north_evenJog_prefix

theorem north_evenDrop_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenDrop tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

#print axioms north_evenDrop_prefix

theorem north_oddRepair_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.oddRepair tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

#print axioms north_oddRepair_prefix

theorem north_returnPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.returnPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

#print axioms north_returnPath_prefix

theorem north_bridge_prefix (tr : Transition) (number : Fin 2) (outgoing : Bool) :
    ∃ rest : String, northPortSpell (.bridge tr number outgoing) = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]", ?_⟩
  change "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]" = _
  rw [show ("c43-r1-north[north17[bridge," : String) =
    "c43-r1-n" ++ "orth[north17[bridge," from rfl]
  simp only [String.append_assoc]

#print axioms north_bridge_prefix

end Tile.Section4.U4.OddStationPrivateExclusion
