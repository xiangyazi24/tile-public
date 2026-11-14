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

theorem north_lo_prefix (p : Parity) (s : State) (n : Nat) :
    ∃ rest : String, northPortSpell (.lo p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")

#print axioms north_lo_prefix

theorem north_ln_prefix (p : Parity) (s : State) (n : Fin 2) :
    ∃ rest : String, northPortSpell (.ln p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]")

#print axioms north_ln_prefix

theorem north_bi_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.bi p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

#print axioms north_bi_prefix

theorem north_cp_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.cp p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

#print axioms north_cp_prefix

theorem north_branch_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.branch p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

#print axioms north_branch_prefix

theorem north_q_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.q p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

#print axioms north_q_prefix

theorem north_d_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.d p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

#print axioms north_d_prefix

theorem north_sa_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.sa p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

#print axioms north_sa_prefix

end Tile.Section4.U4.OddStationPrivateExclusion
