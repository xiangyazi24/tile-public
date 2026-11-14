/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Per-constructor facts for the actual Q6 odd-station serializer. -/
module
public import Tile.Section4.U4.OddStationNorthInputGrammar
public import Tile.Section4.U4.OddStationNorthTransitionGrammar

@[expose] public section

set_option autoImplicit false
namespace Tile.Section4.U4.OddStationPrivateExclusion
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

#print axioms northPortSpell_prefix

end Tile.Section4.U4.OddStationPrivateExclusion
