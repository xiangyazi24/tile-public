/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarStaticContracts
public import Tile.Section4.Round3.R5StarCbpKeys
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! C2's installed header facts on the CBP option arrays: no option of any
state targets a header index `0..3`, so an installed path that ends at a
header index has empty input, and its endpoint is its own start. The check is
one linear pass over each option array (one Boolean per option); its
soundness lemma is proved once. No raw machine, quotient, closure or state
list is used. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCbpHeaderTargets
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open R5StarOutgoingSource (cbpData)
open R5StarStaticContracts

/-- Every option of every row has target at least four. -/
def targetsAboveHeaders (rows : List (List (Bool × Nat))) : Bool :=
  rows.all fun row => row.all fun option => decide (4 ≤ option.2)

theorem targetsAboveHeaders_sound (D : Data) (check : targetsAboveHeaders D.optTable = true)
    (state : Nat) (read : Bool) (option : Bool × Nat) (member : option ∈ D.opts state read) :
    4 ≤ option.2 := by
  unfold Data.opts at member
  rw [List.getD_eq_getElem?_getD] at member
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at member
  | some row =>
    simp only [h,Option.getD_some] at member
    have hrow : row ∈ D.optTable := List.mem_iff_getElem?.mpr ⟨_,h⟩
    have hall := List.all_eq_true.mp check row hrow
    exact of_decide_eq_true (List.all_eq_true.mp hall option member)

/-- The linear check on all eight installed tables. -/
theorem installed_check (side : Fin 4) (odd : Bool) :
    targetsAboveHeaders (cbpData side odd).optTable = true := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- **No installed edge targets a header index.** -/
theorem edge_target (side : Fin 4) (odd : Bool) {state next : Nat} {read written : Bool}
    (edge : InstalledCbp.Edge side odd state read written next) : 4 ≤ next :=
  targetsAboveHeaders_sound (cbpData side odd) (installed_check side odd) state read
    (written,next) edge

/-- A nonempty installed path ends above the header indices. -/
theorem path_target (side : Fin 4) (odd : Bool) {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) (nonempty : input ≠ []) :
    4 ≤ finish := by
  induction path with
  | nil => exact absurd rfl nonempty
  | @cons state next finish read written input output edge tail ih =>
    by_cases h : input = []
    · subst h
      cases tail
      exact edge_target side odd edge
    · exact ih h

/-- **Protected headers**: an installed path from a header that ends at any
header index is empty, so it ends at that same header. -/
theorem header_protected (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header)
    {finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd header.index input output finish) (low : finish < 4) :
    input = [] ∧ output = [] ∧ finish = header.index := by
  by_cases empty : input = []
  · subst input
    cases path
    exact ⟨rfl,rfl,rfl⟩
  · exact absurd (path_target side odd path empty) (by omega)

/-- Header indices are distinct, so the protected endpoint names its header. -/
theorem header_index_injective {a b : InstalledCbp.Header} (same : a.index = b.index) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [InstalledCbp.Header.index] at same)

theorem reach_header (side : Fin 4) (odd : Bool) (origin header : InstalledCbp.Header)
    (reach : InstalledCbp.Reach side odd origin header.index) : origin = header := by
  obtain ⟨input,output,path⟩ := reach
  have low : header.index < 4 := by cases header <;> decide
  exact header_index_injective (header_protected side odd origin path low).2.2.symm

end Tile.Section4.Round3.R5StarCbpHeaderTargets

#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.targetsAboveHeaders_sound
#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.installed_check
#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.edge_target
#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.path_target
#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.header_protected
#print axioms Tile.Section4.Round3.R5StarCbpHeaderTargets.reach_header
#check @Tile.Section4.Round3.R5StarCbpHeaderTargets.edge_target
#check @Tile.Section4.Round3.R5StarCbpHeaderTargets.header_protected
#check @Tile.Section4.Round3.R5StarCbpHeaderTargets.reach_header
