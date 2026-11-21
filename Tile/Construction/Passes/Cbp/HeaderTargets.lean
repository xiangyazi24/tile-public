/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Platform.StaticContracts
public import Tile.Construction.Passes.Cbp.Keys
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! C2's installed header facts on the CBP option arrays: no option of any
state targets a header index `0..3`, so an installed path that ends at a
header index has empty input, and its endpoint is its own start. The check is
one linear pass over each option array (one Boolean per option); its
soundness lemma is proved once. No raw machine, quotient, closure or state
list is used. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.HeaderTargets
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts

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

end Tile.Construction.Passes.Cbp.HeaderTargets

#print axioms Tile.Construction.Passes.Cbp.HeaderTargets.targetsAboveHeaders_sound
#print axioms Tile.Construction.Passes.Cbp.HeaderTargets.installed_check
#print axioms Tile.Construction.Passes.Cbp.HeaderTargets.edge_target
#print axioms Tile.Construction.Passes.Cbp.HeaderTargets.path_target
#print axioms Tile.Construction.Passes.Cbp.HeaderTargets.header_protected
#check @Tile.Construction.Passes.Cbp.HeaderTargets.edge_target
#check @Tile.Construction.Passes.Cbp.HeaderTargets.header_protected
