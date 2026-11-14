/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationClosure

/-!
# The ORIGIN gate's odd SELECT child

The child is the index-zero LU occurrence of the actual odd SELECT row
`rowOf 3 false false`. The elbow rewrite preserves this head because its
negative-x face is blank.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationGateChild

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect
open R5NativeSelectClassifier (renderSelect)

attribute [local irreducible] Data.stock Data.rows

/-- A head with a blank negative-x face cannot start a store rewrite. -/
theorem elbowSlots_head_slot (xs : List Slot) (x : Slot)
    (hx : xs.head? = some x) (hxm : x.2.1.fxm = none) :
    (CBPElbow.elbowSlots xs)[0]? = some x := by
  cases xs with
  | nil => cases hx
  | cons a rest =>
      have ha : a = x := Option.some.inj hx
      subst a
      cases rest with
      | nil => rfl
      | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c rest =>
              have hm : CBPElbow.storeMatch x b c = false := by
                simp [CBPElbow.storeMatch, hxm]
              rw [CBPElbow.elbowSlots, hm] <;> rfl

/-- The original LU is still the index-zero slot after the elbow rewrite. -/
theorem head_slot (side : Fin 4) (b bp : Bool) :
    ((FamilySelect.oddData side).elbow.slots b bp)[0]? =
      some ((pos (-1) 1 1, (FamilySelect.oddData side).luKind,
        Mode.plain) : Slot) := by
  change
    (CBPElbow.elbowSlots ((FamilySelect.oddData side).slots b bp))[0]? = _
  apply elbowSlots_head_slot
  · exact (R5OddAlignSourceInverse.odd_wf side).head b bp
  · change (FamilySelect.oddData side).luKind.fxm = none
    rw [R5OddAlignSourceInverse.odd_luKind_same] <;> rfl

/-- The ORIGIN gate's child is an existing odd SELECT source on input zm. -/
theorem gateChildOpen : R5StarOrientationClosure.GateChildOpen := by
  intro side
  let D : Data := FamilySelect.oddData side
  let r : Row := D.rowOf 3 false false
  have hs : 3 < D.n := by
    fin_cases side <;> change 3 < 2904 <;> omega
  have hr : r ∈ D.elbow.rows := by
    rw [CBPElbow.rows_elbow]
    exact (R5OddAlignSourceInverse.odd_wf side).rowOf_mem 3 hs false false
  have h0 : (D.elbow.slots r.b r.bp)[0]? =
      some ((pos (-1) 1 1, D.luKind, Mode.plain) : Slot) :=
    head_slot side r.b r.bp
  let o : R5StarOrientationOddsel.OddOccurrence side :=
    ⟨r, hr, 0, (pos (-1) 1 1, D.luKind, Mode.plain), h0⟩
  refine ⟨.station side o, ?_, ?_⟩
  · change renderSelect side true (D.elbow.tile D.luKind r) =
      renderSelect side true (D.luTile 3)
    apply congrArg (renderSelect side true)
    change D.tile D.luKind r = D.luTile 3
    exact (R5OddAlignSourceInverse.odd_wf side).tile_lu r
  · change R5SelExhaustion.σk side o.sourcePred = zm
    rw [o.sourcePred_zero rfl]
    exact R5StarOrientationKeyedChildren.σk_zm side

end Tile.Section4.Round3.R5StarOrientationGateChild

#print axioms Tile.Section4.Round3.R5StarOrientationGateChild.elbowSlots_head_slot
#print axioms Tile.Section4.Round3.R5StarOrientationGateChild.head_slot
#print axioms Tile.Section4.Round3.R5StarOrientationGateChild.gateChildOpen
