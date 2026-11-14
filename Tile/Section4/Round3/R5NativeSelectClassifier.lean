/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SelectStructuralDecoder
public import Tile.Section4.U4.FrozenFrames
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Source SELECT commit constructors on the installed String alphabet

The station index is geometric, so both source parity leaves are admitted at
all station indices. Odd commit slots use the post-elbow `saKind`, including
the store bond moved to the upward face. Rendering uses the same fixed frame
and label map as `FamilySelect.physicalFamily`.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.ATAM Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect

/-- Unmodified source data; the odd commit kind is transformed separately. -/
def selectData (d : Fin 4) (odd : Bool) : Data :=
  if odd then FamilySelect.oddData d else FamilySelect.evenData d

/-- Actual read-zero commit kind, after the odd source elbow rewrite. -/
def commitKind (d : Fin 4) (odd bp : Bool) : Kind :=
  if odd then CBPElbow.saKind ((selectData d odd).choiceKind false bp)
  else (selectData d odd).choiceKind false bp

/-- Source commit tile with the row's source and target parameters. -/
def commitTile (d : Fin 4) (odd bp : Bool) (r : Row) : PTile :=
  (selectData d odd).tile (commitKind d odd bp) r

/-- Renderer used by the installed source station family. -/
def renderSelect (d : Fin 4) (odd : Bool) (t : PTile) : TileType 3 (GluePort String) :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex d)
    (GlueLift.liftTile (fun l => FamilySelectSpelling.spell d (odd, l)) t)

/-- A physical commit source leaf, admitting both installed parities. -/
def renderedCommit (d : Fin 4) (odd bp : Bool) (r : Row) : TileType 3 (GluePort String) :=
  renderSelect d odd (commitTile d odd bp r)

/-- Read-zero, write-one source commits. The station number selects a cell,
not a parity or a different family of tile types. -/
def IsTake (d : Fin 4) (_k : Nat) (t : TileType 3 (GluePort String)) : Prop :=
  ∃ (odd : Bool) (r : Row), t = renderedCommit d odd true r

/-- Read-zero, write-zero source commits at every geometric station. -/
def IsPass (d : Fin 4) (_k : Nat) (t : TileType 3 (GluePort String)) : Prop :=
  ∃ (odd : Bool) (r : Row), t = renderedCommit d odd false r

/-- The source store class on the upward face after the elbow rewrite. -/
def storeClass (odd bp : Bool) : Nat :=
  if odd then (if bp then 194 else 116) else (if bp then 184 else 112)

/-- Constructor reduction exposes only the commit face; neither rows nor
stock nor source labels are evaluated. -/
theorem commitTile_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    commitTile d odd bp r zp = some (storeClass odd bp, [r.s, r.t]) := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

/-- The read-zero odd constructor really occurs in the elbowed source shape. -/
theorem odd_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0, commitKind d true bp, Mode.choice) : Slot) ∈
      (FamilySelect.oddData d).elbow.slots false bp :=
  R5SelectStructuralDecoder.odd_elbow_commit_mem d bp

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((FamilySelect.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

/-- Both installed parity leaves use the same two source parameters on the
station entry face, while the source parity changes its class. -/
theorem commitTile_entry (d : Fin 4) (odd bp : Bool) (r : Row) :
    commitTile d odd bp r xp = some ((if odd then 105 else 101), [r.s]) := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

/-- Before String spelling, both parity leaves retain the written bit in
an upward store class. This uses only four constructor classes. -/
theorem commitTile_bit_unique (d : Fin 4) (odd odd' bp bp' : Bool) (r r' : Row)
    (h : commitTile d odd bp r = commitTile d odd' bp' r') : bp = bp' := by
  have hu := congrFun h zp
  rw [commitTile_up, commitTile_up] at hu
  have hc := congrArg (fun x : Option Label => x.map Prod.fst) hu
  cases odd <;> cases odd' <;> cases bp <;> cases bp' <;>
    simp_all [storeClass]

/-- Equality of physical commits forces equality of their unframed upward
store spellings. Fixed-frame cancellation avoids computing any frame matrix. -/
theorem renderedCommit_store_eq (d : Fin 4) (odd odd' bp bp' : Bool) (r r' : Row)
    (h : renderedCommit d odd bp r = renderedCommit d odd' bp' r') :
    FamilySelectSpelling.spell d (odd, (storeClass odd bp, [r.s, r.t])) =
      FamilySelectSpelling.spell d (odd', (storeClass odd' bp', [r'.s, r'.t])) := by
  have he := FrozenFrames.tile_injective (CBPElbow.cbpFrameIndex d) h
  have hu := congrFun he zp
  change (commitTile d odd bp r zp).map
      (fun l => FamilySelectSpelling.spell d (odd, l)) =
    (commitTile d odd' bp' r' zp).map
      (fun l => FamilySelectSpelling.spell d (odd', l)) at hu
  rw [commitTile_up, commitTile_up] at hu
  exact Option.some.inj hu

/-- Equality also preserves the spelled station entry label. This recovers
the source-state payload before comparing the written-bit store fields. -/
theorem renderedCommit_entry_eq (d : Fin 4) (odd odd' bp bp' : Bool) (r r' : Row)
    (h : renderedCommit d odd bp r = renderedCommit d odd' bp' r') :
    FamilySelectSpelling.spell d (odd, ((if odd then 105 else 101), [r.s])) =
      FamilySelectSpelling.spell d (odd', ((if odd' then 105 else 101), [r'.s])) := by
  have he := FrozenFrames.tile_injective (CBPElbow.cbpFrameIndex d) h
  have hu := congrFun he xp
  change (commitTile d odd bp r xp).map
      (fun l => FamilySelectSpelling.spell d (odd, l)) =
    (commitTile d odd' bp' r' xp).map
      (fun l => FamilySelectSpelling.spell d (odd', l)) at hu
  rw [commitTile_entry, commitTile_entry] at hu
  exact Option.some.inj hu

/-- The recipe rotates only horizontally, so the actual upward commit
face retains its source store spelling with the fixed frame suffix. -/
theorem renderedCommit_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit d odd bp r zp =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex d)
        (FamilySelectSpelling.spell d (odd, (storeClass odd bp, [r.s,r.t])))) := by
  have hz : (FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  unfold renderedCommit renderSelect
  rw [FrozenFrames.tile_apply, hz, GlueLift.liftTile_apply, commitTile_up]
  rfl

end Tile.Section4.Round3.R5NativeSelectClassifier

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.commitTile_up
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.odd_commit_mem
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.commitTile_bit_unique

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.renderedCommit_store_eq

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.even_commit_getElem
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.commitTile_entry

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.renderedCommit_entry_eq

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.renderedCommit_up
