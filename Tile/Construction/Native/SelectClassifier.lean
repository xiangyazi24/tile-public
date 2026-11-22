/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Decoder
public import Tile.Construction.Frames.Frozen
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Source SELECT commit constructors on the installed String alphabet

The station index is geometric, so both source parity leaves are admitted at
all station indices. Odd commit slots use the post-elbow `saKind`, including
the store bond moved to the upward face. Rendering uses the same fixed frame
and label map as `Tile.Construction.Family.Select.physicalFamily`.
-/
set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier
open Tile.ATAM
open Tile.Construction.Select.Select

/-- Unmodified source data; the odd commit kind is transformed separately. -/
def selectData (d : Fin 4) (odd : Bool) : Data :=
  if odd then Tile.Construction.Family.Select.oddData d else
                  Tile.Construction.Family.Select.evenData d

/-- Actual read-zero commit kind, after the odd source elbow rewrite. -/
def commitKind (d : Fin 4) (odd bp : Bool) : Kind :=
  if odd then Tile.Construction.Passes.Cbp.Elbow.saKind ((selectData d odd).choiceKind false bp)
  else (selectData d odd).choiceKind false bp

/-- Source commit tile with the row's source and target parameters. -/
def commitTile (d : Fin 4) (odd bp : Bool) (r : Row) : PTile :=
  (selectData d odd).tile (commitKind d odd bp) r

/-- Renderer used by the installed source station family. -/
def renderSelect (d : Fin 4) (odd : Bool) (t : PTile) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell d (odd, l)) t)

/-- A physical commit source leaf, admitting both installed parities. -/
def renderedCommit (d : Fin 4) (odd bp : Bool) (r : Row) : TileType 3 (GluePort String) :=
  renderSelect d odd (commitTile d odd bp r)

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
      (Tile.Construction.Family.Select.oddData d).elbow.slots false bp :=
  Tile.Construction.Select.Decoder.odd_elbow_commit_mem d bp

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

/-- The recipe rotates only horizontally, so the actual upward commit
face retains its source store spelling with the fixed frame suffix. -/
theorem renderedCommit_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit d odd bp r zp =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          d)
        (Tile.Construction.Family.SelectSpelling.spell d (odd,
            (storeClass odd bp, [r.s,r.t])))) := by
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  unfold renderedCommit renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply, commitTile_up]
  rfl

end Tile.Construction.Native.SelectClassifier

#print axioms Tile.Construction.Native.SelectClassifier.commitTile_up
#print axioms Tile.Construction.Native.SelectClassifier.odd_commit_mem

#print axioms Tile.Construction.Native.SelectClassifier.even_commit_getElem

#print axioms Tile.Construction.Native.SelectClassifier.renderedCommit_up
