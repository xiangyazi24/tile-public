/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.ResetData
public import Tile.Construction.Prefix.NativeSpell
public import Tile.Construction.FrameZero.Base
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.FrameZero.LabelData
import all Init.Data.Repr

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.LowerMiddle

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section
attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

/-- The original generation parity, converted to the source Bool parity. -/
def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetLowerMid_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerMid p).length = 47 := by
  cases p <;> rfl

theorem sourceLowerMiddle_length :
    (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle).length = 47 := by
  change (Tile.Construction.Prefix.Stitch.points .lowerMiddle).length = 47
  exact Tile.Construction.Prefix.Stitch.reset_path_lengths .lowerMiddle

/-- An occurrence in the original numeric list, with its original row number. -/
def lowerMiddleEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetLowerMid p)[i.val]'(by
    rw [resetLowerMid_length]
    exact i.isLt)

/-- The identical occurrence number in the existing semantic source path. -/
def lowerMiddleIndex (i : Fin 47) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle).length :=
  ⟨i.val, by rw [sourceLowerMiddle_length]; exact i.isLt⟩

def lowerMiddleRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .lowerMiddle (lowerMiddleIndex i)

/-- Original numeric decode, followed by the actual Z10B String dictionary. -/
noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawLowerMiddle (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalTile 3 String :=
  (renderEntry (lowerMiddleEntry p i)).2

/-- The existing source path in the numeric column frame; no geometry replacement. -/
def sourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle)[(lowerMiddleIndex i).val]'
    (lowerMiddleIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (lowerMiddleRole p i))

/-- Ordered occurrence list of this fixed piece only. -/
theorem resetLowerMid_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetLowerMid p =
      (List.finRange 47).map (lowerMiddleEntry p) := by
  cases p <;> rfl

theorem lowerMiddle_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerMiddleEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact original numeric-to-source tile identity. The only numeric case split
is this 47-occurrence piece, its two parities and its six physical faces.
No stock-membership decision or automaton-state enumeration is used.
-/
theorem numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    rawLowerMiddle p i =
      Tile.Construction.Prefix.ProbeResetLN.faces (lowerMiddleRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered identity: positions and all six physical String faces. -/
theorem numeric_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerMid p).map renderEntry =
      (List.finRange 47).map (sourceMove p) := by
  rw [resetLowerMid_entries, List.map_map]
  apply congrArg (fun f : Fin 47 → PhysicalMove 3 String =>
    (List.finRange 47).map f)
  funext i
  exact Prod.ext (lowerMiddle_position p i) (numeric_spell p i)

/-! Serial source support, replacing the west-only blank-zp argument. -/

/-! The exact retained source role and installed physical membership. -/

#print axioms numeric_spell
end
end Tile.Construction.Reset.LowerMiddle
