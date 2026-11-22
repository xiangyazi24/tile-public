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

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section
attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

/-! Original numeric rows and retained Probe reset roles, not WorkingReset. -/

def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetTail_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).length = 14 := by
  cases p <;> rfl

theorem sourceTail_length :
    (Tile.Construction.Prefix.ProbeResetLN.points .tail).length = 13 := by
  change (Tile.Construction.Prefix.Stitch.points .tail).length = 13
  exact Tile.Construction.Prefix.Stitch.reset_path_lengths .tail

theorem resetHead_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).length = 51 := by
  cases p <;> rfl

/-- The PROBE head includes its final launch, unlike the Stitch head. -/
theorem sourceHead_length :
    (Tile.Construction.Prefix.ProbeResetLN.points .head).length = 51 := by
  decide +kernel

def tailEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetTail p)[i.val]'(by
    rw [resetTail_length]
    omega)

def headEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetHead p)[i.val]'(by
    rw [resetHead_length]
    exact i.isLt)

/-- The last tail occurrence is a three-face reset fork. The other fork
is the sole occurrence of the separate resetMfork piece. -/
def forkEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    Tile.Construction.Chain.Chain.Entry :=
  if first then
    (Tile.Construction.Prefix.Q6serGen.resetTail p)[13]'(by
      rw [resetTail_length]
      omega)
  else (Tile.Construction.Prefix.Q6serGen.resetMfork p).headD (0, 0, 0, 0)

def tailIndex (i : Fin 13) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .tail).length :=
  ⟨i.val, by rw [sourceTail_length]; exact i.isLt⟩

def headIndex (i : Fin 51) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .head).length :=
  ⟨i.val, by rw [sourceHead_length]; exact i.isLt⟩

def tailRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .tail (tailIndex i)

def headRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .head (headIndex i)

def forkRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .fork (parityBit p) first

noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawTail (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    PhysicalTile 3 String :=
  (renderEntry (tailEntry p i)).2

noncomputable abbrev rawHead (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    PhysicalTile 3 String :=
  (renderEntry (headEntry p i)).2

noncomputable abbrev rawFork (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    PhysicalTile 3 String :=
  (renderEntry (forkEntry p first)).2

/-- Actual tail source geometry translated east by 31. -/
def tailSourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .tail)[(tailIndex i).val]'
    (tailIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i))

/-- Actual head source geometry translated west by one. -/
def headSourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .head)[(headIndex i).val]'
    (headIndex i).isLt
  (Position.translate (pos (-1) 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i))

/-- Both reset forks have an explicit original numeric cell. -/
def forkSourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    PhysicalMove 3 String :=
  (if first then pos 31 8 5 else pos (-1) 8 5,
    Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first))

theorem resetTail_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem resetMfork_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetMfork p = [forkEntry p false] := by
  cases p <;> rfl

theorem tail_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem numeric_middleFork_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetMfork p).map renderEntry =
      [forkSourceMove p false] := by
  rw [resetMfork_entries, List.map_singleton]
  exact congrArg (fun x => [x])
    (Prod.ext (fork_position p false) (fork_numeric_spell p false))

theorem renderEntry_atE (v : Tile.Construction.Chain.Chain.Cell)
    (e : Tile.Construction.Chain.Chain.Entry) :
    renderEntry (Tile.Construction.Chain.Chain.atE v e) =
      translateMove (Tile.Construction.Chain.Chain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [Tile.Construction.Chain.Chain.dec_atE]
  rfl

theorem numeric_head_source_list_atE (v : Tile.Construction.Chain.Chain.Cell)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.Q6serGen.resetHead p).map (Tile.Construction.Chain.Chain.atE v)).map
        renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
  calc
    _ = ((Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

/-! A serial role has at most two nonblank faces. This prevents any serial
tail/head occurrence from being one of the three-face terminal fork keys. -/

/-! The semantic reset role is retained. This does not assert any frozen
stock equality and never decides membership by a stock enumeration. -/

/-! The two repaired terminal-fork exceptions are excluded BEFORE rewriting
seamSpell. This is required even though all reset source roles are retained. -/

#print axioms tail_numeric_spell
#print axioms head_numeric_spell
#print axioms fork_numeric_spell
#print axioms numeric_tail_source_list
#print axioms numeric_head_source_list
end
end Tile.Construction.Reset.TailHead
