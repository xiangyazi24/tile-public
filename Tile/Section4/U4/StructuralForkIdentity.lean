/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5ForkReplacementDesign
public import Tile.Section4.U4.ForkKeySeparation
public import Tile.Section4.U4.Z10BStructuralProbeSemantics
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-! SOURCE_ONLY / UNCOMPILED.
Source pin: 42997d899a7f3e47d021b46c1e96fe0d29b737ac.
Staging dependency: ForkReplacementDesign.lean installed as
Tile/Section4/U4/P5ForkReplacementDesign.lean by the controller only.
This identifies actual structural terminal occurrences; it proves no complete
inventory census, receiver law, execution, or production-model repair.
-/
set_option autoImplicit false

namespace Tile.Section4.U4.P5StructuralForkIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3
open Q6StructuralProbeState Q6StructuralProbeReader Q6StructuralProbeStation
open Z10BStructuralProbeSemantics P5ForkReplacementDesign

/-- The terminal successor determines all six source faces, independently
of the predecessor state or input bit. -/
theorem terminal_fork_physical (p : Parity) (s : State) (b : Bool)
    (hn : (step s b).2 = .done true) :
    physicalSpell (forkTile p s b) = sourceFork p := by
  unfold physicalSpell forkTile
  rw [hn]
  cases p <;> funext d
  all_goals
    rcases d with ⟨k, sign⟩
    fin_cases k <;> cases sign <;> rfl

/-- The actual source generator at any selected occurrence equals the
design's raw source-role fork; repeated source indices are not assumed unique. -/
theorem terminal_gen_physical (i : Q6StructuralProbeFamily.StationIndex)
    (hi : IsTerminalStationRole i) :
    Q6StructuralProbeFamily.stringFamily.gen i = sourceFork i.1.1 := by
  rcases i with ⟨⟨p, s, b⟩, k⟩
  rcases hi with ⟨hk, hn⟩
  change k = finalForkIndex p s b at hk
  subst k
  change physicalSpell
    (Q6StructuralProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩) = _
  rw [stationTile_finalFork]
  exact terminal_fork_physical p s b hn

/-- This is the installed structural station generator, including its
existing side-zero repair, followed by the catalog's actual framing. -/
theorem framed_terminal_gen_eq_oldFork (j : Fin 4)
    (i : Q6StructuralProbeFamily.StationIndex) (hi : IsTerminalStationRole i) :
    FrozenFrames.tile j (Z10BStructuralProbe.stationFamily.gen i) =
      oldFork j i.1.1 := by
  change FrozenFrames.tile j
    (Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i)) = _
  rw [repair_terminal i hi, terminal_gen_physical i hi]
  rfl

/-- Exact deletion classification for a selected structural occurrence.
No assertion is made about the other source components or other families. -/
theorem terminal_deleted_iff (j : Fin 4)
    (i : Q6StructuralProbeFamily.StationIndex) (hi : IsTerminalStationRole i) :
    Delete6 (FrozenFrames.tile j (Z10BStructuralProbe.stationFamily.gen i)) ↔
      j ≠ 2 := by
  rw [framed_terminal_gen_eq_oldFork j i hi, delete6_oldFork_iff]

end Tile.Section4.U4.P5StructuralForkIdentity

#print axioms Tile.Section4.U4.P5StructuralForkIdentity.terminal_fork_physical
#print axioms Tile.Section4.U4.P5StructuralForkIdentity.terminal_gen_physical
#print axioms Tile.Section4.U4.P5StructuralForkIdentity.framed_terminal_gen_eq_oldFork
#print axioms Tile.Section4.U4.P5StructuralForkIdentity.terminal_deleted_iff
