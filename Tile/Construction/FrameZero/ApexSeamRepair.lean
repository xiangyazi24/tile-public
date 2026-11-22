/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ForkKeySeparation
public import Tile.Construction.Probe.FramedStationGuide
public import Tile.Construction.FrameZero.Base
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# P5 production repair, slice S1: the seam fork of each frame

Design: `docs/P5-production-repair.md`. This module is additive; no existing definition changes.

The installed Z10B family in frame `j` contains the side-zero repaired terminal fork
`oldFork j p`. It serves the lane of side `j + 2` (`opp s = s + 2`), but its output carries
`…terminal]#side0@Fj`, while that lane's RACE55 apex head expects `…terminal]#side{j+2}@F2`.

* `seamFork j p = newFork j (j + 2) p` is the earlier draft's replacement in frame `j`. It changes
  only the physical output face.
* `seamRepair j` swaps exactly the two old forks of frame `j` for the two seam forks. In frame 2 it
  is the identity, because `seamFork 2 = oldFork 2`.
* `repairedZ10B j` is the planned catalog family (slice S2). Its stock is the framed base with the
  two old forks of frame `j` replaced by the two seam forks.
* `seamFork_bonds_apexHead`: the seam fork's output label equals the apex head's input label on the
  opposite face. This is the face equality that `R5P5Vacuity.native_nonbonding_faces` refutes for
  the unrepaired native fork.
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The installed terminal fork of frame `j` after the repair (lane of side `j + 2`). -/
def seamFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String := newFork j (j + 2) p

/-- Frame two already carries the side-zero seam: nothing changes there. -/
theorem seamFork_two (p : Bool) : seamFork 2 p = oldFork 2 p :=
  side_zero_unchanged p

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

theorem oldFork_false_ne_true (j : Fin 4) : oldFork j false ≠ oldFork j true := by
  fin_cases j <;> decide +kernel

/-- Frame-`j` catalog repair: replace exactly the two old forks of frame `j`. -/
def seamRepair (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if t = oldFork j true then seamFork j true
  else if t = oldFork j false then seamFork j false
  else t

theorem seamRepair_oldFork (j : Fin 4) (p : Bool) :
    seamRepair j (oldFork j p) = seamFork j p := by
  unfold seamRepair
  cases p
  · rw [if_neg (oldFork_false_ne_true j), if_pos rfl]
  · rw [if_pos rfl]

theorem seamRepair_of_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (h1 : t ≠ oldFork j true) (h2 : t ≠ oldFork j false) : seamRepair j t = t := by
  unfold seamRepair
  rw [if_neg h1, if_neg h2]

/-! ## The bond with the RACE55 apex head -/

/-- The first tile of the RACE55 apex route of side `s`, in the installed frame 2.
This is `Tile.Construction.Intake.TailConcrete.apexTile s par 0` by definition. -/
def apexHead (s : Fin 4) (par : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s, .apex par 0))

/-- The seam fork of the lane of side `s` (installed in frame `s + 2`) sends `seamLabel s p`
across its output face, and the apex head of the same side and parity carries exactly that
label on the opposite face. Four sides × two parities, decided by the kernel. -/
theorem seamFork_bonds_apexHead (s : Fin 4) (p : Bool) :
    seamFork (s + 2) p (outputDir (s + 2)) = some (seamLabel s p) ∧
      apexHead s p (outputDir (s + 2)).opposite = some (seamLabel s p) := by
  fin_cases s <;> cases p <;> decide +kernel

/-! ## The repaired catalog family (slice S2 target) -/

theorem oldFork_mem_framed_base (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (Tile.Construction.Frames.Frozen.family j Z10BStructural.base).stock := by
  have h := Tile.Construction.Probe.P5FramedStationGuide.oldFork_mem_framed_station j p
  rw [Tile.Construction.Frames.Frozen.stock_family] at h ⊢
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨u, ?_, hut⟩
  rw [Z10BStructural.mem_base_stock]
  refine Or.inr (Or.inr ?_)
  rw [Tile.Construction.FrameZero.Core.mem_core_stock]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))

end Tile.Construction.FrameZero.ApexSeamRepair

#print axioms Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead
