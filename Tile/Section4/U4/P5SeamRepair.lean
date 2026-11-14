/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.ForkKeySeparation
public import Tile.Section4.U4.FramedStationGuide
public import Tile.Section4.U4.Z10BStructuralBase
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

* `seamFork j p = newFork j (j + 2) p` is the earlier draft's replacement in frame `j`. It changes only the
  physical output face.
* `seamRepair j` swaps exactly the two old forks of frame `j` for the two seam forks. In frame 2 it
  is the identity, because `seamFork 2 = oldFork 2`.
* `repairedZ10B j` is the planned catalog family (slice S2). Its stock is the framed base with the
  two old forks of frame `j` replaced by the two seam forks.
* `seamFork_bonds_apexHead`: the seam fork's output label equals the apex head's input label on the
  opposite face. This is the face equality that `R5P5Vacuity.native_nonbonding_faces` refutes for the
  unrepaired native fork.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.P5SeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5ForkReplacementDesign

/-- The installed terminal fork of frame `j` after the repair (lane of side `j + 2`). -/
def seamFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String := newFork j (j + 2) p

theorem seamFork_eq_newKey (s : Fin 4) (p : Bool) : seamFork (s + 2) p = newKey s p := by
  have h : s + 2 + 2 = s := by fin_cases s <;> rfl
  simp only [seamFork, newKey, h]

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

/-- Outside frame two, no seam fork is an old fork. -/
theorem seamFork_ne_oldFork (j : Fin 4) (p q : Bool) (hj : j ≠ 2) :
    seamFork j p ≠ oldFork j q := by
  fin_cases j <;> cases p <;> cases q
  all_goals first | exact absurd rfl hj | decide +kernel

theorem seamFork_injective (j : Fin 4) (p q : Bool) (h : seamFork j p = seamFork j q) :
    p = q := by
  cases p <;> cases q
  · rfl
  · exact absurd h (by fin_cases j <;> decide +kernel)
  · exact absurd h (by fin_cases j <;> decide +kernel)
  · rfl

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

theorem seamRepair_two (t : PhysicalTile 3 String) : seamRepair 2 t = t := by
  by_cases h1 : t = oldFork 2 true
  · subst h1
    rw [seamRepair_oldFork, seamFork_two]
  · by_cases h2 : t = oldFork 2 false
    · subst h2
      rw [seamRepair_oldFork, seamFork_two]
    · exact seamRepair_of_ne 2 t h1 h2

/-! ## The bond with the RACE55 apex head -/

/-- The first tile of the RACE55 apex route of side `s`, in the installed frame 2.
This is `R5IntakeTailConcrete.apexTile s par 0` by definition. -/
def apexHead (s : Fin 4) (par : Bool) : PhysicalTile 3 String :=
  FrozenFrames.tile 2 (Race55Source.stringFamily.gen (s, .apex par 0))

/-- The seam fork of the lane of side `s` (installed in frame `s + 2`) sends `seamLabel s p`
across its output face, and the apex head of the same side and parity carries exactly that
label on the opposite face. Four sides × two parities, decided by the kernel. -/
theorem seamFork_bonds_apexHead (s : Fin 4) (p : Bool) :
    seamFork (s + 2) p (outputDir (s + 2)) = some (seamLabel s p) ∧
      apexHead s p (outputDir (s + 2)).opposite = some (seamLabel s p) := by
  fin_cases s <;> cases p <;> decide +kernel

/-! ## The repaired catalog family (slice S2 target) -/

/-- The planned installed Z10B family of frame `j`. -/
def repairedZ10B (j : Fin 4) : Family String :=
  (FrozenFrames.family j Z10BStructural.base).map (seamRepair j)

theorem oldFork_mem_framed_base (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (FrozenFrames.family j Z10BStructural.base).stock := by
  have h := P5FramedStationGuide.oldFork_mem_framed_station j p
  rw [FrozenFrames.stock_family] at h ⊢
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨u, ?_, hut⟩
  rw [Z10BStructural.mem_base_stock]
  refine Or.inr (Or.inr ?_)
  rw [Z10BStructuralCore.mem_core_stock]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))

/-- Exact stock of the repaired family: the framed base without the two old forks of frame `j`,
plus the two seam forks. -/
theorem mem_repairedZ10B_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (repairedZ10B j).stock ↔
      (t ∈ (FrozenFrames.family j Z10BStructural.base).stock ∧
          t ≠ oldFork j true ∧ t ≠ oldFork j false) ∨
        ∃ p, t = seamFork j p := by
  rw [repairedZ10B, Family.stock_map, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases h1 : u = oldFork j true
    · subst h1
      exact Or.inr ⟨true, seamRepair_oldFork j true⟩
    · by_cases h2 : u = oldFork j false
      · subst h2
        exact Or.inr ⟨false, seamRepair_oldFork j false⟩
      · rw [seamRepair_of_ne j u h1 h2]
        exact Or.inl ⟨hu, h1, h2⟩
  · rintro (⟨ht, h1, h2⟩ | ⟨p, rfl⟩)
    · exact ⟨t, ht, seamRepair_of_ne j t h1 h2⟩
    · exact ⟨oldFork j p, oldFork_mem_framed_base j p, seamRepair_oldFork j p⟩

theorem seamFork_mem_repairedZ10B (j : Fin 4) (p : Bool) :
    seamFork j p ∈ (repairedZ10B j).stock :=
  (mem_repairedZ10B_iff j _).mpr (Or.inr ⟨p, rfl⟩)

/-- Outside frame two the old forks are gone (the earlier draft's `Delete6`). -/
theorem oldFork_not_mem_repairedZ10B (j : Fin 4) (p : Bool) (hj : j ≠ 2) :
    oldFork j p ∉ (repairedZ10B j).stock := by
  rw [mem_repairedZ10B_iff]
  rintro (⟨_, h1, h2⟩ | ⟨q, hq⟩)
  · cases p
    · exact h2 rfl
    · exact h1 rfl
  · exact seamFork_ne_oldFork j q p hj hq.symm

/-- In frame two the repaired family has exactly the old stock. -/
theorem repairedZ10B_two_stock :
    (repairedZ10B 2).stock = (FrozenFrames.family 2 Z10BStructural.base).stock := by
  rw [repairedZ10B, Family.stock_map]
  have h : seamRepair 2 = id := funext seamRepair_two
  rw [h, Finset.image_id]

end Tile.Section4.U4.P5SeamRepair

#print axioms Tile.Section4.U4.P5SeamRepair.seamFork_bonds_apexHead
#print axioms Tile.Section4.U4.P5SeamRepair.mem_repairedZ10B_iff
#print axioms Tile.Section4.U4.P5SeamRepair.oldFork_not_mem_repairedZ10B
#print axioms Tile.Section4.U4.P5SeamRepair.repairedZ10B_two_stock
