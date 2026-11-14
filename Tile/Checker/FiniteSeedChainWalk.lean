/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedRootExtension

@[expose] public section


/-!
# Walks along a straight chain of cells

A program scaffold is not a literal manifest: its length is the number of ROM
bits, so the spanning-tree certificate cannot be produced by `decide`.  What it
is instead is a handful of **chains**: a run of cells `cell 0, cell 1, …` in
which each cell is the `e`-neighbour of the one before, each is occupied, and
consecutive tiles bond in direction `e`.  The trunk of the scaffold is one such
chain, and so is every climb up a station column.

`walkOKB_chain` turns those three parameterized facts into a checked walk of
the length in question, with no case analysis on the length.  Together with
`walkOKB_append` and `bindingConnected_of_root_walk` it assembles a stable
extended seed out of chains anchored at one occupied cell of the old seed.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The cells of a chain after its start, as a discovery order. -/
def chainOrder (cell : ℕ → Geometry.Position d) (n : ℕ) :
    List (Geometry.Position d) :=
  (List.range n).map fun i => cell (i + 1)

/-- The parent record of every cell of a chain: the cell before it, in the
direction the chain runs. -/
def chainParents (cell : ℕ → Geometry.Position d) (e : Geometry.Direction d)
    (n : ℕ) : List (ParentStep d) :=
  (List.range n).map fun i => ⟨cell i, e⟩

theorem chainOrder_zero (cell : ℕ → Geometry.Position d) :
    chainOrder cell 0 = [] := rfl

theorem chainParents_zero (cell : ℕ → Geometry.Position d)
    (e : Geometry.Direction d) : chainParents cell e 0 = [] := rfl

theorem chainOrder_succ (cell : ℕ → Geometry.Position d) (n : ℕ) :
    chainOrder cell (n + 1) =
      cell 1 :: chainOrder (fun i => cell (i + 1)) n := by
  simp [chainOrder, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem chainParents_succ (cell : ℕ → Geometry.Position d)
    (e : Geometry.Direction d) (n : ℕ) :
    chainParents cell e (n + 1) =
      ⟨cell 0, e⟩ :: chainParents (fun i => cell (i + 1)) e n := by
  simp [chainParents, List.range_succ_eq_map, List.map_map, Function.comp_def]

omit [DecidableEq Label] in
/-- **A straight chain is a checked walk.**  The chain runs in one direction,
every cell is occupied, consecutive tiles bond, and the first cell is already
discovered. -/
theorem walkOKB_chain {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)} {e : Geometry.Direction d} :
    ∀ (n : ℕ) (cell : ℕ → Geometry.Position d)
      (seen : Finset (Geometry.Position d)),
      (∀ i, i < n → cell (i + 1) = Geometry.Position.translate e.step (cell i)) →
      (∀ i, i < n → ∃ t u, seed (cell i) = some t ∧ seed (cell (i + 1)) = some u ∧
        0 < bondStrength law t u e) →
      cell 0 ∈ seen →
      walkOKB law seed seen (chainOrder cell n) (chainParents cell e n) = true := by
  intro n
  induction n with
  | zero => intro cell seen _ _ _; rfl
  | succ n ih =>
    intro cell seen hstep hbond hseen
    rw [chainOrder_succ, chainParents_succ]
    simp only [walkOKB, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · obtain ⟨t, u, ht, hu, hb⟩ := hbond 0 (Nat.succ_pos n)
      exact (parentStepOKB_eq_true_iff law seed seen _ _).mpr
        ⟨t, u, ht, hu, ⟨hseen, hstep 0 (Nat.succ_pos n)⟩, hb⟩
    · refine ih (fun i => cell (i + 1)) (insert (cell 1) seen)
        (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hbond (i + 1) (Nat.succ_lt_succ hi)) ?_
      exact Finset.mem_insert_self _ _

omit [DecidableEq Label] in
/-- The cells a chain adds. -/
theorem mem_chainOrder_iff (cell : ℕ → Geometry.Position d) (n : ℕ)
    (p : Geometry.Position d) :
    p ∈ chainOrder cell n ↔ ∃ i, i < n ∧ p = cell (i + 1) := by
  simp only [chainOrder, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

omit [DecidableEq Label] in
/-- The seen set after a chain. -/
theorem seenAfter_chainOrder (seen : Finset (Geometry.Position d))
    (cell : ℕ → Geometry.Position d) (n : ℕ) :
    seenAfter seen (chainOrder cell n) = seen ∪ (chainOrder cell n).toFinset :=
  seenAfter_eq_union_toFinset seen _

omit [DecidableEq Label] in
/-- A chain that continues an already discovered chain: the start of the second
chain is the last cell of the first. -/
theorem mem_seenAfter_chain {seen : Finset (Geometry.Position d)}
    {cell : ℕ → Geometry.Position d} {n : ℕ} {i : ℕ} (hi : i < n) :
    cell (i + 1) ∈ seenAfter seen (chainOrder cell n) := by
  rw [seenAfter_chainOrder]
  exact Finset.mem_union_right _ (by
    simp only [List.mem_toFinset]
    exact (mem_chainOrder_iff cell n _).mpr ⟨i, hi, rfl⟩)

#print axioms walkOKB_chain
#print axioms mem_chainOrder_iff
#print axioms mem_seenAfter_chain

end Tile.Checker.FiniteSeed
