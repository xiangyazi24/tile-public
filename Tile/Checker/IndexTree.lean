/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic

@[expose] public section


/-!
# Size-annotated index trees for kernel lookups

Generated certificates look up rows of a large stock (tens of thousands of
tile rows, or receiver buckets indexed by glue code) inside `decide +kernel`.
A literal `List` or `Array` lookup costs the kernel a walk over the prefix,
so a route check over a 25,000-row stock is dominated by those walks.  An
`IndexTree` stores the same sequence as a binary tree whose nodes carry the
size of their subtree; `get?` descends in logarithmically many steps.

`wfB` checks the size annotations (linear, once), and `get?_eq` identifies the
lookup with the list lookup of `toList`, so every consumer can be stated over
the plain list `toList` and evaluated through the tree.
-/

set_option autoImplicit false

namespace Tile.Checker.IndexTree

/-- A binary tree listing a finite sequence in order (left subtree, the node
value, right subtree); each node stores the length of the sequence it lists. -/
inductive T (α : Type) where
  | leaf : T α
  | node (size : Nat) (left : T α) (value : α) (right : T α) : T α

variable {α : Type}

/-- The stored size of a tree (`0` at a leaf). -/
def T.size : T α → Nat
  | .leaf => 0
  | .node n _ _ _ => n

/-- The sequence a tree lists. -/
def T.toList : T α → List α
  | .leaf => []
  | .node _ l v r => l.toList ++ v :: r.toList

/-- The size annotations are exact at every node. -/
def T.wfB : T α → Bool
  | .leaf => true
  | .node n l _ r => (n == l.size + 1 + r.size) && l.wfB && r.wfB

/-- Lookup by position, descending by the stored sizes. -/
def T.get? : T α → Nat → Option α
  | .leaf, _ => none
  | .node _ l v r, i =>
      if i < l.size then l.get? i
      else if i = l.size then some v
      else r.get? (i - l.size - 1)

theorem T.size_eq_length : ∀ (t : T α), t.wfB = true → t.size = t.toList.length
  | .leaf, _ => rfl
  | .node n l v r, h => by
      simp only [T.wfB, Bool.and_eq_true, beq_iff_eq] at h
      simp only [T.size, T.toList, List.length_append, List.length_cons]
      rw [h.1.1, T.size_eq_length l h.1.2, T.size_eq_length r h.2]
      omega

/-- **Tree lookup is list lookup.**  On a tree with exact size annotations,
`get? i` is the `i`-th element of `toList`. -/
theorem T.get?_eq : ∀ (t : T α), t.wfB = true → ∀ i, t.get? i = t.toList[i]?
  | .leaf, _, _ => rfl
  | .node n l v r, h, i => by
      simp only [T.wfB, Bool.and_eq_true, beq_iff_eq] at h
      have hl := T.size_eq_length l h.1.2
      simp only [T.get?, T.toList]
      split_ifs with h1 h2
      · rw [T.get?_eq l h.1.2 i, List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega)]
        simp [h2, hl]
      · rw [T.get?_eq r h.2, List.getElem?_append_right (by omega)]
        have : i - l.toList.length = (i - l.size - 1) + 1 := by omega
        rw [this, List.getElem?_cons_succ]

/-! ## A balanced tree built from a list

`T.build k l` lists a prefix of `l` (at most `2 ^ k - 1` entries) and returns the rest; the left
subtree of every node is complete, so the depth is logarithmic in the length however large `k` is.
`T.ofList` builds with `k = l.length`, which takes all of `l`. `wfB` and `toList` are proved once
here, so a generated table needs no literal tree and no per-table kernel check. -/

/-- A tree listing a prefix of at most `2 ^ k - 1` entries of `l`, and the rest of `l`. -/
def T.build : Nat → List α → T α × List α
  | 0, l => (.leaf, l)
  | k + 1, l =>
      match T.build k l with
      | (left, []) => (left, [])
      | (left, v :: rest) =>
          match T.build k rest with
          | (right, rest') => (.node (left.size + 1 + right.size) left v right, rest')

theorem T.build_wf : ∀ (k : Nat) (l : List α), (T.build k l).1.wfB = true
  | 0, _ => rfl
  | k + 1, l => by
      have hl0 := T.build_wf k l
      rcases h : T.build k l with ⟨left, _ | ⟨v, rest⟩⟩
      · have hl : left.wfB = true := by rw [h] at hl0; exact hl0
        simp only [T.build, h]
        exact hl
      · have hl : left.wfB = true := by rw [h] at hl0; exact hl0
        have hr0 := T.build_wf k rest
        rcases h' : T.build k rest with ⟨right, rest'⟩
        have hr : right.wfB = true := by rw [h'] at hr0; exact hr0
        simp only [T.build, h, h', T.wfB, beq_self_eq_true, Bool.true_and, hl, hr]

theorem T.build_toList : ∀ (k : Nat) (l : List α), (T.build k l).1.toList ++ (T.build k l).2 = l
  | 0, _ => rfl
  | k + 1, l => by
      have hl0 := T.build_toList k l
      rcases h : T.build k l with ⟨left, _ | ⟨v, rest⟩⟩
      · have hl : left.toList ++ [] = l := by rw [h] at hl0; exact hl0
        simp only [T.build, h]
        exact hl
      · have hl : left.toList ++ v :: rest = l := by rw [h] at hl0; exact hl0
        have hr0 := T.build_toList k rest
        rcases h' : T.build k rest with ⟨right, rest'⟩
        have hr : right.toList ++ rest' = rest := by rw [h'] at hr0; exact hr0
        simp only [T.build, h, h', T.toList, List.append_assoc, List.cons_append, hr]
        exact hl

private theorem lt_two_pow' : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have := lt_two_pow' n
      rw [Nat.pow_succ]
      omega

theorem T.build_snd : ∀ (k : Nat) (l : List α), (T.build k l).2 = l.drop (2 ^ k - 1)
  | 0, l => by simp [T.build]
  | k + 1, l => by
      have hl0 := T.build_snd k l
      have hk : 0 < 2 ^ k := Nat.two_pow_pos k
      rcases h : T.build k l with ⟨left, _ | ⟨v, rest⟩⟩
      · have hl : ([] : List α) = l.drop (2 ^ k - 1) := by rw [h] at hl0; exact hl0
        simp only [T.build, h]
        have hlen : l.length ≤ 2 ^ k - 1 := by
          have := congrArg List.length hl
          rw [List.length_nil, List.length_drop] at this
          omega
        symm
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_drop, Nat.pow_succ]
        omega
      · have hl : v :: rest = l.drop (2 ^ k - 1) := by rw [h] at hl0; exact hl0
        have hr0 := T.build_snd k rest
        rcases h' : T.build k rest with ⟨right, rest'⟩
        have hr : rest' = rest.drop (2 ^ k - 1) := by rw [h'] at hr0; exact hr0
        simp only [T.build, h, h']
        have hrest : rest = l.drop (2 ^ k - 1 + 1) := by
          rw [← List.tail_drop, ← hl]
          rfl
        rw [hr, hrest, List.drop_drop]
        congr 1
        rw [Nat.pow_succ]
        omega

/-- The balanced tree of a list. -/
def T.ofList (l : List α) : T α := (T.build l.length l).1

theorem T.ofList_wf (l : List α) : (T.ofList l).wfB = true := T.build_wf _ _

theorem T.ofList_toList (l : List α) : (T.ofList l).toList = l := by
  have h := T.build_toList l.length l
  have hs : (T.build l.length l).2 = [] := by
    rw [T.build_snd]
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_drop]
    have := lt_two_pow' l.length
    omega
  rw [hs, List.append_nil] at h
  exact h

/-- The trees of a list of parts list the parts' concatenation. -/
theorem T.flatMap_ofList (ls : List (List α)) : (ls.map T.ofList).flatMap T.toList =
    ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, List.flatMap_cons, T.ofList_toList, ih,
      List.flatten_cons]

theorem T.ofList_mem_wf (ls : List (List α)) : ∀ t ∈ ls.map T.ofList, t.wfB = true := by
  intro t ht
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp ht
  exact T.ofList_wf l

end Tile.Checker.IndexTree
