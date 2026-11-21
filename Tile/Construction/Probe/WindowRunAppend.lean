/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.RegionalCrossBlock
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Concatenation of window runs

Two canonical runs in the same system and window concatenate when the first
endpoint is the second start. The resulting run retains scoped uniqueness at
every nonfinal step. No condition is placed on attachments outside the window.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.CrossBlock.WindowRun

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {W : Set (Position d)} {M N : ℕ}

def appendState {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (i : Fin (M + N + 1)) : α :=
  Fin.append a (fun j : Fin N => b j.succ)
    (Fin.cast (Nat.succ_add M N).symm i)

theorem appendState_castAdd {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (i : Fin (M + 1)) :
    appendState a b
        (Fin.cast (Nat.succ_add M N) (Fin.castAdd N i)) = a i := by
  change Fin.append a (fun j : Fin N => b j.succ)
    (Fin.castAdd N i) = a i
  exact Fin.append_left a (fun j : Fin N => b j.succ) i

theorem appendState_natAdd {α : Type*}
    (a : Fin (M + 1) → α) (b : Fin (N + 1) → α)
    (hjoin : a (Fin.last M) = b 0)
    (i : Fin (N + 1)) :
    appendState a b (Fin.natAdd M i) = b i := by
  cases i using Fin.cases with
  | zero =>
      have hi :
          Fin.natAdd M (0 : Fin (N + 1)) =
            Fin.cast (Nat.succ_add M N)
              (Fin.castAdd N (Fin.last M)) := by
        apply Fin.ext
        simp
      rw [hi, appendState_castAdd]
      exact hjoin
  | succ j =>
      unfold appendState
      have hi :
          Fin.cast (Nat.succ_add M N).symm (Fin.natAdd M j.succ) =
            Fin.natAdd (M + 1) j := by
        apply Fin.ext
        change M + (j.val + 1) = (M + 1) + j.val
        omega
      rw [hi, Fin.append_right]

/-- Append two runs, identifying the shared endpoint and start state. -/
def append
    (left : WindowRun S W M)
    (right : WindowRun S W N)
    (hjoin : left.state (Fin.last M) = right.state 0) :
    WindowRun S W (M + N) := by
  let st : Fin (M + N + 1) → S.State :=
    appendState left.state right.state
  have hL (j : Fin (M + 1)) :
      st (Fin.cast (Nat.succ_add M N) (Fin.castAdd N j)) =
        left.state j :=
    appendState_castAdd left.state right.state j
  have hR (j : Fin (N + 1)) :
      st (Fin.natAdd M j) = right.state j :=
    appendState_natAdd left.state right.state hjoin j
  refine
    { state := st
      pos := Fin.append left.pos right.pos
      tile := Fin.append left.tile right.tile
      legal := ?_
      next_raw := ?_
      unique := ?_ }
  · intro i
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      simpa only [hs, Fin.append_left] using left.legal j
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      simpa only [hs, Fin.append_right] using right.legal j
  · intro i
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      have ht : st ((Fin.castAdd N j).succ) =
          left.state j.succ := hL j.succ
      simpa only [hs, ht, Fin.append_left] using left.next_raw j
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      have ht : st ((Fin.natAdd M j).succ) =
          right.state j.succ := hR j.succ
      simpa only [hs, ht, Fin.append_right] using right.next_raw j
  · intro i p hp t
    refine Fin.addCases (fun j : Fin M => ?_)
      (fun j : Fin N => ?_) i
    · have hs : st ((Fin.castAdd N j).castSucc) =
          left.state j.castSucc := hL j.castSucc
      simpa only [hs, Fin.append_left] using left.unique j p hp t
    · have hs : st ((Fin.natAdd M j).castSucc) =
          right.state j.castSucc := hR j.castSucc
      simpa only [hs, Fin.append_right] using right.unique j p hp t

variable (left : WindowRun S W M) (right : WindowRun S W N)
variable (hjoin : left.state (Fin.last M) = right.state 0)

@[simp] theorem append_state_zero :
    (append left right hjoin).state 0 = left.state 0 := by
  have hi :
      (0 : Fin (M + N + 1)) =
        Fin.cast (Nat.succ_add M N)
          (Fin.castAdd N (0 : Fin (M + 1))) := by
    apply Fin.ext
    simp
  rw [hi]
  exact appendState_castAdd left.state right.state 0

@[simp] theorem append_state_last :
    (append left right hjoin).state (Fin.last (M + N)) =
      right.state (Fin.last N) := by
  have hi :
      Fin.last (M + N) = Fin.natAdd M (Fin.last N) := by
    apply Fin.ext
    rfl
  rw [hi]
  exact appendState_natAdd left.state right.state hjoin (Fin.last N)

/-- The append run visits the exact concatenation of the two schedules. -/
theorem placements_append :
    (append left right hjoin).placements =
      left.placements ++ right.placements := by
  simp only [placements, append, List.ofFn_add, Fin.append_right]
  apply congrArg (fun l => l ++
    List.ofFn (fun i : Fin N =>
      ({ position := right.pos i, tile := right.tile i } : S.Placement)))
  apply congrArg List.ofFn
  funext i
  change
    ({ position := Fin.append left.pos right.pos (Fin.castAdd N i),
       tile := Fin.append left.tile right.tile (Fin.castAdd N i) } : S.Placement) = _
  simp only [Fin.append_left]

/-- Membership of each recorded position survives concatenation. -/
theorem append_pos_mem
    (hleft : ∀ i, left.pos i ∈ W)
    (hright : ∀ i, right.pos i ∈ W) :
    ∀ i, (append left right hjoin).pos i ∈ W := by
  intro i
  refine Fin.addCases (fun j : Fin M => ?_)
    (fun j : Fin N => ?_) i
  · simpa only [append, Fin.append_left] using hleft j
  · simpa only [append, Fin.append_right] using hright j

#print axioms append
#print axioms placements_append

end Tile.Construction.Probe.CrossBlock.WindowRun
