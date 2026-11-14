/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainFootprint
public import Tile.Section4.Round3.R5ServiceModel
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5FanStructuralJ
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5SeedInputsNative

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.R5CrossExit

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.RetentionR5Home (Lz hz Leg place vec)
open Tile.Section4.Round3.RetentionR5Commit
  (dirOf faceIdx face InCube InStrip recv place_eq_at at_recv
   blockIndex_at inCube_of_inStrip half_ge')
open Tile.Section4.Round3.R5ServiceInstallLayout
  (slice slotSite exitSide destination receivingSide incoming
   embed_destination incoming_destination gateCell)
open Tile.Section4.Round3.R5ChainFootprint
  (ChainLeg chain0 chain1 chain3 kindBox stdBox dlyBox params
   dlyLast_le T1 T31 T32 T33 yF)

/-! 1. Faces, quarter turns, and the exact condition on a supplied rotation. -/

def face0 : Fin 3 → Side
  | 0 => 0
  | 1 => 1
  | 2 => 3

def frameSide (k : ℕ) : Side :=
  ⟨k % 4, Nat.mod_lt _ (by omega)⟩

def crossFace (k : ℕ) (j : Fin 3) : Side :=
  frameSide k + face0 j

theorem exitSide_eq_add (s : Side) (j : Fin 3) :
    exitSide s j = s + face0 j := by
  fin_cases j <;> rfl

/-- This is necessary and sufficient for each individual bay, not only
    after quantifying over all three bays. -/
theorem crossFace_eq_exitSide_iff (k : ℕ) (s : Side) (j : Fin 3) :
    crossFace k j = exitSide s j ↔ k % 4 = s.val := by
  rw [crossFace, exitSide_eq_add]
  constructor
  · intro h
    have hs : frameSide k = s := add_right_cancel h
    exact congrArg Fin.val hs
  · intro h
    have hs : frameSide k = s := Fin.ext h
    rw [hs]

/-- CrossExit for the actual Side-to-quarter-turn conversion. -/
theorem CrossExit (s : Side) (j : Fin 3) :
    crossFace s.val j = exitSide s j := by
  exact (crossFace_eq_exitSide_iff s.val s j).2
    (Nat.mod_eq_of_lt s.isLt)

/-- A caller may use any natural representative of the same quarter turn. -/
theorem CrossExit_sigma (σ : Side → ℕ)
    (hσ : ∀ s, σ s % 4 = s.val) (s : Side) (j : Fin 3) :
    crossFace (σ s) j = exitSide s j := by
  exact (crossFace_eq_exitSide_iff (σ s) s j).2 (hσ s)

/-- The equality also holds as an equality of the actual unit vectors. -/
theorem CrossExit_direction (s : Side) (j : Fin 3) :
    rot (dirOf (face0 j)) s.val = dirOf (exitSide s j) := by
  fin_cases s <;> fin_cases j <;>
    simp [face0, exitSide, slotSite, face, faceIdx, dirOf, rot, rot1]

/-- Three distinct exits for one fixed winner. -/
theorem exitSide_injective (s : Side) : Function.Injective (exitSide s) := by
  intro j k h
  have h0 : face0 j = face0 k :=
    add_left_cancel (by simpa only [exitSide_eq_add] using h)
  fin_cases j <;> fin_cases k <;> simp_all [face0]

theorem exitSide_eq_iff (s : Side) (j j0 : Fin 3) :
    exitSide s j = exitSide s j0 ↔ j = j0 := by
  constructor
  · exact fun h => exitSide_injective s h
  · exact fun h => congrArg (exitSide s) h

/-- The neighbour is computed in the real slice embedding. -/
theorem CrossExit_neighbour (b : Macro) (s : Side) (j : Fin 3) :
    slice.embed (destination (b, exitSide s j)) =
      slice.embed b + vec (rot (dirOf (face0 j)) s.val) := by
  rw [embed_destination, CrossExit_direction]

/-- The same edge is the receiver's unique incoming edge on its
    receiving side. -/
theorem CrossExit_incoming (b : Macro) (s : Side) (j : Fin 3) :
    incoming (destination (b, exitSide s j))
      (receivingSide (b, exitSide s j)) = (b, exitSide s j) := by
  exact incoming_destination (b, exitSide s j)

/-! 2. Every crossing cell of every leg has the prescribed exit face. -/

def bayLegs (n : ℕ) : Fin 3 → List ChainLeg
  | 0 => chain0 n
  | 1 => chain1 n
  | 2 => chain3 n

def LegExitOK (n : ℕ) (j : Fin 3) (l : ChainLeg) : Prop :=
  ∀ (s : Side) (i : ℤ) (u : Pt),
    l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    ¬ InCube (ReprR5.halfScale n) (rot (l.leg.place i u) s.val) →
    InStrip (ReprR5.halfScale n) (exitSide s j)
      (recv (ScaleR5.scaleR5 n) (exitSide s j)
        (rot (l.leg.place i u) s.val))

/-- The affine calculation, with the exit face prescribed rather than
    guessed by an existential search. The only finite case split here
    is the four geometric side rotations. -/
macro "q22418_exit " n:term : tactic => `(tactic| (
  intro s i u hlo hhi hu hout
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hc := RetentionR5Home.scale_eq $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases s <;>
    simp [exitSide, slotSite, face, faceIdx, Leg.place, rot, rot1,
      InCube, InStrip, recv, dirOf, T1, T31, T32, T33, yF,
      ScaleR5.px] at hlo hhi hout ⊢ <;>
    omega))

theorem chain0_exit (n : ℕ) : ∀ l ∈ chain0 n, LegExitOK n 0 l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> q22418_exit n

/-- The complete box envelope for a specified side and bay. This refines
    the side/bay union in the repository's chainCells. -/
def bayCells (n : ℕ) (b : Macro) (s : Side) (j : Fin 3) : Set Cell :=
  {p | ∃ l ∈ bayLegs n j, ∃ i : ℤ,
    l.leg.lo ≤ i ∧ i ≤ l.leg.hi ∧ ∃ u : Pt,
      kindBox n l.kind u ∧
      p = place n (slice.embed b) s.val (l.leg.place i u)}

example : crossFace 0 (0 : Fin 3) = (0 : Side) := rfl

example : exitSide (1 : Side) (0 : Fin 3) = (1 : Side) := rfl

example : crossFace 0 (0 : Fin 3) ≠ exitSide (1 : Side) (0 : Fin 3) := by
  intro h
  have hv := congrArg Fin.val h
  change (0 : ℕ) = 1 at hv
  omega

end Tile.Section4.Round3.R5CrossExit
#print axioms Tile.Section4.Round3.R5CrossExit.CrossExit
#print axioms Tile.Section4.Round3.R5CrossExit.exitSide_injective
