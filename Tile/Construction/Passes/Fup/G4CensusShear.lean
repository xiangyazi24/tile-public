/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4CensusStation
import all Tile.Construction.Passes.Fup.G4CensusStation
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4 census, the shear labels of a LIFT_1 station

`Tile.Construction.Passes.Fup.G4CensusStation` gives the census of the non-shear labels of the
sheared station `stationL p b b`. Here the shear labels are added, so the census covers every label:

  `Occ l (stationL p b b) ↔ l ∈ stationAllLabs p b`.

The shear (`shearGoL`) inserts, at each consecutive pair of moves crossing the plane `y = 13`, seven
bridge tiles whose labels are exactly `shear g 0..7`, where `g` is the crossed glue
(`bridgeMoves_occ`); the two tiles at the crossing get `shear g 0` and `shear g 7` (on the erased
tiles).  So, symbolically (`shear_all`, by induction over `shearGoL`, generalising the pilot's
`shear_occ`):

  `Occ l (shearMovesL ms) ↔ OccT l (segT none none ms) ∨ l ∈ bridgeLabs ms`,

where `bridgeLabs ms` lists `shear g 0..7` for the crossed glue `g` of every crossing pair of `ms`.
For a station the crossings are the north run's shear index and the return path's shear hole (G4-a):
`shear (northPath (northShear b)) k` and `shear (returnPath (returnShearHole p b)) k`, `k < 8`.

What is evaluated: as in `Tile.Construction.Passes.Fup.G4CensusStation`, the station's unsheared
pieces (one `censusAll` per station shape).  Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J
open Tile.Construction.Passes.Fup.G4CensusReturn
open Tile.Construction.Passes.Fup.G4CensusStation

/-! ## The bridge labels -/

/-- The labels of a shear crossing of glue `g`. -/
def shearOf (g : LL) : List LL := (List.range 8).map (LL.shear g)

/-- The bridge labels of a consecutive pair. -/
def crossLabs (a b : MoveL) : List LL :=
  if crossesUpL a b then shearOf (crossedGlueL a true)
  else if crossesDownL a b then shearOf (crossedGlueL a false)
  else []

/-- The bridge labels of all consecutive pairs. -/
def bridgeLabs : List MoveL → List LL
  | a :: b :: rest => crossLabs a b ++ bridgeLabs (b :: rest)
  | _ => []

/-- The seven bridge tiles carry exactly `shear g 0..7`. -/
theorem bridgeMoves_occ (a b : MoveL) (g : LL) (up : Bool) (l : LL) :
    Occ l (bridgeMovesL a b g up) ↔ l ∈ shearOf g := by
  unfold shearOf
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, e, he⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    change bridgeTileL g up k e = some l at he
    have hk := k.isLt
    simp only [bridgeTileL] at he
    split_ifs at he
    all_goals first
      | (injection he with he; exact ⟨k.val, List.mem_range.mpr (by omega), he⟩)
      | (injection he with he; exact ⟨k.val + 1, List.mem_range.mpr (by omega), he⟩)
      | cases he
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    by_cases h7 : k < 7
    · refine ⟨_, List.mem_map.mpr ⟨⟨k, h7⟩, List.mem_finRange _, rfl⟩,
        (if up then (if k = 0 then ym else zm) else (if k = 0 then yp else zp)), ?_⟩
      first
        | simp [bridgeTileL]
        | (cases up <;> by_cases hk0 : k = 0 <;> simp [bridgeTileL, hk0])
    · have hk7 : k = 7 := by omega
      subst hk7
      refine ⟨_, List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩,
        (if up then zp else zm), ?_⟩
      cases up
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)

theorem or_shuffle {A S O B : Prop} : (A ∨ (S ∨ (O ∨ B))) ↔ ((A ∨ O) ∨ (S ∨ B)) := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## The shear, every label -/

/-- **The shear, symbolically, for every label**: a label occurs in the sheared moves iff it occurs
on an erased tile or is a bridge label of a crossing (induction over `shearGoL`). -/
theorem shearGo_all (l : LL) (rest : List MoveL) :
    ∀ (oldPrev sp : MoveL) (a : Option MoveL), sp.2 = stage1 a oldPrev →
      (Occ l (shearGoL oldPrev sp rest) ↔
        OccT l (segT a none (oldPrev :: rest)) ∨ l ∈ bridgeLabs (oldPrev :: rest)) := by
  induction rest with
  | nil =>
      intro oldPrev sp a hsp
      have h1 : shearGoL oldPrev sp [] = [sp] := rfl
      have h2 : segT a none [oldPrev] = [stage1 a oldPrev] := rfl
      have h3 : bridgeLabs [oldPrev] = [] := rfl
      rw [h1, h2, h3, occ_cons_iff, occT_cons_iff, occ_nil_iff, occT_nil_iff, hsp]
      simp only [or_false, List.mem_nil_iff]
  | cons cur rest ih =>
      intro oldPrev sp a hsp
      have hseg : segT a none (oldPrev :: cur :: rest) =
          eraseTile (a, oldPrev, some cur) :: segT (some oldPrev) none (cur :: rest) := rfl
      have hbr : bridgeLabs (oldPrev :: cur :: rest) =
          crossLabs oldPrev cur ++ bridgeLabs (cur :: rest) := rfl
      rw [hseg, hbr, occT_cons_iff, List.mem_append]
      by_cases hu : crossesUpL oldPrev cur = true
      · have hs : shearGoL oldPrev sp (cur :: rest) =
            beforeBridgeL sp (crossedGlueL oldPrev true) true ::
              (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev true) true ++
                shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true)
                    rest) := by
          simp only [shearGoL, List.cons_append]
          rw [if_pos hu]
        have ht : eraseTile (a, oldPrev, some cur) =
            (beforeBridgeL sp (crossedGlueL oldPrev true) true).2 := by
          show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
          simp only [stage2]
          rw [if_pos hu, before_snd, before_snd, hsp]
        have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true).2 =
            stage1 (some oldPrev) cur := by
          simp only [stage1]
          rw [if_pos hu]
          rfl
        have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev true) := by
          unfold crossLabs
          rw [if_pos hu]
        rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
        exact or_shuffle
      · by_cases hd : crossesDownL oldPrev cur = true
        · have hs : shearGoL oldPrev sp (cur :: rest) =
              beforeBridgeL sp (crossedGlueL oldPrev false) false ::
                (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev false) false ++
                  shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false)
                    rest) := by
            simp only [shearGoL, List.cons_append]
            rw [if_neg hu, if_pos hd]
          have ht : eraseTile (a, oldPrev, some cur) =
              (beforeBridgeL sp (crossedGlueL oldPrev false) false).2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_pos hd, before_snd, before_snd, hsp]
          have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false).2 =
              stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_pos hd]
            rfl
          have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev false) := by
            unfold crossLabs
            rw [if_neg hu, if_pos hd]
          rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
          exact or_shuffle
        · have hs : shearGoL oldPrev sp (cur :: rest) = sp :: shearGoL cur (shiftedL cur) rest := by
            simp only [shearGoL]
            rw [if_neg hu, if_neg hd]
          have ht : eraseTile (a, oldPrev, some cur) = sp.2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_neg hd, hsp]
          have hi : (shiftedL cur).2 = stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_neg hd]
            rfl
          have hc : crossLabs oldPrev cur = [] := by
            unfold crossLabs
            rw [if_neg hu, if_neg hd]
          rw [hs, occ_cons_iff, ih cur _ (some oldPrev) hi, ht, hc, List.mem_nil_iff, false_or]
          exact or_assoc.symm

theorem shear_all (l : LL) (ms : List MoveL) :
    Occ l (shearMovesL ms) ↔ OccT l (segT none none ms) ∨ l ∈ bridgeLabs ms := by
  cases ms with
  | nil =>
      show Occ l [] ↔ OccT l [] ∨ l ∈ ([] : List LL)
      rw [occ_nil_iff, occT_nil_iff, List.mem_nil_iff, or_false]
  | cons first rest =>
      show Occ l (shearGoL first (shiftedL first) rest) ↔ _
      exact shearGo_all l rest first (shiftedL first) none rfl

/-! ## The census of every label -/

/-- The labels of the sheared moves: the erased tiles' and the bridges' (with repetition). -/
def labsAll (ms : List MoveL) : List LL := labsOf (segT none none ms) ++ bridgeLabs ms

theorem occ_labsAll (l : LL) (ms : List MoveL) : Occ l (shearMovesL ms) ↔ l ∈ labsAll ms := by
  rw [shear_all, occT_labs, labsAll, List.mem_append]

/-- The labels of the sheared moves are exactly the list `L`. -/
def censusAll (ms : List MoveL) (L : List LL) : Bool :=
  (labsAll ms).all (fun x => L.contains x) && L.all (fun x => (labsAll ms).contains x)

theorem census_all_of_check (ms : List MoveL) (L : List LL) (h : censusAll ms L = true) (l : LL) :
    Occ l (shearMovesL ms) ↔ l ∈ L := by
  unfold censusAll at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occ_labsAll]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

/-- The shear labels of the station of shape `(p, b)`: its two crossings. -/
def stationShearLabs (p : Parity) (b : Bool) : List LL :=
  shearOf (.northPath (northShear b)) ++ shearOf (.returnPath (returnShearHole p b))

/-- **Every label of the station of shape `(p, b)`.** -/
def stationAllLabs (p : Parity) (b : Bool) : List LL := stationLabs p b ++ stationShearLabs p b

theorem census_all_even_false (l : LL) :
    Occ l (stationL .even false false) ↔ l ∈ stationAllLabs .even false :=
  census_all_of_check (stationPieceL .even false false) _ (by decide +kernel) l

theorem census_all_even_true (l : LL) :
    Occ l (stationL .even true true) ↔ l ∈ stationAllLabs .even true :=
  census_all_of_check (stationPieceL .even true true) _ (by decide +kernel) l

theorem census_all_odd_false (l : LL) :
    Occ l (stationL .odd false false) ↔ l ∈ stationAllLabs .odd false :=
  census_all_of_check (stationPieceL .odd false false) _ (by decide +kernel) l

theorem census_all_odd_true (l : LL) :
    Occ l (stationL .odd true true) ↔ l ∈ stationAllLabs .odd true :=
  census_all_of_check (stationPieceL .odd true true) _ (by decide +kernel) l

/-- **The station census, every label, every shape.** -/
theorem census_all (p : Parity) (b : Bool) (l : LL) :
    Occ l (stationL p b b) ↔ l ∈ stationAllLabs p b := by
  cases p <;> cases b
  exacts [census_all_even_false l, census_all_even_true l, census_all_odd_false l,
    census_all_odd_true l]

/-! ## Diagnostics -/

end Tile.Construction.Passes.Fup.G4CensusShear
