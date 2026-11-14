/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowLedger
public import Tile.Section4.Round3.ProbeRowTransport
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Init.Prelude
import all Mathlib.Data.Finset.Image
import all Init.Core

@[expose] public section


/-!
# Actual producers of the next probe row's occupied requirements

The predecessor probe writes the successor read guards. Its reset writes
the successor exit guards and parent, and the head mark used by the next
reset. These are memberships in the actual schedules, independent of a
supplied entry cut or an assertion that the cells are already occupied.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowProducers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.Q6serGen Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord Tile.Section4.Round3.ProbeRowChain
open Tile.Section4.Round3.ProbeRowFrame Tile.Section4.Round3.ProbeRowLedger
open Tile.Section4.Round3.ProbeRowTransport

/-- Every cell of the reset head has an actual placement at the first column. -/
theorem reset_head_cell_mem (S : System 3 Label) (p : Parity) (r : ℕ) (c : Cell)
    (hc : c ∈ (resetHead p).map Entry.cell) :
    ∃ pl ∈ resetSchedule S p r, pl.position = cp (-(r : ℤ)) c := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp hc
  refine ⟨Move.toPlacement S (dec (atE (col (-(r : ℤ))) e)), ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩)
  · change cp (-(r : ℤ)) e.cell = _
    rw [hec]

/-- The first reset column writes the successor's final exit guard. -/
theorem reset_cap_mem (S : System 3 Label) (p : Parity) (r : ℕ) :
    ∃ pl ∈ resetSchedule S p r,
      pl.position = Position.translate (pos 0 17 0) (pos 31 1 1) := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp (writes_mem p).1
  obtain ⟨pl, hpl, hpos⟩ := col_mem S p r r e (Or.inl ⟨rfl, he⟩)
  refine ⟨pl, List.mem_append_left _ (List.mem_append_right _ hpl), ?_⟩
  rw [hpos, hec, sub_self, cp_zero]
  funext i
  fin_cases i <;> simp [cellPos, pos, Position.translate_apply]

/-- A middle reset column writes its successor's nonfinal exit guard. -/
theorem reset_middle_mem (S : System 3 Label) (p : Parity) (r j : ℕ)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ∃ pl ∈ resetSchedule S p r,
      pl.position = Position.translate (pos 0 17 0)
        (Position.translate ((probeDriver p.flip).origin j) (pos 31 2 0)) := by
  obtain ⟨e, he, hec⟩ := List.mem_map.mp (writes_mem p).2.1
  obtain ⟨pl, hpl, hpos⟩ := col_mem S p r (r - j) e (Or.inr ⟨by omega, he⟩)
  refine ⟨pl, List.mem_append_left _ (List.mem_append_right _ hpl), ?_⟩
  rw [hpos, hec, Nat.cast_sub hjr]
  funext i
  fin_cases i <;>
    simp [cp, addCell, col, cellPos, pos, Position.translate_apply, probeDriver,
      Driver.origin_apply] <;> ring

/-- Every successor occupied requirement is a placement in the preceding
probe/reset schedule. No cut, configuration, or forced-prefix premise is used. -/
theorem next_occupied_has_placement (S : System 3 Label) (p : Parity)
    (u : List Bool) (s : PState) (b : Bool) (q : Position 3)
    (hq : q ∈ (nextDriver p).cutOccupied pInitial (pdelta s b).1
      (prun (pdelta s b).2 u).1) :
    ∃ pl ∈ (probeDriver p).passSchedule S s (b :: u) ++ resetSchedule S p u.length,
      pl.position = q := by
  have hlen : (prun (pdelta s b).2 u).1.length = u.length := prun_length _ _
  have hword : (prun s (b :: u)).1 =
      (pdelta s b).1 :: (prun (pdelta s b).2 u).1 := rfl
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    have ht' : t ∈ (nextDriver p).stations pInitial (prun s (b :: u)).1 := by
      rw [hword]
      exact ht
    have hjle : t.2.2.length ≤ u.length := by
      have := (nextDriver p).stations_length_lt _ _ t ht
      rw [List.length_cons, hlen] at this
      omega
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [next_origin]
    rcases Finset.mem_insert.mp hq1 with rfl | hq1
    · have hj : t.2.2.length < (b :: u).length := by simp only [List.length_cons]; omega
      obtain ⟨t0, ht0, hl0⟩ := exists_station_len (probeDriver p) (b :: u) s _ hj
      have hbit := stations_align p p.flip (pos 0 17 0) u s pInitial b t0 ht0 t ht' hl0
      obtain ⟨move, hm, hpos⟩ := List.mem_map.mp (probe_write_mem p t0.1 t0.2.1)
      refine ⟨Move.toPlacement S (translateMove ((probeDriver p).origin t0.2.2.length) move),
        List.mem_append_left _ ?_, ?_⟩
      · exact ((probeDriver p).mem_passSchedule S s _ _).mpr ⟨t0, ht0, move, hm, rfl⟩
      · change Position.translate ((probeDriver p).origin t0.2.2.length) move.1 = _
        rw [hpos, hl0, origin_parity p p.flip, hbit]
        congr 1
        cases (pdelta t0.1 t0.2.1).1 <;> funext i <;> fin_cases i <;>
          simp [nextReadGuard, readGuard, pos, Position.translate_apply]
    · rw [Finset.mem_singleton] at hq1
      subst hq1
      cases hE : t.2.2.isEmpty
      · have hj1 : 1 ≤ t.2.2.length := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rw [h] at hE; simp at hE
          · simp
        obtain ⟨pl, hpl, hp⟩ := reset_middle_mem S p u.length t.2.2.length hj1 hjle
        refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
        rw [hp, PassDriver.translate_comm]
        simp [exitGuard, hE]
      · have hj0 : t.2.2.length = 0 := by
          rcases h : t.2.2 with _ | ⟨_, _⟩
          · rfl
          · rw [h] at hE; simp at hE
        obtain ⟨pl, hpl, hp⟩ := reset_cap_mem S p u.length
        refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
        rw [hj0, Driver.origin_zero, translate_zero, hp]
        simp [exitGuard, hE]
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    have heq : q1 = pos (-1) 1 0 := Finset.mem_singleton.mp hq1
    subst heq
    obtain ⟨pl, hpl, hp⟩ := reset_head_cell_mem S p u.length _ (head_parent_mem p)
    refine ⟨pl, List.mem_append_right _ hpl, ?_⟩
    rw [hp, next_origin, hlen, translate_up, probe_origin_cp]
    simp [upCell, ProbeRowReset.posCell, pos]

/-- An occupied requirement of an offset driver is a translated occupied
requirement of the original driver, including both carried and parent cells. -/
theorem offset_cutOccupied_subset (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).cutOccupied s b w ⊆ (D.cutOccupied s b w).image (Position.translate v) := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [Driver.offset_origin, PassDriver.translate_comm]
    apply Finset.mem_image_of_mem
    apply Finset.mem_union_left
    exact mem_listUnion.mpr ⟨t, (mem_offset_stations_iff D v s (b :: w) t).mp ht,
      Finset.mem_image_of_mem _ hq1⟩
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hq0
    rw [Driver.offset_origin, PassDriver.translate_comm]
    exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq1))

/-- Occupied-cell data compose under two offsets without rewriting the
dependent driver object. Only station lists and finite images are normalized. -/
theorem offset_offset_cutOccupied (D : Driver 3 Label) (u v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    ((D.offset u).offset v).cutOccupied s b w =
      (D.offset (Position.translate v u)).cutOccupied s b w := by
  have hp (q : Position 3) : Position.translate v (Position.translate u q) =
      Position.translate (Position.translate v u) q :=
    Position.translate_translate v u q
  unfold Driver.cutOccupied
  rw [offset_stations (D.offset u) v s (b :: w)]
  rw [offset_stations D u s (b :: w)]
  rw [offset_stations D (Position.translate v u) s (b :: w)]
  simp only [Driver.offset_origin]
  simp only [Driver.offset, Finset.image_image, Function.comp_def, hp]

/-- The successor-frame identity specialized to occupied cells over `PState`.
The only final equality transported is equality of offset vectors. -/
theorem rowDriver_succ_cutOccupied (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (w : List Bool) :
    (rowDriver n m ds (k + 1)).cutOccupied s b w =
      ((nextDriver (rowParity k)).offset (rowOffset n m ds k)).cutOccupied s b w := by
  unfold rowDriver ProbeRowChain.nextDriver
  rw [rowParity_succ]
  calc
    ((probeDriver (rowParity k).flip).offset
        (rowOffset n m ds (k + 1))).cutOccupied s b w =
      ((probeDriver (rowParity k).flip).offset
        (Position.translate (rowOffset n m ds k) (pos 0 17 0))).cutOccupied s b w :=
      congrArg
        (fun z => ((probeDriver (rowParity k).flip).offset z).cutOccupied s b w)
        (rowOffset_succ n m ds k)
    _ =
      (((probeDriver (rowParity k).flip).offset (pos 0 17 0)).offset
        (rowOffset n m ds k)).cutOccupied s b w :=
      (offset_offset_cutOccupied (probeDriver (rowParity k).flip)
        (pos 0 17 0) (rowOffset n m ds k) s b w).symm

/-- A listed placement contributes its position to the driver's exact write
set. Keeping the driver abstract avoids unfolding concrete probe templates. -/
theorem placement_mem_passCells (D : Driver 3 Label) (S : System 3 Label)
    (s : D.State) (b : Bool) (w : List Bool) (pl : S.Placement)
    (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.passCells S s b w := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hpl, rfl⟩)

/-- Translating an actual placement puts its translated position into the
offset driver's write set, using only the schedule translation theorem. -/
theorem placement_mem_offset_passCells (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (b : Bool) (w : List Bool) (pl : S.Placement)
    (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    Position.translate v pl.position ∈ (D.offset v).passCells S s b w := by
  apply placement_mem_passCells (D.offset v) S s b w (shiftPlacement S v pl)
  rw [offset_passSchedule]
  exact List.mem_map.mpr ⟨pl, hpl, rfl⟩

/-- The probe effect exposes precisely its offset driver's write set. This
projection identity does not inspect any concrete station template. -/
theorem probeEffect_mustWrite_eq (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (k : ℕ) :
    (probeEffect S n m ds k).mustWrite =
      ((probeDriver (rowParity k)).offset (rowOffset n m ds k)).passCells
        S pInitial true (probeTail ds k) := rfl

/-- Every occupied need of row `k + 1` has an actual producer in row `k`
or its reset. Word linkage identifies exactly the read guard that was written. -/
theorem successor_occupied_has_producer (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds) :
    (rowDriver n m ds (k + 1)).cutOccupied pInitial true (probeTail ds (k + 1)) ⊆
      (probeEffect S n m ds k).mustWrite ∪
        (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mustWrite := by
  have hw := (probe_rows ds hds k (le_of_lt hk)).1
  rw [probeWord_eq_cons_tail, probeWord_eq_cons_tail] at hw
  have hcons : (pdelta pInitial true).1 :: (prun (pdelta pInitial true).2
      (probeTail ds k)).1 = true :: probeTail ds (k + 1) := hw
  obtain ⟨h1, h2⟩ := List.cons.inj hcons
  intro q hq
  rw [rowDriver_succ_cutOccupied] at hq
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp
    (offset_cutOccupied_subset (nextDriver (rowParity k)) (rowOffset n m ds k)
      pInitial true (probeTail ds (k + 1)) hq)
  have hlocal : q0 ∈ (nextDriver (rowParity k)).cutOccupied pInitial
      (pdelta pInitial true).1 (prun (pdelta pInitial true).2 (probeTail ds k)).1 := by
    simpa only [h1, h2] using hq0
  obtain ⟨pl, hpl, hp⟩ := next_occupied_has_placement S (rowParity k)
    (probeTail ds k) pInitial true q0 hlocal
  rcases List.mem_append.mp hpl with hpl | hpl
  · apply Finset.mem_union_left
    rw [probeEffect_mustWrite_eq, ← hp]
    exact placement_mem_offset_passCells (probeDriver (rowParity k)) S
      (rowOffset n m ds k) pInitial true (probeTail ds k) pl hpl
  · apply Finset.mem_union_right
    change _ ∈ ((resetScheduleAt S (rowOffset n m ds k) (rowParity k)
      (probeTail ds k).length).map (·.position)).toFinset
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨shiftPlacement S (rowOffset n m ds k) pl, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
    · change Position.translate _ pl.position = _
      rw [hp]

/-- On the intended coupled machine domain, each successor occupied need
comes from the preceding probe or the reset of exactly `m + 2` stations. -/
theorem later_occupied_has_producer (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (k : ℕ) (hk : k < val ds) :
    (rowDriver n m ds (k + 1)).cutOccupied pInitial true (probeTail ds (k + 1)) ⊆
      (probeEffect S n m ds k).mustWrite ∪
        (resetEffectAt S (rowOffset n m ds k) (rowParity k) (m + 1)).mustWrite := by
  simpa only [tail_length_of_coupling m ds hlen k] using
    successor_occupied_has_producer S n m ds hds k hk

/-- The next reset's head guard is the preceding reset's first head mark.
Length preservation and the seventeen-unit rise identify their positions. -/
theorem next_reset_headGuard_eq_mark (n m : ℕ) (ds : List Bool) (k : ℕ) :
    Position.translate (rowOffset n m ds (k + 1))
      (Position.translate ((probeDriver (rowParity (k + 1))).origin (probeTail ds (k + 1)).length)
        (pos (-1) 8 4)) =
      Position.translate (rowOffset n m ds k)
        (Position.translate ((probeDriver (rowParity k)).origin (probeTail ds k).length)
          (pos (-1) 25 4)) := by
  rw [rowOffset_succ, probeTail_length_succ]
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, Driver.origin_apply, probeDriver, pos] <;> ring

/-- The next reset head guard belongs to the preceding reset's exact
must-write set, independently of any initial assembly or cut assumption. -/
theorem next_reset_headGuard_mem (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (k : ℕ) :
    Position.translate (rowOffset n m ds (k + 1))
      (Position.translate ((probeDriver (rowParity (k + 1))).origin (probeTail ds (k + 1)).length)
        (pos (-1) 8 4)) ∈
      (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mustWrite := by
  rw [next_reset_headGuard_eq_mark]
  obtain ⟨pl, hpl, hp⟩ := reset_head_cell_mem S (rowParity k) (probeTail ds k).length
    (-1, 25, 4) (writes_mem (rowParity k)).2.2.1
  change _ ∈ ((resetScheduleAt S (rowOffset n m ds k) (rowParity k)
    (probeTail ds k).length).map (·.position)).toFinset
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨shiftPlacement S (rowOffset n m ds k) pl,
    List.mem_map.mpr ⟨pl, hpl, rfl⟩, ?_⟩
  change Position.translate _ pl.position = _
  rw [hp, show pos (-1) 25 4 = cellPos (-1, 25, 4) from rfl, probe_origin_cp]

/-- The semantic reset-write certificate supplies the same head guard at
the next generation. This adapter uses its existing `marks` field. -/
theorem next_reset_headGuard_occupied (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (k : ℕ) (st : S.State)
    (hW : ResetWritesAt S st (rowOffset n m ds k) (rowParity k) (probeTail ds k).length) :
    ¬ Configuration.Vacant st.1
      (Position.translate (rowOffset n m ds (k + 1))
        (Position.translate ((probeDriver (rowParity (k + 1))).origin (probeTail ds (k + 1)).length)
          (pos (-1) 8 4))) := by
  rw [next_reset_headGuard_eq_mark]
  intro hv
  exact hW.marks.1 ((vacant_unshift_iff S (rowOffset n m ds k) st _).mpr hv)

end Tile.Section4.Round3.ProbeRowProducers

#print axioms Tile.Section4.Round3.ProbeRowProducers.later_occupied_has_producer
#print axioms Tile.Section4.Round3.ProbeRowProducers.next_reset_headGuard_mem
#print axioms Tile.Section4.Round3.ProbeRowProducers.next_reset_headGuard_occupied
