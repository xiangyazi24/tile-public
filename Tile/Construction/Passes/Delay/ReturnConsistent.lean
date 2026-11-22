/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.ReturnParents
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Passes.Delay.ContinuingIndexed
import Tile.Construction.Passes.Delay.StagePrefixContacts
import Tile.Construction.Reset.Nodup
import Tile.Construction.Passes.Delay.RouteDriver
import Tile.Construction.Passes.Delay.StageBoxes
import Tile.Construction.Passes.Delay.HeadGeometry

/-! Position uniqueness of the complete original DELAY idle and tail return
pieces. The tail keeps the exact emitted suffix; the idle keeps its full
source prefix. No whole-generation station/deposit separation is claimed.
the source analysis/the source analysis supply the source-derived schedule and prefix separation
route.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Stage.J
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece NativeFrame StringMove)
open Tile.Construction.Intake.DeliveryMoves (placed)

private theorem translate_zero (q : Position 3) :
    Position.translate (pos 0 0 0) q = q := by
  funext d
  fin_cases d <;> simp [Position.translate_apply,pos]

private abbrev DM := PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label

private def segs (μ : Mode) (p : Parity) (k : DKey) (L : Nat) : List DM :=
  (List.range L).reverse.flatMap fun i =>
    segmentPiece μ p k (decide (i + 1 = L))
      (-1 + 32 * ((i + 1 : Nat) : Int)) 0

private def returnCore (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) : List DM :=
  [(pos (-1 + 32 * (L : Int)) 8 5, tailForkTile μ p k)] ++
    segs μ p k L ++
    headPiece μ p k (nextLaunch μ p k) (-1) 0

/-! An EXACT source-segment/Driver-station equality, including
    the source shift rather than an independently chosen offset. -/
private theorem station_positions_eq (μ : Mode) (p : Parity) (s : DState)
    (first : Bool) (m : Nat) :
    (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).stationSchedule
      refDly first false m).map (fun pl => pl.position)) =
    ((segmentPiece μ p (keyOf s) first
      (-1 + 32 * ((m + 1 : Nat) : Int)) 0).map Prod.fst) := by
  have ho := Tile.Construction.Passes.Delay.Stage.route_origin μ p s m
  have hoff :
      pos ((-1 + 32 * ((m + 1 : Nat) : Int)) - 31) 0 0 =
        (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).origin m := by
    rw [ho]
    funext d
    fin_cases d <;>
      simp [Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega
  simp only [Driver.stationSchedule, Driver.placed, List.map_map,
    Function.comp_def, Move.toPlacement_position]
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  rw [hoff]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Delay.RouteDriver.routeDriver]

/-! The driver starts with true ONLY at the first/highest segment.
    All subsequent states are false, exactly matching decide (i+1=L).
    The literal list order is reversed range, not range. -/
private theorem scheduled_segments_positions (μ : Mode) (p : Parity)
    (s : DState) (L : Nat) :
    ∀ m : Nat, m ≤ L →
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly (decide (m = L)) (List.replicate m false)).map
          (fun pl => pl.position)) =
      (((List.range m).reverse.flatMap fun i =>
        segmentPiece μ p (keyOf s) (decide (i + 1 = L))
          (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp [Driver.passSchedule]
  | succ m ih =>
      intro hm
      have hlt : m < L := by omega
      have hfalse : decide (m = L) = false := by
        simp [Nat.ne_of_lt hlt]
      have hstep :
          (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).step
            (decide (m + 1 = L)) false = decide (m = L) := by
        simp [Tile.Construction.Passes.Delay.RouteDriver.routeDriver, hfalse]
      rw [List.replicate_succ]
      have hcons := Driver.passSchedule_cons
        (D := Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s) refDly
        (decide (m+1=L)) false (List.replicate m false)
      rw [hcons, List.map_append, List.length_replicate, hstep,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, List.map_append]
      rw [station_positions_eq μ p s (decide (m + 1 = L)) m]
      rw [ih (by omega)]

private theorem segs_nodup (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (L : Nat) :
    ((segs μ p (keyOf s) L).map Prod.fst).Nodup := by
  have O := Tile.Construction.Passes.Delay.RouteDriver.route_obligations
    refDly refDly_tileSet refDly_pos μ p s hs
  have h := Tile.Construction.Reset.Nodup.pass_positions_nodup
    refDly (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s)
      (canonicalIndex refDly.tileSet) O true (List.replicate L false)
  have heq :
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly true (List.replicate L false)).map
          (fun pl => pl.position)) =
      ((segs μ p (keyOf s) L).map Prod.fst) := by
    simpa [segs] using
      (scheduled_segments_positions μ p s L L (Nat.le_refl L))
  rw [heq] at h
  exact h

/-! A segment at j=i+1 is an actual translated canonical template.
    These bounds are derived from segment_boundary_bounds, without deciding
    any new finite collection or replacing the source list. -/
private theorem segment_member_bounds (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (i : Nat) (q : Position 3)
    (hq : q ∈
      (segmentPiece μ p k first
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) :
    (32 * (i : Int) - 1 ≤ q 0 ∧ q 0 ≤ 32 * (i : Int) + 32) ∧
    (q 0 ≤ 32 * (i : Int) → q 2 = 5) ∧
    (32 * (i : Int) + 31 ≤ q 0 → q 2 ≠ 5) := by
  have hoff :
      pos ((-1 + 32 * ((i + 1 : Nat) : Int)) - 31) 0 0 =
        pos (32 * (i : Int)) 0 0 := by
    funext d
    fin_cases d <;> simp [pos] <;> omega
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift, hoff] at hq
  simp only [List.map_map, Function.comp_def] at hq
  obtain ⟨v, hv, hqv⟩ := List.mem_map.mp hq
  have hb : v.1 ∈ segmentPositions first := by
    have hp :
        v.1 ∈ ((segmentPiece μ p k first 31 0).map Prod.fst) :=
      List.mem_map_of_mem hv
    simpa only [segmentPiece_positions] using hp
  obtain ⟨hlo, hhi, hlow, hhigh⟩ :=
    Tile.Construction.Passes.Delay.RouteDriver.segment_boundary_bounds first v.1 hb
  have hx : q 0 = 32 * (i : Int) + v.1 0 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  have hz : q 2 = v.1 2 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro h
    exact hz.trans (hlow (by omega))
  · intro h he
    exact (hhigh (by omega)) (by omega)

/-! The start fork is NOT a station exit. It must be checked separately. -/
private theorem fork_avoids_segs (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉
      ((segs μ p k L).map Prod.fst) := by
  intro h
  obtain ⟨v, hv, hveq⟩ := List.mem_map.mp h
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  have hb := segment_member_bounds μ p k (decide (i + 1 = L))
    i v.1 (List.mem_map_of_mem hvi)
  have hx : v.1 0 = -1 + 32 * (L : Int) := by
    rw [hveq]
    rfl
  have hz : v.1 2 = 5 := by
    rw [hveq]
    rfl
  by_cases hlast : i + 1 = L
  · exact (hb.2.2 (by omega)) hz
  · have hbefore : i + 1 < L := by omega
    have hupper := hb.1.2
    omega

/-! head_parent_fresh handles L=0; for L>0 fork is far east. -/
private theorem fork_avoids_head (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉ headGeom := by
  intro h
  cases L with
  | zero =>
      have h' : pos (-1) 8 5 ∈ headGeom := by simpa using h
      exact Tile.Construction.Passes.Delay.HeadGeometry.head_parent_fresh
        (List.mem_append.mpr (Or.inl h'))
  | succ n =>
      have hh := (Tile.Construction.Passes.Delay.StageBoxes.head_rect
        (pos (-1 + 32 * ((n + 1 : Nat) : Int)) 8 5) h).2.1
      change -1 + 32 * ((n+1 : Nat) : Int) ≤ 1 at hh
      omega

/-! Head/segment disjointness: j=1 uses the existing same-generation
    source fact. j>=2 is outside the head's x rectangle. -/
private theorem segs_avoid_head (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    ∀ q ∈ ((segs μ p k L).map Prod.fst),
      ∀ r ∈ headGeom, q ≠ r := by
  intro q hq r hr heq
  obtain ⟨v, hv, hvq⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  by_cases iz : i = 0
  · subst i
    have hzero :
        (-1 + 32 * (((0 : Nat) + 1 : Nat) : Int)) = 31 := by norm_num
    simp only [hzero] at hvi
    have hs :
        v.1 ∈ segmentPositions (decide ((0 : Nat) + 1 = L)) := by
      have hm : v.1 ∈ (segmentPiece μ p k (decide ((0 : Nat)+1=L)) 31 0).map Prod.fst :=
        List.mem_map_of_mem hvi
      simpa only [segmentPiece_positions] using hm
    have hapart := Tile.Construction.Passes.Delay.StageBoxes.segment_same_head_apart
      (decide ((0 : Nat) + 1 = L)) 0 (Or.inl rfl)
      v.1 hs r hr
    apply hapart
    have hvr : v.1 = r := hvq.trans heq
    simpa only [mul_zero,translate_zero] using hvr
  · have hi1 : 1 ≤ i := by omega
    have hb := segment_member_bounds μ p k (decide (i + 1 = L))
      i v.1 (List.mem_map_of_mem hvi)
    have hh : r 0 ≤ 1 := (Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr).2.1
    have hvr : v.1 = r := hvq.trans heq
    rw [hvr] at hb
    omega

/-! All three actual blocks: fork, reversed segments, head. -/
private theorem returnCore_nodup (μ : Mode) (p : Parity)
    (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    ((returnCore μ p (keyOf s) L).map Prod.fst).Nodup := by
  have hseg := segs_nodup μ p s hs L
  have hhead : headGeom.Nodup :=
    (List.nodup_append.mp Tile.Construction.Passes.Delay.HeadGeometry.head_exit_nodup).1
  have hsh :
      (((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hseg, hhead, ?_⟩
    intro q hq r hr heq
    exact segs_avoid_head μ p (keyOf s) L q hq r hr heq
  have hf :
      pos (-1 + 32 * (L : Int)) 8 5 ∉
        ((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom := by
    simp only [List.mem_append, not_or]
    exact ⟨fork_avoids_segs μ p (keyOf s) L, fork_avoids_head L⟩
  have hcore := List.nodup_cons.mpr ⟨hf, hsh⟩
  unfold returnCore
  simpa only [List.singleton_append, List.map_cons, List.map_append,
    List.map_nil, headPiece_positions,List.cons_append,List.nil_append] using hcore

/-- The exact emitted delayTail retains its fork, all reversed source
segments and head after removing only its actual old prefix. -/
theorem delayTail_placed_positions_nodup (run : DelayRun)
    (deposit : ∃ phase bit first final,
      run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayTail run deposit continuing).moves f.turn)).map
        Prod.fst).Nodup := by
  let L := run.word.bits.length
  have hs :
      Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true :=
    continuing
  have hcore := returnCore_nodup run.mode run.parity run.finalState hs L
  have heq :
      (((SourcePiece.delayTail run deposit continuing).moves f.turn).map
        Prod.fst) =
      ((returnCore run.mode run.parity run.key L).map Prod.fst) := by
    simp only [SourcePiece.moves, Tile.Construction.Passes.Delay.Cube.drop_continuing,
      returnCore, segs, List.map_map, Function.comp_def,
      zero_sub, zero_add]
    rfl
  have hsrc :
      (((SourcePiece.delayTail run deposit continuing).moves f.turn).map
        Prod.fst).Nodup := by
    rw [heq]
    exact hcore
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _ hsrc

open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.StructuralRouteGeometry

private def idlePre (μ : Mode) (p : Parity) (s : DState)
    (L : Nat) : List DM :=
  prefixPiece μ p (keyOf s) (-1 + 32 * (L : Int)) 0

private def preOffset (L : Nat) : Position 3 :=
  pos (32 * ((L : Int) - 1)) 0 0

private def segOffset (i : Nat) : Position 3 :=
  pos (32 * (i : Int)) 0 0

/-! Source prefix form, derived using FULL original prefixPiece_shift. -/
private theorem prefix_position_form
    (μ : Mode) (p : Parity) (s : DState)
    (L : Nat) (a : Position 3)
    (ha : a ∈ (idlePre μ p s L).map Prod.fst) :
    ∃ u ∈ serialPrefixPositions (keyOf s),
      a = Position.translate (preOffset L) u := by
  change a ∈
    (prefixPiece μ p (keyOf s) (-1 + 32 * (L : Int)) 0).map Prod.fst at ha
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift] at ha
  simp only [List.map_map, Function.comp_def, translateMove] at ha
  obtain ⟨v, hv, hav⟩ := List.mem_map.mp ha
  have hu : v.1 ∈ serialPrefixPositions (keyOf s) := by
    have h : v.1 ∈
        (prefixPiece μ p (keyOf s) 31 0).map Prod.fst :=
      List.mem_map_of_mem hv
    simpa only [prefixPiece_positions] using h
  refine ⟨v.1, hu, ?_⟩
  have he : (-1 + 32 * (L : Int)) - 31 =
      32 * ((L : Int) - 1) := by omega
  simpa only [preOffset, he] using hav.symm

/-! Checked prefix source Nodup, transported injectively. -/
private theorem idlePre_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    ((idlePre μ p s L).map Prod.fst).Nodup := by
  have he : (-1 + 32 * (L : Int)) - 31 =
      32 * ((L : Int) - 1) := by omega
  have h := (Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup μ p s).map
    (Position.translate_injective (preOffset L))
  change
    ((prefixPiece μ p (keyOf s) (-1 + 32 * (L : Int)) 0).map
      Prod.fst).Nodup
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift]
  simpa only [List.map_map, Function.comp_def, translateMove,
    preOffset, he] using h

/-! Exact shifted source segment positions, not invented templates. -/
private theorem segment_position_form
    (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (i : Nat) (b : Position 3)
    (hb : b ∈
      (segmentPiece μ p k first
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) :
    ∃ v ∈ segmentPositions first,
      b = Position.translate (segOffset i) v := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hb
  simp only [List.map_map, Function.comp_def, translateMove] at hb
  obtain ⟨mv, hmv, hmb⟩ := List.mem_map.mp hb
  have hv : mv.1 ∈ segmentPositions first := by
    have hp : mv.1 ∈
        (segmentPiece μ p k first 31 0).map Prod.fst :=
      List.mem_map_of_mem hmv
    simpa only [segmentPiece_positions] using hp
  refine ⟨mv.1, hv, ?_⟩
  have he : (-1 + 32 * ((i + 1 : Nat) : Int)) - 31 =
      32 * (i : Int) := by omega
  simpa only [segOffset, he] using hmb.symm

/-! The original prefix omits the actual fork at every translated column. -/
private theorem idlePre_avoids_fork
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
      a ≠ pos (-1 + 32 * (L : Int)) 8 5 := by
  intro a ha heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  have hf :
      Position.translate (preOffset L) (pos 31 8 5) =
        pos (-1 + 32 * (L : Int)) 8 5 := by
    funext d
    fin_cases d <;>
      simp [preOffset, Position.translate_apply, pos] <;> omega
  have hueq : u = pos 31 8 5 := by
    apply Position.translate_injective (preOffset L)
    calc
      Position.translate (preOffset L) u = a := hau.symm
      _ = pos (-1 + 32 * (L : Int)) 8 5 := heq
      _ = Position.translate (preOffset L) (pos 31 8 5) := hf.symm
  have hmem : u ∈
      (prefixPiece μ p (keyOf s) 31 0).map Prod.fst := by
    simpa only [prefixPiece_positions] using hu
  exact (Tile.Construction.Passes.Delay.ContinuingIndexed.prefix_position_avoids
    μ p s hs 5) (hueq ▸ hmem)

/-! The only near segment is the highest j=L, handled by the checked
    boundary_segment_apart at m=0,n=0; j<L uses symbolic x bounds. -/
private theorem idlePre_avoids_segs
    (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ b ∈ (segs μ p (keyOf s) L).map Prod.fst, a ≠ b := by
  intro a ha b hb heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  obtain ⟨mv, hmv, hmb⟩ := List.mem_map.mp hb
  have hflat : mv ∈ (List.range L).reverse.flatMap (fun i =>
      segmentPiece μ p (keyOf s) (decide (i + 1 = L))
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0) := hmv
  obtain ⟨i, hi, hmi⟩ := List.mem_flatMap.mp hflat
  have hiL : i < L := by
    have hi' : i ∈ List.range L := by simpa using hi
    exact List.mem_range.mp hi'
  have hbseg :
      b ∈ (segmentPiece μ p (keyOf s) (decide (i + 1 = L))
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst :=
    List.mem_map.mpr ⟨mv, hmi, hmb⟩
  obtain ⟨v, hv, hbv⟩ :=
    segment_position_form μ p (keyOf s) (decide (i + 1 = L))
      i b hbseg
  by_cases htop : i + 1 = L
  · have hshift : segOffset i = preOffset L := by
      funext d
      fin_cases d <;> simp [segOffset, preOffset, pos] <;> omega
    have huv : u = v := by
      apply Position.translate_injective (preOffset L)
      calc
        Position.translate (preOffset L) u = a := hau.symm
        _ = b := heq
        _ = Position.translate (preOffset L) v := by
          simpa only [hshift] using hbv
    have hcontact :=
      Tile.Construction.Passes.Delay.StagePrefixContacts.boundary_segment_apart
        (serialPrefixPositions (keyOf s))
        (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s))
        (decide (i + 1 = L)) 0 0
        (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by intro _ hn; omega)
        u hu v hv
    have hcanonical : u ≠ v := by
      simpa only [mul_zero,translate_zero] using hcontact
    exact hcanonical huv
  · have hbefore : i + 1 < L := by omega
    have hleft :=
      (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s)
        u hu).1
    have hright := (segment_member_bounds
      μ p (keyOf s) (decide (i + 1 = L)) i b hbseg).1.2
    have hax : a 0 = 32 * ((L : Int) - 1) + u 0 := by
      rw [hau]
      simp [preOffset, Position.translate_apply, pos]
    have hxeq := congrFun heq (0 : Fin 3)
    omega

/-! Fixed-shape local fact, not a stock/pass census. -/
private theorem head_y8_above_tail :
    ∀ r ∈ headGeom, r 1 = 8 → 6 ≤ r 2 := by
  decide

private theorem idle_prefix_yz (phase : Nat) :
    ∀ u ∈ serialPrefixPositions (.idle phase),
      u 1 ≤ 8 ∧ u 2 ≤ 5 := by
  intro u hu
  change u ∈
    (List.finRange (tailPoints 31 0 false).length).map
      (fun i => pointPosition (point (tailPoints 31 0 false) i)) at hu
  obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hu
  have hpoint : point (tailPoints 31 0 false) i ∈
      tailPoints 31 0 false :=
    List.getElem_mem i.isLt
  have hb := Tile.Construction.Passes.Delay.Cube.tail_box 31 false _ hpoint
  rcases hb with ⟨_, _, _, hy, _, hz⟩
  exact ⟨hy, hz⟩

/-! L>0 uses boundary_head_apart. L=0: the old tail has
    y<=8,z<=5, while head at y=8 requires z>=6. -/
private theorem idlePre_avoids_head
    (μ : Mode) (p : Parity) (s : DState)
    (phase : Nat) (hk : keyOf s = .idle phase)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ r ∈ headGeom, a ≠ r := by
  intro a ha r hr heq
  obtain ⟨u, hu, hau⟩ := prefix_position_form μ p s L a ha
  cases L with
  | zero =>
      have hlow : u 1 ≤ 8 ∧ u 2 ≤ 5 := by
        rw [hk] at hu
        exact idle_prefix_yz phase u hu
      have hhead := Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr
      have hylow : 8 ≤ r 1 := hhead.2.2.1
      have hlevel : r 1 = 8 := by
        have hy := congrFun (hau.symm.trans heq) (1 : Fin 3)
        simp [preOffset, Position.translate_apply, pos] at hy
        omega
      have hz := congrFun (hau.symm.trans heq) (2 : Fin 3)
      simp [preOffset, Position.translate_apply, pos] at hz
      have habove := head_y8_above_tail r hr hlevel
      omega
  | succ m =>
      have hnonneg : 0 ≤ ((m + 1 : Nat) : Int) - 1 := by omega
      have hapart :=
        Tile.Construction.Passes.Delay.StagePrefixContacts.boundary_head_apart
          (serialPrefixPositions (keyOf s))
          (Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s))
          (((m + 1 : Nat) : Int) - 1) 0 hnonneg
          u hu r hr
      apply hapart
      simpa only [preOffset, mul_zero] using hau.symm.trans heq

/-! The actual fork, reverse segments, head, in that order. -/
private theorem idlePre_avoids_returnCore
    (μ : Mode) (p : Parity) (s : DState)
    (phase : Nat) (hk : keyOf s = .idle phase)
    (L : Nat) :
    ∀ a ∈ (idlePre μ p s L).map Prod.fst,
    ∀ b ∈ (returnCore μ p (keyOf s) L).map Prod.fst,
      a ≠ b := by
  have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true := by
    rw [hk]
    rfl
  intro a ha b hb
  simp only [returnCore, List.map_append, List.map_cons,
    List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false,or_assoc] at hb
  rcases hb with hf | hrest
  · subst b
    exact idlePre_avoids_fork μ p s hs L a ha
  · rcases hrest with hseg | hhead
    · exact idlePre_avoids_segs μ p s L a ha b hseg
    · exact idlePre_avoids_head μ p s phase hk L a ha b hhead

/-! FULL source-list equality, with original delayTile j and original
    retained prefix. No equality between old and fresh complete tiles. -/
private theorem delayIdle_original_moves_eq
    (run : DelayRun) (phase : Nat)
    (hkey : run.key = .idle phase) (j : Fin 4) :
    (SourcePiece.delayIdle run phase hkey).moves j =
      ((idlePre run.mode run.parity run.finalState
          run.word.bits.length ++
        returnCore run.mode run.parity (keyOf run.finalState)
          run.word.bits.length).map fun m =>
            (m.1, Tile.Construction.Passes.Out.OutgoingSource.delayTile j m.2)) := by
  have hk : keyOf run.finalState = .idle phase := hkey
  rw [hk]
  simp only [SourcePiece.moves, idlePre, returnCore, segs,
    continuingPiece, zero_sub, zero_add, List.append_assoc,
    List.map_append]
  simp only [hk]

/-! EXACT PUBLIC ORIGINAL delayIdle, no assumptions beyond hkey. -/
theorem delayIdle_placed_positions_nodup (run : DelayRun)
    (phase : Nat) (hkey : run.key = .idle phase)
    (f : NativeFrame) :
    ((placed f ((SourcePiece.delayIdle run phase hkey).moves f.turn)).map
      Prod.fst).Nodup := by
  have hk : keyOf run.finalState = .idle phase := hkey
  have hs : Tile.Construction.Passes.Delay.West.continuing
      (keyOf run.finalState) = true := by
    rw [hk]
    rfl
  let L := run.word.bits.length
  have hp :=
    idlePre_positions_nodup run.mode run.parity run.finalState L
  have hr :=
    returnCore_nodup run.mode run.parity run.finalState hs L
  have hsep :=
    idlePre_avoids_returnCore run.mode run.parity run.finalState
      phase hk L
  have hsource :
      (((idlePre run.mode run.parity run.finalState L ++
        returnCore run.mode run.parity (keyOf run.finalState) L).map
          Prod.fst)).Nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨hp, hr, hsep⟩
  have hraw :
      (((SourcePiece.delayIdle run phase hkey).moves f.turn).map
        Prod.fst).Nodup := by
    rw [delayIdle_original_moves_eq run phase hkey f.turn]
    simpa only [List.map_map, Function.comp_def] using hsource
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _ hraw
end Tile.Construction.Passes.Delay.ReturnConsistent
#check @Tile.Construction.Passes.Delay.ReturnConsistent.delayTail_placed_positions_nodup
#print axioms Tile.Construction.Passes.Delay.ReturnConsistent.delayTail_placed_positions_nodup

#check @Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup
#print axioms Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup

