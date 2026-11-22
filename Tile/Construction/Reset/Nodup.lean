/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Reset
public import Tile.Construction.Probe.RowHistorySeparation
public import Tile.Construction.Native.ProbeTailLawU
public import Tile.Construction.Passes.Driver

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.Nodup

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset

/-- Position distinctness needs only local template distinctness and geometric
separation; route and inventory certificates play no part. -/
theorem pass_positions_nodup_of_geometry
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (hlocal : ∀ s b, ((G.template s b).map Prod.fst).Nodup)
    (hseparated : ∀ j, 1 ≤ j → ∀ s b s' b',
      ∀ q ∈ G.template s b, ∀ q' ∈ G.template s' b',
      Position.translate (G.origin j) q.1 ≠ q'.1) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  intro s w
  induction w generalizing s with
  | nil =>
      simp [Tile.Construction.Passes.Driver.Driver.passSchedule]
  | cons b w ih =>
      change ((G.stationSchedule S s b w.length ++
        G.passSchedule S (G.step s b) w).map
          (fun pl => pl.position)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, ih (G.step s b), ?_⟩
      · have hloc := hlocal s b
        have ht := hloc.map (Position.translate_injective (G.origin w.length))
        simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.placed,
          List.map_map, Function.comp_def,
          Move.toPlacement_position, translateMove] using ht
      · intro x hx y hy he
        have hleft :
            ∃ u ∈ G.template s b,
              x = Position.translate (G.origin w.length) u.1 := by
          simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
              Tile.Construction.Passes.Driver.Driver.placed,
            List.map_map] at hx
          obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
          exact ⟨u, hu, by
            simpa only [Function.comp_def,
              Move.toPlacement_position, translateMove] using hx.symm⟩
        obtain ⟨pl, hpl, hpy⟩ := List.mem_map.mp hy
        obtain ⟨t, ht, u', hu', hplu⟩ :=
          (G.mem_passSchedule S (G.step s b) w pl).mp hpl
        have hright : y = Position.translate (G.origin t.2.2.length) u'.1 := by
          calc
            y = pl.position := hpy.symm
            _ = Position.translate (G.origin t.2.2.length) u'.1 := by
              rw [hplu]
              rfl
        obtain ⟨u, hu, hleft'⟩ := hleft
        have hlen := G.stations_length_lt (G.step s b) w t ht
        have hj : 1 ≤ w.length - t.2.2.length := by omega
        have hsum :
            t.2.2.length + (w.length - t.2.2.length) = w.length := by omega
        have hpos :
            Position.translate (G.origin (w.length - t.2.2.length)) u.1 =
              u'.1 := by
          apply Position.translate_injective (G.origin t.2.2.length)
          calc
            Position.translate (G.origin t.2.2.length)
                (Position.translate (G.origin (w.length - t.2.2.length)) u.1) =
              Position.translate (G.origin (t.2.2.length +
                (w.length - t.2.2.length))) u.1 :=
                (G.translate_origin_add _ _ _).symm
            _ = Position.translate (G.origin w.length) u.1 := by rw [hsum]
            _ = Position.translate (G.origin t.2.2.length) u'.1 :=
                hleft'.symm.trans (he.trans hright)
        exact (hseparated _ hj s b t.1 t.2.1 u hu u' hu') hpos

/-- All stations of a driver with universal separation write different cells,
without any entry-state satisfiability or run existence. -/
theorem pass_positions_nodup
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (index : PortIndex d A) (O : G.Obligations S index) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  apply pass_positions_nodup_of_geometry S G
  · intro s b
    have h := O.nodup s b false (by intro hf; cases hf)
    exact (List.nodup_append.mp
      (show ((G.template s b).map Prod.fst ++
        ([G.exit s b false].map Prod.fst)).Nodup by
          simpa only [List.map_append] using h)).1
  · exact O.separated

/-- Translation preserves source-geometric PROBE position distinctness. -/
theorem probe_positions_nodup_offset (S : System 3 Label) (p : Parity)
    (v : Position 3) (s : PState) (w : List Bool) :
    ((((Tile.Construction.Probe.Probe.probeDriver p).offset v).passSchedule S s w).map
      (fun pl => pl.position)).Nodup := by
  set_option backward.isDefEq.respectTransparency false in
    rw [Tile.Construction.Probe.RowTransport.offset_passSchedule]
  have h := pass_positions_nodup_of_geometry S (Tile.Construction.Probe.Probe.probeDriver p)
    (Tile.Construction.Probe.Probe.probe_template_nodup p)
        (Tile.Construction.Probe.Probe.probeExtent p).separated s w
  have ht := h.map (Position.translate_injective v)
  simpa only [List.map_map, Tile.Construction.Probe.RowTransport.shiftPlacement, Function.comp_def]
      using ht

/-- A generic list-level adapter used for both reset-internal and
stage-to-stage composition. -/
theorem positions_nodup_append {A : Type} [DecidableEq A]
    (S : System 3 A) (a b : List S.Placement)
    (ha : (a.map (fun z => z.position)).Nodup)
    (hb : (b.map (fun z => z.position)).Nodup)
    (hab : ∀ x ∈ a, ∀ y ∈ b, x.position ≠ y.position) :
    ((a ++ b).map (fun z => z.position)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨ha, hb, ?_⟩
  intro x hx y hy he
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hy
  exact hab p hp q hq (hpx.trans (he.trans hqy.symm))

/-- Tail has distinct positions by the literal tail_nodup checker. -/
theorem tail_positions_nodup (S : System 3 Label) (p : Parity) :
    (((tailMoves p).map (Move.toPlacement S)).map
      (fun z => z.position)).Nodup := by
  have ht : ((tailMoves p ++ [dec (colHead p true)]).map Prod.fst).Nodup := by
    have h := nodup_mv _ (tail_nodup p)
    simpa only [tailMoves, mv, List.map_append, List.map_cons,
      List.map_nil] using h
  have hh : ((tailMoves p).map Prod.fst).Nodup := by
    exact (List.nodup_append.mp (by
      simpa only [List.map_append] using ht)).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hh

/-- Whole column-pass positions distinct for all reset lengths and parities. -/
theorem columns_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount)
    (p : Parity) (n : ℕ) :
    (((resetDriver p n).passSchedule S true (resetWord n)).map
      (fun z => z.position)).Nodup :=
  pass_positions_nodup S (resetDriver p n) _
    (reset_obligations S hphysics p n) true (resetWord n)

/-- The final head path has pairwise distinct positions. -/
theorem head_positions_nodup (S : System 3 Label) (p : Parity) (n : ℕ) :
    (((headMoves p n).map (Move.toPlacement S)).map
      (fun z => z.position)).Nodup := by
  have hh : ((headMoves p n ++ [resetExit p n]).map Prod.fst).Nodup := by
    have h := nodup_mv_atL (col (-(n : ℤ)))
      (resetHead p ++ [nextLu p]) (head_nodup p)
    simpa only [headMoves, resetExit, mv, atL,
      List.map_append, List.map_cons, List.map_nil] using h
  have hn : ((headMoves p n).map Prod.fst).Nodup := by
    exact (List.nodup_append.mp (by
      simpa only [List.map_append] using hh)).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hn

/-- Tail positions differ from all column positions; the true head column
is included. This is the checked sep_tail_col, not a run claim. -/
theorem tail_columns_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (tailMoves p).map (Move.toPlacement S))
    (hy : y ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    x.position ≠ y.position := by
  obtain ⟨k, e, hke, hpos⟩ := col_placement S p n y hy
  have hk : k ≤ n := by
    rcases hke with ⟨rfl, _⟩ | ⟨hk, _⟩ <;> omega
  obtain ⟨s, hs⟩ : ∃ s : Bool, e ∈ colT p s := by
    rcases hke with ⟨_, he⟩ | ⟨_, he⟩
    · exact ⟨true, he⟩
    · exact ⟨false, he⟩
  have hbad : (decide (((k : ℤ) - n) - 0 ≤ 0)) = true := by
    simp only [decide_eq_true_eq]
    omega
  have hmiss := tail_miss S p ((colT p s).map Entry.cell)
    (fun d => decide (d ≤ 0)) (sep_tail_col p s)
    (Entry.cell e) (mem_cells_map hs) ((k : ℤ) - n) hbad x hx
  intro he
  exact hmiss (hpos.symm.trans he.symm)

/-- The tail differs from the head route, including length zero. -/
theorem tail_head_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (tailMoves p).map (Move.toPlacement S))
    (hy : y ∈ (headMoves p n).map (Move.toPlacement S)) :
    x.position ≠ y.position := by
  obtain ⟨e, he, hpos⟩ := head_placement S p n y hy
  have hec : (Entry.cell e) ∈ headCells p := by
    exact List.mem_map_of_mem (List.mem_append_left _ he)
  have hbad : (decide ((-(n : ℤ)) - 0 ≤ 0)) = true := by
    simp only [decide_eq_true_eq]
    omega
  have hmiss := tail_miss S p (headCells p)
    (fun d => decide (d ≤ 0)) (sep_tail_head p)
    (Entry.cell e) hec (-(n : ℤ)) hbad x hx
  intro heq
  exact hmiss (hpos.symm.trans heq.symm)

/-- Every column write differs from every head-path write. -/
theorem columns_head_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (resetDriver p n).passSchedule S true (resetWord n))
    (hy : y ∈ (headMoves p n).map (Move.toPlacement S)) :
    x.position ≠ y.position := by
  obtain ⟨e, he, hpos⟩ := head_placement S p n y hy
  have hec : (Entry.cell e) ∈ headCells p := by
    exact List.mem_map_of_mem (List.mem_append_left _ he)
  have hbad : ∀ k : ℕ, k ≤ n →
      (decide ((-(n : ℤ)) - ((k : ℤ) - n) ≤ 0)) = true := by
    intro k _
    simp only [decide_eq_true_eq]
    omega
  have hmiss := col_miss S p n (headCells p)
    (fun d => decide (d ≤ 0))
    (fun s => sep_col_head p s) (Entry.cell e) hec
    (-(n : ℤ)) hbad x hx
  intro heq
  exact hmiss (hpos.symm.trans heq.symm)

/-- No duplicate physical cell in the three-part reset schedule. -/
theorem resetSchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount) (p : Parity) (n : ℕ) :
    ((resetSchedule S p n).map (fun z => z.position)).Nodup := by
  have hc := columns_positions_nodup S hphysics p n
  have hh := head_positions_nodup S p n
  have hch := positions_nodup_append S
    ((resetDriver p n).passSchedule S true (resetWord n))
    ((headMoves p n).map (Move.toPlacement S))
    hc hh (fun x hx y hy => columns_head_ne S p n x y hx hy)
  have ht := tail_positions_nodup S p
  have hresult := positions_nodup_append S
    ((tailMoves p).map (Move.toPlacement S))
    ((resetDriver p n).passSchedule S true (resetWord n) ++
      (headMoves p n).map (Move.toPlacement S))
    ht hch (by
      intro x hx y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact tail_columns_ne S p n x y hx hy
      · exact tail_head_ne S p n x y hx hy)
  simpa only [resetSchedule, List.append_assoc] using hresult

/-- The real row-offset reset inherits uniqueness by injective translation. -/
theorem resetScheduleAt_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount)
    (v : Position 3) (p : Parity) (n : ℕ) :
    ((Tile.Construction.Probe.RowLedger.resetScheduleAt S v p n).map
      (fun z => z.position)).Nodup := by
  have h := resetSchedule_positions_nodup S hphysics p n
  have h' := h.map (Position.translate_injective v)
  simpa only [Tile.Construction.Probe.RowLedger.resetScheduleAt, List.map_map,
    Function.comp_def] using h'

end Tile.Construction.Reset.Nodup

#print axioms Tile.Construction.Reset.Nodup.pass_positions_nodup
#print axioms Tile.Construction.Reset.Nodup.positions_nodup_append
#print axioms Tile.Construction.Reset.Nodup.resetSchedule_positions_nodup
#print axioms Tile.Construction.Reset.Nodup.resetScheduleAt_positions_nodup
