/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderChainVacancyData

@[expose] public section


/-!
# The delivered Q6SER schedule misses the initial CHAIN/PROBE vacancies

`initialVacNeed S C M ds` is the CHAIN route with its exposed exit, every
PROBE row's required vacancies through `val ds`, and every reset's required
vacancies before `val ds`.  For every delivered word, the actual Q6SER
schedule in the chain frame writes none of these cells.

Method.  Constant-size kernel certificates (`sepX`) compare each of the seven
Q6SER geometries with each CHAIN template, each even-parity PROBE geometry,
the probe handoff and each reset class, and list the only column offsets at
which a contact exists.  The station classification of
`Tile.Construction.Prefix.ReaderChainMaterial` then puts every admitted contact outside the actual
column ranges:

* CHAIN: `P` and `HE` only at offsets 0 and 2, excluded by the station
  columns `0 … C+1`; the trigger meets `TC`, `W`, `HS` only at offsets
  excluded by its column `C-M+3`; a tail geometry meets `HS` only in its own
  column, but tail stations lie strictly east of `C-M+3`.
* PROBE row zero: the trigger's BACKWRITE meets a reader of the other bit at
  the first four probe columns, whose bits are fixed to `1000`; a tail double
  store meets a reader of the other bit in its own column, and the copying
  tail writes the very bit the probe reads there.
* reset zero and the probe handoff: the trigger meets them only four columns
  west of itself, which no reset piece reaches.
* later rows: every Q6SER cell has `y ≤ 25`, every later row `y ≥ 33`.

No word is expanded and no occupied contact is added to a vacancy set.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader (q6serDriver)
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Prefix.ReaderTriggerWord
open Tile.Construction.Probe.RowTransport (mem_offset_stations_iff)
open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity
  tail_length_of_coupling rowDriver_origin)
open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)
open Tile.Construction.Probe.Word (probeWord rowWord val)
open Tile.Construction.Probe.RowReset (posCell pgCells cellPos_posCell)
open Tile.Construction.Probe.LedgerChainSeparation (frameCell row_translate_cp
  row_final_position)
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells probe_y_bounds
  reset_y_bounds)
open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
open Tile.Construction.Prefix.ReaderChainMaterial

/-- Even-parity PROBE geometries are `0 … 3`, odd exactly for the bit `1`. -/
def pgeoEvenB (s : PState) (b : Bool) : Bool :=
  decide (pgeoOf .even s b < 4) && decide (pgeoOf .even s b % 2 = 1 ↔ b = true)

theorem pgeoEvenB_all (s : PState) : ∀ b, pgeoEvenB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem pgeo_even (s : PState) (b : Bool) :
    pgeoOf .even s b < 4 ∧ (pgeoOf .even s b % 2 = 1 ↔ b = true) := by
  have h := pgeoEvenB_all s b
  simpa only [pgeoEvenB, Bool.and_eq_true, decide_eq_true_eq] using h

/-- A Q6SER cell is below every PROBE/reset cell of a later generation. -/
theorem q_cell_miss_later (g : Fin 7) (a b : ℤ) (c : Cell) (hc : c ∈ qgCells g)
    (r : ℕ) (hr : 1 ≤ r) (d : Cell) (hd : (-1 : ℤ) ≤ d.2.1) :
    cp a c ≠ cp b (frameCell r d) := by
  have hyc := List.all_eq_true.mp (q_y_checked g) c hc
  have hc' : c.2.1 ≤ 25 := by simpa using hyc
  intro heq
  have hy := congrArg (fun q : Position 3 => q 1) heq
  simp only [cp, cellPos_one, addCell, col, frameCell, zero_add] at hy
  omega

/-! ## Row geometry with explicit classes and column ranges -/

/-- A placed row move is a cell of the station's own PROBE geometry. -/
theorem row_placed_geometry' (C M : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (j : ℕ) (move : PhysicalMove 3 Label)
    (hm : move ∈ (rowDriver C M ds k).placed s b j) :
    ∃ c ∈ pgCells (pgeoOf (rowParity k) s b),
      move.1 = Position.translate (rowOffset C M ds k) (cp (-(j : ℤ)) c) := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  refine ⟨posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf (rowParity k) s b) := by
      rw [← Tile.Construction.Probe.RowChain.geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate ((rowDriver C M ds k).origin j)
        (Position.translate (rowOffset C M ds k) q.1) = _
    rw [rowDriver_origin, Position.translate_commute]
    congr 1
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp _ _ _

/-- Every reset-required vacancy is a translated class cell, with its column
offset in `[-r, 0]` (the tail exactly at `0`). -/
theorem reset_need_geometry' (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ cls : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p cls,
      ((cls : ℕ) = 0 → a = 0) ∧ -(r : ℤ) ≤ a ∧ a ≤ 0 ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨out, hout, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hout
    simp only [resetSchedule, List.mem_append] at hpl
    rcases hpl with (htail | hcol) | hhead
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl htail
      refine ⟨0, 0, Entry.cell e, ?_, (by intro _; rfl), by omega, le_rfl, ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hcol
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), by omega, by omega, ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), by omega, by omega, ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
    · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hhead
      refine ⟨3, -(r : ℤ), Entry.cell e, ?_, (by norm_num), le_rfl, by omega, ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
  · have heq := Finset.mem_singleton.mp hq
    refine ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _, (by norm_num),
      le_rfl, by omega, ?_⟩
    exact heq

/-! ## Gate 3 -/

section Vacancy

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- **Gate 3.** For every delivered word, the actual Q6SER schedule in the
chain frame writes no cell of `initialVacNeed`: neither the CHAIN route and
exit, nor any PROBE row or reset vacancy of the finite future reserve. -/
theorem delivered_misses_initialVacNeed (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Disjoint (qCells S C (deliveredWord d0 d1 mark c fs body ds))
      (initialVacNeed S C M ds) := by
  have hts : (triggerSuffix ds).length + 2 = M :=
      Tile.Construction.Prefix.ReaderRetFrame.triggerSuffix_length_add_two M ds hlen
  have hts15 : (triggerSuffix ds).length = 15 + 6 * ds.length := triggerSuffix_length ds
  have hr0 : (Tile.Construction.Probe.RowFrame.probeTail ds 0).length = M + 1 :=
    tail_length_of_coupling M ds hlen 0
  rw [Finset.disjoint_left]
  intro p hpQ hpV
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp (List.mem_toFinset.mp hpQ)
  obtain ⟨t, ht, u, hu, hpu⟩ := qSchedule_geometry hpl
  obtain ⟨hg7, hg03, hg4, hg56⟩ :=
    station_geometry_region d0 d1 mark c fs body ds hfs t ht
  have hjC : t.2.2.length < C + 2 := by
    have := q6serDriver.stations_length_lt _ _ t ht
    rw [hC] at this
    exact this
  -- the written cell, in column form
  have hp : p = cp ((C : ℤ) + 1 - t.2.2.length) u := hpos.symm.trans hpu
  simp only [initialVacNeed, Finset.mem_union] at hpV
  rcases hpV with hch | hres
  · -- the CHAIN route and its exit
    have hmem : p ∈ (route (full C M)).map Prod.fst := by
      rw [route_full]
      exact List.mem_toFinset.mp hch
    obtain ⟨x, hx, hpx⟩ := mem_route hmem
    rw [pm_fst] at hpx
    obtain ⟨c', hc', hpc'⟩ := List.mem_map.mp hpx
    have hR := mem_full hx
    refine sepX_sound (q_chain_checked ⟨_, hg7⟩ x.1) hu hc' ?_ (hp.symm.trans hpc'.symm)
    obtain ⟨k, a⟩ := x
    cases k <;> simp only [R] at hR <;>
      simp only [qChainAllow, Bool.not_eq_true', decide_eq_false_iff_not] <;> omega
  · simp only [initialVacantReserve, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range] at hres
    rcases hres with ⟨k, -, hkv⟩ | ⟨k, -, hkv⟩
    · -- PROBE row `k`
      rcases Finset.mem_union.mp hkv with h | h
      · obtain ⟨t', ht', hpos'⟩ := mem_listUnion.mp h
        obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos')
        obtain ⟨c', hc', hcoord⟩ :=
          row_placed_geometry' C M ds k t'.1 t'.2.1 t'.2.2.length move hmove
        rw [row_translate_cp C M ds hlen] at hcoord
        have hpq : cp ((C : ℤ) + 1 - t.2.2.length) u =
            cp ((C : ℤ) + 1 + -(t'.2.2.length : ℤ)) (frameCell k c') :=
          hp.symm.trans (heq.symm.trans hcoord)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · -- row zero: bit-correlated certificate
          have ht0 : t' ∈ (Tile.Construction.Probe.Probe.probeDriver .even).stations pInitial
              (true :: Tile.Construction.Probe.RowFrame.probeTail ds 0) :=
            (mem_offset_stations_iff (Tile.Construction.Probe.Probe.probeDriver .even)
                (rowOffset C M ds 0)
              _ _ t').mp ht'
          obtain ⟨hpg4, hpgbit⟩ := pgeo_even t'.1 t'.2.1
          obtain ⟨hmax, hhead, hsep, htail⟩ := probe_station_bit M ds hlen t' ht0
          refine sepX_sound (q_probe_checked ⟨_, hg7⟩ ⟨_, hpg4⟩) hu
            (List.mem_map.mpr ⟨c', hc', rfl⟩) ?_ hpq
          simp only [qProbeAllow, Bool.not_eq_true', decide_eq_false_iff_not]
          rintro (⟨hg, hpg, hd⟩ | ⟨hg, hpg, hd1, hd2⟩ | ⟨hg, hpg, hd⟩ | ⟨hg, hpg, hd⟩)
          · have hj := hg4 hg
            have hb := hhead (by omega)
            have := hpgbit.mpr hb
            omega
          · have hj := hg4 hg
            have hb := hsep (by omega) (by omega)
            have := hpgbit.mp hpg
            rw [hb] at this
            exact absurd this (by decide)
          · obtain ⟨hj, hbit, hsq⟩ := hg56 (by omega)
            have hl : t.2.2.length = t'.2.2.length := by omega
            have heqs := suffix_eq_of_length hsq (htail (by omega)) (by simp [hl])
            have hbb : t.2.1 = t'.2.1 := (List.cons.inj heqs).1
            have h1 := hpgbit.mp hpg
            rw [← hbb] at h1
            have := hbit.mp h1
            omega
          · obtain ⟨hj, hbit, hsq⟩ := hg56 (by omega)
            have hl : t.2.2.length = t'.2.2.length := by omega
            have heqs := suffix_eq_of_length hsq (htail (by omega)) (by simp [hl])
            have hbb : t.2.1 = t'.2.1 := (List.cons.inj heqs).1
            have h1 := hbit.mpr hg
            rw [hbb] at h1
            have := hpgbit.mpr h1
            omega
        · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk c'
            (probe_y_bounds ⟨_, Tile.Construction.Probe.GuideProducer.pgeoOf_lt _ _ _⟩ c' hc').1 hpq
      · -- the row's handoff
        have heq := Finset.mem_singleton.mp h
        rw [row_final_position] at heq
        have hf : Position.translate (rowOffset C M ds k) (pos 31 2 0) =
            cp ((C : ℤ) + 1) (frameCell k (31, 2, 0)) := by
          simpa only [cp_zero, cellPos, add_zero] using row_translate_cp C M ds hlen k 0 (31, 2, 0)
        have hpq := hp.symm.trans (heq.trans hf)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · refine sepX_sound (q_final_checked ⟨_, hg7⟩) hu (List.mem_singleton_self _) ?_ hpq
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk (31, 2, 0) (by norm_num) hpq
    · -- reset `k`
      obtain ⟨cls, a', c', hc', -, hlo, hhi, heq⟩ := reset_need_geometry' S _ _ _ _ hkv
      rw [row_translate_cp C M ds hlen] at heq
      have hpq := hp.symm.trans heq
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hr0] at hlo
        refine sepX_sound (q_reset_checked ⟨_, hg7⟩ cls) hu (List.mem_map.mpr ⟨c', hc', rfl⟩)
          ?_ hpq
        simp only [qResetAllow, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨hg, -, hd⟩
        have hj := hg4 hg
        omega
      · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk c' (reset_y_bounds _ cls c' hc').1 hpq

end Vacancy

#print axioms delivered_misses_initialVacNeed

end Tile.Construction.Prefix.ReaderChainVacancy
