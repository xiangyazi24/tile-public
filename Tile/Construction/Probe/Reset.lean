/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.ResetData

@[expose] public section


/-!
# The PROBE6 row-to-row reset is physically forced

R4 §6.4: a PROBE6 row (`Tile.Construction.Probe.Probe`) whose key is `continue` (the value was
nonzero) ends at the handoff `(31, 2, 0)` of its last station with the first
tile of the continue tail.  The reset that follows (`c43_r1_r2_seam.pass_sequence`)
walks back west over the row and lands on the LU of the next row, one
generation (`+17` along `y`) up, at the flipped parity:

    continue tail -> for each station m = 0 … n (east to west): lower path
      + west chain + middle fork -> head path -> next row's LU

## Frame and pieces

The PROBE6 frame of `Tile.Construction.Probe.Probe`: the row has `n + 1` stations, the last at
the origin, station `m` (with `m` symbols after it) at `-32 m` (`cp (-m)`, the
column frame of `Tile.Construction.Chain.Chain`).  The generated pieces
(`Tile.Construction.Prefix.ReaderProbeReset`, checked in `Tile.Construction.Probe.ResetData`) are,
at each parity `p`:

* the **tail** `resetTail p` (14 tiles) at the last station, from `(31, 2, 0)`
  to the reset fork `(31, 8, 5)`;
* a **column piece** `colT p s` (78 tiles) at station `m`: the lower path
  (`resetLowerFirst` under the last station, `s = true`; `resetLowerMid` under
  the others) from `(31, 8, 4)`, the west chain, and the middle fork at
  `(-1, 8, 5)`, which is the fork `(31, 8, 5)` of station `m + 1`;
* the **head path** `resetHead p` (51 tiles) at the first station, from
  `(-1, 8, 6)` to `(-1, 18, 0)`, below the next row's LU at `(-1, 18, 1)`.

The column pieces are the stations of a `Tile.Construction.Passes.Driver.Driver` (`returnDriver`,
two states: first column / other columns, pitch `+32`), placed by
`Driver.offset` so that its first station sits at the last probe station
(`resetDriver`).

## Blockers

Every fork `(31, 8, 5)` offers two ways on: the lower path `(31, 8, 4)` and the
upper cell `(31, 8, 6)`.  At station `m ≤ n` the upper cell is the PROBE6 guide
cell of that station (occupied: `Tile.Construction.Probe.GuideProducer`), so the reset goes on
down and west; at the fork west of the first station the lower cell
`(-1, 8, 4)` of the first station, the head guard, is occupied and the reset
turns up into the head path.  The tail also reads the fork `(31, 1, 0)` of the
last station.  The generator derives these blockers from the templates
(`reset_replica`) and checks that they are the only ones.

## Headlines

* `probe_reset_forced`: from `ResetCut` (the fork, the guides of all `n + 1`
  stations and the head guard occupied, the reset footprint and its exit
  vacant, the continue-tail head the only attachable move) there is one
  forced prefix whose placements are exactly `resetSchedule`, whose endpoint
  has exactly one attachable move, `resetExit`, and whose endpoint carries the
  cells the reset writes (`ResetWrites`).
* `resetExit_eq_probe_first`: that move is the launch (the LU of `pInitial`)
  of the PROBE6 driver at the flipped parity, for a row of `n + 1` stations
  one generation up; `ResetWrites` contains that row's exit guards.

The entry move of `ResetCut` is, verbatim, the endpoint move of
`Tile.Construction.Probe.Probe.probe_pass_forced` for a row whose run ends in the `continue`
state `pDone false`; the guides are the cells `Tile.Construction.Probe.GuideProducer` produces.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Probe (probeDriver luTile)

/-! ## Column coordinates -/

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

theorem translateMove_col_neg (a : ℤ) (m : PhysicalMove 3 Label) :
    translateMove (cellPos (col a)) (translateMove (cellPos (col (-a))) m) = m := by
  obtain ⟨q, t⟩ := m
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  fin_cases i <;> simp [cellPos, col, pos, Position.translate_apply]

theorem mem_cells_map {L : List Entry} {e : Entry} (he : e ∈ L) : e.cell ∈ L.map Entry.cell :=
  List.mem_map.mpr ⟨e, he, rfl⟩

/-- Every suffix length below the word length is the suffix of one station. -/
theorem exists_station_len (D : Driver 3 Label) :
    ∀ (w : List Bool) (s : D.State) (j : ℕ), j < w.length →
      ∃ t ∈ D.stations s w, t.2.2.length = j := by
  intro w
  induction w with
  | nil => intro s j hj; simp at hj
  | cons b w ih =>
      intro s j hj
      rcases Nat.lt_or_ge j w.length with hlt | hge
      · obtain ⟨t, ht, hl⟩ := ih (D.step s b) j hlt
        exact ⟨t, by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                        List.mem_cons_of_mem _ ht, hl⟩
      · have : j = w.length := by simp at hj; omega
        exact ⟨(s, b, w), by simp, this.symm⟩

/-- The fst of the moves of a list of entries. -/
theorem mv_fst (L : List Entry) : (mv L).map Prod.fst = L.map (fun e => cellPos e.cell) := by
  simp only [mv, List.map_map]
  rfl

theorem nodup_mv (L : List Entry) (h : (L.map Entry.cell).Nodup) : ((mv L).map Prod.fst).Nodup := by
  rw [mv_fst, show (fun e : Entry => cellPos e.cell) = cellPos ∘ Entry.cell from rfl,
    ← List.map_map]
  exact h.map cellPos_injective

theorem nodup_mv_atL (v : Cell) (L : List Entry) (h : (L.map Entry.cell).Nodup) :
    ((mv (atL v L)).map Prod.fst).Nodup := by
  apply nodup_mv
  have e : (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
    simp only [atL, List.map_map]
    rfl
  rw [e]
  exact h.map (addCell_injective v)

/-- The route of a checked entry list is a route certificate. -/
theorem routeOK_of_check (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (blk : List Cell) (L : List Entry) (e : Entry)
    (h : stock.rawRouteCheck (blk.map cellPos) ((L ++ [e]).map ent) = true) :
    RouteOK S idx ((blk.map cellPos).toFinset) (mv L ++ [dec e]) := by
  have h1 := Tile.Checker.TreeStock.Stock.rawRouteCheck_sound S hphysics stock_ok _ _ h
  have e1 : ((L ++ [e]).map ent).map (stock.decode (N := labelCount)) = mv L ++ [dec e] := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  rw [e1] at h1
  exact h1

/-! ## The return driver -/

/-- **The column driver of the reset** at parity `p`: two control states (the
column under the last station, every other column), pitch `+32`, the column
pieces as templates.  A column starts at its lower path `(31, 8, 4)` from the
fork `(31, 8, 5)` (parent: the tail's fork or the previous middle fork) and
reads at its middle fork either the next station's guide `(-1, 8, 6)`
(nonfinal) or the head guard `(-1, 8, 4)` (final). -/
def returnDriver (p : Parity) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := cellPos (col 1)
  template := fun s _ => mv (colT p s)
  first := fun s _ => dec (colHead p s)
  exit := fun _ _ final => dec (colExit p final)
  carried := fun _ _ final => {cellPos (colGuard final)}
  parent := fun _ _ _ => {cellPos colFork}
  live := fun _ _ => true

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- **The column driver owes only its checked tables.** -/
theorem return_obligations (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (p : Parity) : (returnDriver p).Obligations S idx where
  head_first := by
    intro s _
    show (mv (colT p s)).head? = some (dec (colHead p s))
    rw [colT_cons]
    rfl
  nodup := by
    intro s _ final _
    show ((mv (colT p s) ++ [dec (colExit p final)]).map Prod.fst).Nodup
    have h := nodup_mv _ (col_nodup p s final)
    simpa only [mv, List.map_append, List.map_cons, List.map_nil] using h
  route := by
    intro s b final _
    have h := routeOK_of_check S hphysics _ _ _ (col_check p s final)
    have hocc : ([colGuard final, colFork].map cellPos).toFinset =
        (returnDriver p).carried s b final ∪ (returnDriver p).parent s b final := by
      ext q
      change q ∈ ([colGuard final, colFork].map cellPos).toFinset ↔
        q ∈ ({cellPos (colGuard final)} : Finset (Position 3)) ∪ {cellPos colFork}
      simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
        Finset.mem_union, Finset.mem_singleton, List.not_mem_nil, or_false]
    rw [hocc] at h
    exact h
  exit_nonfinal := by
    intro _ _ _
    show dec (colHead p false) =
      translateMove (cellPos (col 1)) (dec (atE (col (-1)) (colHead p false)))
    rw [dec_atE, translateMove_col_neg]
  parent_produced := by
    intro s _ _ _ q hq
    have hq' : q = cellPos colFork := Finset.mem_singleton.mp hq
    obtain ⟨e, he, hce⟩ := List.mem_map.mp (col_fork_mem p s)
    refine ⟨dec e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [hq']
    show cellPos colFork = Position.translate (cellPos (col 1)) (cellPos e.cell)
    rw [translate_col_cellPos, hce, cp_shift 1 0 (-1) 8 5 31 (by norm_num), cp_zero]
    rfl
  separated := by
    intro j hj s _ s' _ q hq q' hq'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq'
    rw [return_origin]
    show Position.translate (cellPos (col j)) (cellPos e.cell) ≠ cellPos e'.cell
    rw [translate_col_cellPos, ← cp_zero e'.cell]
    exact sepX_sound (sep_col_col p s s') (mem_cells_map he) (mem_cells_map he')
      (by simp only [decide_eq_true_eq]; omega)
  exit_separated := by
    intro j hj s _ _ _ _ q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    rw [return_origin]
    show Position.translate (cellPos (col j)) (cellPos e.cell) ≠ cellPos (headHead p).cell
    rw [translate_col_cellPos, ← cp_zero (headHead p).cell]
    exact sepX_sound (sep_col_exit p s) (mem_cells_map he) (List.mem_singleton_self _)
      (by simp only [decide_eq_true_eq]; omega)

/-- The column driver of a row of `n + 1` stations, placed so that its first
station (with `n` columns after it) sits at the last probe station: station
`k` at column `k - n`, i.e. probe station `n - k`. -/
def resetDriver (p : Parity) (n : ℕ) : Driver 3 Label :=
  (returnDriver p).offset (cellPos (col (-(n : ℤ))))

/-- The word the column driver reads: one symbol per station (the symbols are
not read by the templates). -/
def resetWord (n : ℕ) : List Bool := List.replicate (n + 1) false

theorem reset_obligations (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (p : Parity) (n : ℕ) : (resetDriver p n).Obligations S idx :=
  (return_obligations S hphysics p).offset _

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- Every placement of the column pass is a column entry at its column. -/
theorem col_placement (S : System 3 Label) (p : Parity) (n : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    ∃ k : ℕ, ∃ e, ((k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) ∧
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((resetDriver p n).mem_passSchedule S true _ pl).mp hpl
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq0
  refine ⟨t.2.2.length, e, ?_, ?_⟩
  · have he' : e ∈ colT p t.1 := he
    rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at he'; exact Or.inl ⟨h2, he'⟩
    · rw [h1] at he'; exact Or.inr ⟨h2, he'⟩
  · exact station_pos p n _ _

/-- A column entry is a placement of the column pass. -/
theorem col_mem (S : System 3 Label) (p : Parity) (n k : ℕ) (e : Entry)
    (he : (k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) :
    ∃ pl ∈ (resetDriver p n).passSchedule S true (resetWord n),
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, htl⟩ := exists_station_len (resetDriver p n) (resetWord n) true k
    (by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [resetWord] <;> omega)
  refine ⟨Move.toPlacement S (translateMove ((resetDriver p n).origin t.2.2.length)
    (translateMove (cellPos (col (-(n : ℤ)))) (dec e))), ?_, ?_⟩
  · apply ((resetDriver p n).mem_passSchedule S true _ _).mpr
    refine ⟨t, ht, translateMove (cellPos (col (-(n : ℤ)))) (dec e), ?_, rfl⟩
    show _ ∈ (mv (colT p t.1)).map (translateMove (cellPos (col (-(n : ℤ)))))
    have hmem : e ∈ colT p t.1 := by
      rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases he with ⟨_, he⟩ | ⟨hk, _⟩
        · rw [h1]; exact he
        · omega
      · rcases he with ⟨hk, _⟩ | ⟨_, he⟩
        · omega
        · rw [h1]; exact he
    exact List.mem_map.mpr ⟨dec e, List.mem_map.mpr ⟨e, hmem, rfl⟩, rfl⟩
  · show Position.translate ((resetDriver p n).origin t.2.2.length)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos e.cell)) = _
    rw [station_pos, htl]

/-- A cell kept apart from both column templates is not a placement of the
column pass. -/
theorem col_miss (S : System 3 Label) (p : Parity) (n : ℕ) (L2 : List Cell) (bad : ℤ → Bool)
    (hsep : ∀ s, sepX bad ((colT p s).map Entry.cell) L2 = true) (c : Cell) (hc : c ∈ L2)
    (a : ℤ) (ha : ∀ k : ℕ, k ≤ n → bad (a - ((k : ℤ) - n)) = true) :
    ∀ pl ∈ (resetDriver p n).passSchedule S true (resetWord n), cp a c ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨k, e, hke, hpos⟩ := col_placement S p n pl hpl
  have hk : k ≤ n := by rcases hke with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hs : ∃ s, e ∈ colT p s := by
    rcases hke with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨s, hes⟩ := hs
  rw [hpos] at heq
  exact sepX_sound (hsep s) (mem_cells_map hes) hc (ha k hk) heq.symm

/-! ## The tail and the head path -/

/-- The moves of the tail (at the last station). -/
def tailMoves (p : Parity) : List (PhysicalMove 3 Label) := mv (resetTail p)

/-- The moves of the head path (at the first station, column `-n`). -/
def headMoves (p : Parity) (n : ℕ) : List (PhysicalMove 3 Label) :=
  mv (atL (col (-(n : ℤ))) (resetHead p))

/-- **The exit of the reset**: the next row's LU, at the first station. -/
def resetExit (p : Parity) (n : ℕ) : PhysicalMove 3 Label := dec (atE (col (-(n : ℤ))) (nextLu p))

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

theorem tail_miss (S : System 3 Label) (p : Parity) (L2 : List Cell) (bad : ℤ → Bool)
    (hsep : sepX bad ((resetTail p).map Entry.cell) L2 = true) (c : Cell) (hc : c ∈ L2)
    (a : ℤ) (ha : bad (a - 0) = true) :
    ∀ pl ∈ (tailMoves p).map (Move.toPlacement S), cp a c ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
  rw [hpos] at heq
  exact sepX_sound hsep (mem_cells_map he) hc ha heq.symm

theorem head_placement (S : System 3 Label) (p : Parity) (n : ℕ) (pl : S.Placement)
    (hpl : pl ∈ (headMoves p n).map (Move.toPlacement S)) :
    ∃ e ∈ resetHead p, pl.position = cp (-(n : ℤ)) (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, rfl⟩

/-! ## The cut and the schedule -/

/-- **The placements of the reset** of a row of `n + 1` stations: the tail,
the column pass (one column piece per station, east to west), the head path. -/
def resetSchedule (S : System 3 Label) (p : Parity) (n : ℕ) : List S.Placement :=
  (tailMoves p).map (Move.toPlacement S) ++
    (resetDriver p n).passSchedule S true (resetWord n) ++
    (headMoves p n).map (Move.toPlacement S)

/-- **The entry cut of the reset** after a `continue` row of `n + 1` PROBE6
stations at parity `p` (PROBE6 frame: last station at the origin, station
`m` at `(probeDriver p).origin m`): the fork `(31, 1, 0)` of the last station,
the guide cell `(31, 8, 6)` of every station and the head guard `(-1, 8, 4)`
of the first station are occupied; every cell of the reset and its exit is
vacant; the only attachable move is the continue tail's head at the handoff
`(31, 2, 0)`. -/
structure ResetCut (S : System 3 Label) (st : S.State) (p : Parity) (n : ℕ) : Prop where
  fork : ¬ Configuration.Vacant st.1 (pos 31 1 0)
  guides : ∀ m : ℕ, m ≤ n →
    ¬ Configuration.Vacant st.1 (Position.translate ((probeDriver p).origin m) (pos 31 8 6))
  headGuard : ¬ Configuration.Vacant st.1
    (Position.translate ((probeDriver p).origin n) (pos (-1) 8 4))
  vacant : ∀ pl ∈ resetSchedule S p n, Configuration.Vacant st.1 pl.position
  exitVacant : Configuration.Vacant st.1 (resetExit p n).1
  frontier : ∃ F : EnabledFrontier S st,
    F.moves = {(pos 31 2 0, Tile.Construction.Probe.Probe.headTile p (pDone false))}

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

/-- **What the reset writes**, read at the endpoint: the next row's exit
guards (the cap `(31, 1, 1)` of its last station and the reset cell
`(31, 2, 0)` of every other station, one generation up), and the two head
marks `(-1, 25, 4)`, `(-1, 21, -1)` that the RET reader of the next row reads. -/
structure ResetWrites (a : RawAssembly 3 (GluePort Label)) (p : Parity) (n : ℕ) : Prop where
  cap : ¬ Configuration.Vacant a (Position.translate (pos 0 17 0) (pos 31 1 1))
  resetCells : ∀ m : ℕ, 1 ≤ m → m ≤ n →
    ¬ Configuration.Vacant a
      (Position.translate (pos 0 17 0) (Position.translate ((probeDriver p.flip).origin m)
        (pos 31 2 0)))
  marks : ¬ Configuration.Vacant a
      (Position.translate ((probeDriver p).origin n) (pos (-1) 25 4)) ∧
    ¬ Configuration.Vacant a (Position.translate ((probeDriver p).origin n) (pos (-1) 21 (-1)))

/-! ## Endpoint bookkeeping -/

/-! ## The composite -/

/-! ## The two ends -/

end Tile.Construction.Probe.Reset

#print axioms Tile.Construction.Probe.Reset.return_obligations
