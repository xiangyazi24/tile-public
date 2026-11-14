/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbeResetData

@[expose] public section


/-!
# The PROBE6 row-to-row reset is physically forced

R4 §6.4: a PROBE6 row (`PassDriverProbe`) whose key is `continue` (the value was
nonzero) ends at the handoff `(31, 2, 0)` of its last station with the first
tile of the continue tail.  The reset that follows (`c43_r1_r2_seam.pass_sequence`)
walks back west over the row and lands on the LU of the next row, one
generation (`+17` along `y`) up, at the flipped parity:

    continue tail -> for each station m = 0 … n (east to west): lower path
      + west chain + middle fork -> head path -> next row's LU

## Frame and pieces

The PROBE6 frame of `PassDriverProbe`: the row has `n + 1` stations, the last at
the origin, station `m` (with `m` symbols after it) at `-32 m` (`cp (-m)`, the
column frame of `PassDriverChain`).  The generated pieces
(`Q6serGen.ProbeReset`, checked in `PassDriverProbeResetData`) are, at each
parity `p`:

* the **tail** `resetTail p` (14 tiles) at the last station, from `(31, 2, 0)`
  to the reset fork `(31, 8, 5)`;
* a **column piece** `colT p s` (78 tiles) at station `m`: the lower path
  (`resetLowerFirst` under the last station, `s = true`; `resetLowerMid` under
  the others) from `(31, 8, 4)`, the west chain, and the middle fork at
  `(-1, 8, 5)`, which is the fork `(31, 8, 5)` of station `m + 1`;
* the **head path** `resetHead p` (51 tiles) at the first station, from
  `(-1, 8, 6)` to `(-1, 18, 0)`, below the next row's LU at `(-1, 18, 1)`.

The column pieces are the stations of a `PassDriver.Driver` (`returnDriver`,
two states: first column / other columns, pitch `+32`), placed by
`Driver.offset` so that its first station sits at the last probe station
(`resetDriver`).

## Blockers

Every fork `(31, 8, 5)` offers two ways on: the lower path `(31, 8, 4)` and the
upper cell `(31, 8, 6)`.  At station `m ≤ n` the upper cell is the PROBE6 guide
cell of that station (occupied: `ProbeGuideProducer`), so the reset goes on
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
`PassDriverProbe.probe_pass_forced` for a row whose run ends in the `continue`
state `pDone false`; the guides are the cells `ProbeGuideProducer` produces.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverProbeReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe (probeDriver luTile)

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
        exact ⟨t, by rw [Driver.stations_cons]; exact List.mem_cons_of_mem _ ht, hl⟩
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
  have h1 := Stock.rawRouteCheck_sound S hphysics stock_ok _ _ h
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
  rw [Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

theorem mem_template_pos (p : Parity) (s : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ mv (colT p s)) : ∃ e ∈ colT p s, q.1 = cellPos e.cell := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact ⟨e, he, rfl⟩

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
  rw [resetDriver, Driver.offset_origin, return_origin, translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Driver.stations_cons, List.mem_cons] at ht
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
  rw [resetWord, List.replicate_succ, Driver.stations_cons, List.mem_cons] at ht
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
    F.moves = {(pos 31 2 0, PassDriverProbe.headTile p (pDone false))}

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Driver.origin_apply]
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

theorem persist {S : System 3 Label} {N : ℕ} (P : ForcedPrefix S N) {st : S.State}
    (h0 : P.state 0 = st) {q : Position 3} (h : ¬ Configuration.Vacant st.1 q) :
    ¬ Configuration.Vacant (P.state (Fin.last N)).1 q := by
  subst h0
  exact P.endpoint_occupied_of_initial q h

theorem vacant_through {S : System 3 Label} {N : ℕ} (P : ForcedPrefix S N) {st : S.State}
    (h0 : P.state 0 = st) (sched : List S.Placement)
    (hpl : List.ofFn (fun i : Fin N =>
      ({ position := P.pos i, tile := P.tile i } : S.Placement)) = sched)
    {q : Position 3} (hv : Configuration.Vacant st.1 q)
    (hmiss : ∀ pl ∈ sched, q ≠ pl.position) :
    Configuration.Vacant (P.state (Fin.last N)).1 q := by
  subst h0
  exact P.endpoint_vacant_of_not_mem sched hpl q hv hmiss

/-! ## The composite -/

/-- **The PROBE6 reset is physically forced.**  On the Q6SER / PROBE6 stock at
temperature one, at either parity `p`, for a row of any number `n + 1` of
stations, from any state satisfying `ResetCut` the system has one forced
prefix whose placements are exactly the reset schedule (continue tail, one
column piece per station from east to west, head path), whose endpoint has
exactly one attachable move, the next row's LU `resetExit p n` (the LU of
`pInitial` at the flipped parity, `resetExit_eq_probe_first`), and whose
endpoint carries what the reset writes (`ResetWrites`).

Proof, as `PassDriverDrop.drop7_forced`: the checked tail route, then
`PassDriver.pass_forced` for the placed column driver, then the checked head
route, glued by `ForcedPrefix.append`.  Every cut in between is transported
by `endpoint_occupied_of_mem` (forks the previous piece placed),
`endpoint_occupied_of_initial` (guides and head guard) and
`endpoint_vacant_of_not_mem` with the `sepX` column checks (cells the
previous pieces miss). -/
theorem probe_reset_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (n : ℕ) (st : S.State) (hcut : ResetCut S st p n) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) = resetSchedule S p n ∧
      (∃ fr : EnabledFrontier S (F.state (Fin.last L)), fr.moves = {resetExit p n}) ∧
      ResetWrites (F.state (Fin.last L)).1 p n := by
  have hindex : idx.checkB S.tileSet = true := by rw [hstock]; exact portIndex_check
  have vac0 : ∀ pl ∈ resetSchedule S p n, Configuration.Vacant st.1 pl.position := hcut.vacant
  /- ### The tail -/
  have hrouteA := routeOK_of_check S hphysics _ _ _ (tail_check p)
  have hnodupA : ((tailMoves p ++ [dec (colHead p true)]).map Prod.fst).Nodup := by
    have h := nodup_mv _ (tail_nodup p)
    simpa only [mv, tailMoves, List.map_append, List.map_cons, List.map_nil] using h
  have colVac0 : ∀ pl ∈ (resetDriver p n).passSchedule S true (resetWord n),
      Configuration.Vacant st.1 pl.position := fun pl hpl =>
    vac0 pl (List.mem_append_left _ (List.mem_append_right _ hpl))
  have hcutA : RouteCut S st ((tailBlk.map cellPos).toFinset)
      (tailMoves p ++ [dec (colHead p true)]) := by
    constructor
    · intro q hq
      rw [List.mem_toFinset] at hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      simp only [tailBlk, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hcut.fork
      · have h := hcut.guides 0 (Nat.zero_le _)
        rw [Driver.origin_zero, translate_zero] at h
        exact h
    · intro move hmove
      rcases List.mem_append.mp hmove with h | h
      · exact vac0 _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨move, h, rfl⟩)))
      · rw [List.mem_singleton] at h
        subst h
        obtain ⟨pl, hpl, hpos⟩ := col_mem S p n n (colHead p true)
          (Or.inl ⟨rfl, by rw [colT_cons]; exact List.mem_cons_self⟩)
        have hv := colVac0 pl hpl
        rw [hpos, sub_self, cp_zero] at hv
        exact hv
  obtain ⟨F0, hF0⟩ := hcut.frontier
  have hfrontA : ∀ first rest, tailMoves p ++ [dec (colHead p true)] = first :: rest →
      F0.moves = {first} := by
    intro first rest heq
    obtain ⟨r, hr⟩ := tail_cons p
    simp only [tailMoves, mv, hr, List.map_cons, List.cons_append, List.cons.injEq] at heq
    rw [hF0, ← heq.1]
    rfl
  obtain ⟨FA, hFA0, hplA, frA, hfrA⟩ := route_forcedPrefix_handoff S idx hindex hτ
    _ _ st F0 _ hnodupA hcutA hfrontA hrouteA
  have vacA : ∀ q, Configuration.Vacant st.1 q →
      (∀ pl ∈ (tailMoves p).map (Move.toPlacement S), q ≠ pl.position) →
      Configuration.Vacant (FA.state (Fin.last _)).1 q :=
    fun q hv hm => vacant_through FA hFA0 _ hplA hv hm
  /- ### Vacancy of the head path after the tail -/
  have headVac0 : ∀ c ∈ headCells p, Configuration.Vacant st.1 (cp (-(n : ℤ)) c) := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp he with h | h
    · have hmem : Move.toPlacement S (dec (atE (col (-(n : ℤ))) e)) ∈
          (headMoves p n).map (Move.toPlacement S) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, h, rfl⟩, rfl⟩, rfl⟩
      exact vac0 _ (List.mem_append_right _ hmem)
    · rw [List.mem_singleton] at h
      subst h
      exact hcut.exitVacant
  have headVacA : ∀ c ∈ headCells p,
      Configuration.Vacant (FA.state (Fin.last _)).1 (cp (-(n : ℤ)) c) := fun c hc =>
    vacA _ (headVac0 c hc) (tail_miss S p _ _ (sep_tail_head p) c hc _
      (by simp only [decide_eq_true_eq]; omega))
  /- ### The column pass -/
  have hcutB : (resetDriver p n).PassCut S (FA.state (Fin.last _)) true false
      (List.replicate n false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hq0' : q0 = cellPos (colGuard t.2.2.isEmpty) := Finset.mem_singleton.mp hq0
      subst hq0'
      rw [station_pos]
      have hk := (resetDriver p n).stations_length_lt true (resetWord n) t ht
      simp only [resetWord, List.length_replicate] at hk
      rcases t with ⟨s, b', suf⟩
      cases suf with
      | nil =>
          show ¬ Configuration.Vacant _ (cp (((0 : ℕ) : ℤ) - n) (-1, 8, 4))
          have h := persist FA hFA0 hcut.headGuard
          rw [show pos (-1) 8 4 = cellPos (-1, 8, 4) from rfl, probe_origin_cp] at h
          simpa using h
      | cons x xs =>
          show ¬ Configuration.Vacant _ (cp (((xs.length + 1 : ℕ) : ℤ) - n) (-1, 8, 6))
          have hxs : xs.length + 1 ≤ n := by simp at hk; omega
          have h := persist FA hFA0 (hcut.guides (n - (xs.length + 1) + 1) (by omega))
          rw [show pos 31 8 6 = cellPos (31, 8, 6) from rfl, probe_origin_cp] at h
          rw [cp_shift _ (-(((n - (xs.length + 1) + 1 : ℕ) : ℤ))) (-1) 8 6 31 (by push_cast; omega)]
          exact h
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hq0' : q0 = cellPos colFork := Finset.mem_singleton.mp hq0
      subst hq0'
      rw [List.length_replicate, station_pos, sub_self, cp_zero]
      obtain ⟨e, he, hce⟩ := List.mem_map.mp (tail_fork_mem p)
      have hmem : Move.toPlacement S (dec e) ∈ (tailMoves p).map (Move.toPlacement S) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
      have h := FA.endpoint_occupied_of_mem _ hplA _ hmem
      rw [← hce]
      exact h
    · intro t ht m hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have hpl : Move.toPlacement S (translateMove ((resetDriver p n).origin t.2.2.length) q) ∈
          (resetDriver p n).passSchedule S true (resetWord n) :=
        ((resetDriver p n).mem_passSchedule S true _ _).mpr ⟨t, ht, q, hq, rfl⟩
      obtain ⟨k, e, hke, hpos⟩ := col_placement S p n _ hpl
      have hk : k ≤ n := by rcases hke with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hs : ∃ s, e ∈ colT p s := by
        rcases hke with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      obtain ⟨s, hes⟩ := hs
      show Configuration.Vacant _
        (Move.toPlacement S (translateMove ((resetDriver p n).origin t.2.2.length) q)).position
      rw [hpos]
      refine vacA _ ?_ (tail_miss S p _ _ (sep_tail_col p s) e.cell (mem_cells_map hes) _
        (by simp only [decide_eq_true_eq]; omega))
      rw [← hpos]
      exact colVac0 _ hpl
    · show Configuration.Vacant _
        (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos (headHead p).cell))
      rw [translate_col_cellPos]
      exact headVacA _ (List.mem_map.mpr ⟨headHead p,
        List.mem_append_left _ (by rw [head_cons]; exact List.mem_cons_self), rfl⟩)
    · refine ⟨frA, ?_⟩
      rw [hfrA, List.length_replicate]
      show {dec (colHead p true)} = {translateMove ((resetDriver p n).origin n)
        (translateMove (cellPos (col (-(n : ℤ)))) (dec (colHead p true)))}
      rw [resetDriver, Driver.offset_origin, return_origin, translateMove_col_neg]
  obtain ⟨LB, FB, hFB0, hplB, frB, hfrB⟩ := (resetDriver p n).pass_forced S idx
    (reset_obligations S hphysics p n) hindex hτ (List.replicate n false) true false _ rfl hcutB
  have hfinB : (resetDriver p n).finalExit true false (List.replicate n false) =
      translateMove (cellPos (col (-(n : ℤ)))) (dec (headHead p)) := rfl
  rw [hfinB] at hfrB
  have hplB' : List.ofFn (fun i : Fin LB =>
      ({ position := FB.pos i, tile := FB.tile i } : S.Placement)) =
      (resetDriver p n).passSchedule S true (resetWord n) := hplB
  have occB : ∀ (k : ℕ) (e : Entry), (k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false) →
      ¬ Configuration.Vacant (FB.state (Fin.last LB)).1 (cp ((k : ℤ) - n) e.cell) := by
    intro k e he
    obtain ⟨pl, hpl, hpos⟩ := col_mem S p n k e he
    rw [← hpos]
    exact FB.endpoint_occupied_of_mem _ hplB' pl hpl
  have headVacB : ∀ c ∈ headCells p,
      Configuration.Vacant (FB.state (Fin.last LB)).1 (cp (-(n : ℤ)) c) := fun c hc =>
    vacant_through FB hFB0 _ hplB' (headVacA c hc)
      (col_miss S p n _ _ (sep_col_head p) c hc _
        (fun k hk => by simp only [decide_eq_true_eq]; omega))
  /- ### The head path -/
  have hrouteC : RouteOK S idx ((headBlk.map fun c => cellPos (addCell (col (-(n : ℤ))) c)).toFinset)
      (headMoves p n ++ [resetExit p n]) := by
    have h := local_at S hphysics (col (-(n : ℤ))) headBlk _ (head_check p)
    simpa only [mv, atL, headMoves, resetExit, List.map_append, List.map_cons,
      List.map_nil] using h
  have hnodupC : ((headMoves p n ++ [resetExit p n]).map Prod.fst).Nodup := by
    have h := nodup_mv_atL (col (-(n : ℤ))) _ (head_nodup p)
    simpa only [mv, atL, headMoves, resetExit, List.map_append, List.map_cons,
      List.map_nil] using h
  have hcutC : RouteCut S (FB.state (Fin.last LB))
      ((headBlk.map fun c => cellPos (addCell (col (-(n : ℤ))) c)).toFinset)
      (headMoves p n ++ [resetExit p n]) := by
    constructor
    · intro q hq
      rw [List.mem_toFinset] at hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      simp only [headBlk, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      show ¬ Configuration.Vacant _ (cp (-(n : ℤ)) (-1, 8, 5))
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        obtain ⟨e, he, hce⟩ := List.mem_map.mp (col_fork_mem p true)
        have h := occB 0 e (Or.inl ⟨rfl, he⟩)
        rw [hce] at h
        simpa using h
      · obtain ⟨e, he, hce⟩ := List.mem_map.mp (col_fork_mem p false)
        have h := occB 0 e (Or.inr ⟨hpos, he⟩)
        rw [hce] at h
        simpa using h
    · intro move hmove
      rcases List.mem_append.mp hmove with h | h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
        exact headVacB e.cell (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)
      · rw [List.mem_singleton] at h
        subst h
        exact headVacB (nextLu p).cell
          (List.mem_map.mpr ⟨nextLu p, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  have hfrontC : ∀ first rest, headMoves p n ++ [resetExit p n] = first :: rest →
      frB.moves = {first} := by
    intro first rest heq
    rw [hfrB, ← dec_atE]
    rw [headMoves, head_cons] at heq
    simp only [mv, atL, List.map_cons, List.cons_append, List.cons.injEq] at heq
    rw [heq.1]
  obtain ⟨FC, hFC0, hplC, frC, hfrC⟩ := route_forcedPrefix_handoff S idx hindex hτ
    _ _ _ frB _ hnodupC hcutC hfrontC hrouteC
  /- ### What the reset writes -/
  have hwrites : ResetWrites (FC.state (Fin.last _)).1 p n := by
    obtain ⟨wCap, wMid, wA, wB⟩ := writes_mem p
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · obtain ⟨e, he, hce⟩ := List.mem_map.mp wCap
      have h := occB n e (Or.inl ⟨rfl, he⟩)
      rw [hce, sub_self, cp_zero] at h
      have h' := persist FC hFC0 h
      have e1 : Position.translate (pos 0 17 0) (pos 31 1 1) = cellPos (31, 18, 1) := by
        funext i
        fin_cases i <;> simp [cellPos, pos, Position.translate_apply]
      rw [e1]
      exact h'
    · intro m hm1 hmn
      obtain ⟨e, he, hce⟩ := List.mem_map.mp wMid
      have h := occB (n - m) e (Or.inr ⟨by omega, he⟩)
      rw [hce, Nat.cast_sub hmn] at h
      have h' := persist FC hFC0 h
      have e2 : Position.translate (pos 0 17 0)
          (Position.translate ((probeDriver p.flip).origin m) (pos 31 2 0)) =
          cp ((n : ℤ) - m - n) (31, 19, 0) := by
        funext i
        fin_cases i <;>
          simp [cp, addCell, col, cellPos, pos, Position.translate_apply, probeDriver,
            Driver.origin_apply] <;> ring
      rw [e2]
      exact h'
    · obtain ⟨e, he, hce⟩ := List.mem_map.mp wA
      have hmem : Move.toPlacement S (dec (atE (col (-(n : ℤ))) e)) ∈
          (headMoves p n).map (Move.toPlacement S) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩
      have h := FC.endpoint_occupied_of_mem _ hplC _ hmem
      rw [show pos (-1) 25 4 = cellPos (-1, 25, 4) from rfl, probe_origin_cp, ← hce]
      exact h
    · obtain ⟨e, he, hce⟩ := List.mem_map.mp wB
      have hmem : Move.toPlacement S (dec (atE (col (-(n : ℤ))) e)) ∈
          (headMoves p n).map (Move.toPlacement S) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩
      have h := FC.endpoint_occupied_of_mem _ hplC _ hmem
      rw [show pos (-1) 21 (-1) = cellPos (-1, 21, -1) from rfl, probe_origin_cp, ← hce]
      exact h
  /- ### Gluing -/
  have hAB : FA.state (Fin.last _) = FB.state 0 := hFB0.symm
  have hBC : (FA.append FB hAB).state (Fin.last _) = FC.state 0 := by
    rw [ForcedPrefix.append_state_last, hFC0]
  refine ⟨_, (FA.append FB hAB).append FC hBC, ?_, ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero, ForcedPrefix.append_state_zero, hFA0]
  · rw [placements_append, placements_append, hplA, hplB', hplC, resetSchedule]
  · rw [ForcedPrefix.append_state_last]
    exact ⟨frC, hfrC⟩
  · rw [ForcedPrefix.append_state_last]
    exact hwrites

/-! ## The two ends -/

theorem resetExit_eq (p : Parity) (n : ℕ) :
    resetExit p n = (pos (-32 * (n : ℤ) - 1) 18 1, luTile p.flip pInitial) := by
  show (cellPos (32 * (-(n : ℤ)) + -1, 0 + 18, 0 + 1), _) = _
  congr 1
  funext i
  fin_cases i <;> simp [cellPos, pos] <;> ring

/-- **The exit is the next row's launch.**  The exit move of the reset is the
first move (the LU of `pInitial`) of the PROBE6 driver at the flipped parity,
at the origin of the first station of a row of `n + 1` stations whose last
station sits at `(0, 17, 0)`, one generation above the current row. -/
theorem resetExit_eq_probe_first (p : Parity) (n : ℕ) (b : Bool) :
    resetExit p n = translateMove (pos 0 17 0)
      (translateMove ((probeDriver p.flip).origin n) ((probeDriver p.flip).first pInitial b)) := by
  rw [resetExit_eq]
  show _ = (Position.translate (pos 0 17 0)
    (Position.translate ((probeDriver p.flip).origin n) (pos (-1) 1 1)), luTile p.flip pInitial)
  congr 1
  funext i
  fin_cases i <;> simp [pos, Position.translate_apply, Driver.origin_apply, probeDriver] <;> ring

end Tile.Section4.Round3.PassDriverProbeReset

#print axioms Tile.Section4.Round3.PassDriverProbeReset.return_obligations
#print axioms Tile.Section4.Round3.PassDriverProbeReset.probe_reset_forced
#print axioms Tile.Section4.Round3.PassDriverProbeReset.resetExit_eq_probe_first
