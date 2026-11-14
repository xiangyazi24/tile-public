/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverQ6ser
public import Tile.Section4.Round3.Q6serGen.ProbeCertificate
public import Tile.Section4.Round3.Q6serProbeStationSides
public import Tile.Section4.Round3.ProbeWord

@[expose] public section


/-!
# The PROBE6 pass as a pass driver

R4 §6.4: the counted probe reads the Q6 row that Q6SER writes 14 cells below the
working row, one R1 pass per generation (pitch 32, generation `+17`), each pass
driven by the PROBE6 decrement driver (`Q6serGen.pdelta`, 47 states).  A pass
ends at the handoff `(31, 2, 0)` of its reset key: the continue tail (`continue`,
the value was nonzero) or the terminal bridge (`terminal`).

This module packages one PROBE6 pass at generation parity `p` as a
`PassDriver.Driver` over the same pinned Q6SER / PROBE6 overlay stock,
discharges its `Obligations` from `pstationOK_all` (the templates lie in the
slab `-1 ≤ x ≤ 31`, `PassDriver.Extent`), and states

* `probe_pass_forced`: the forced pass with endpoint frontier exactly the
  handoff of the key of the run;
* `probe_writes`: every station writes its output bit into the next row;
* `probe_rows_forced`: combined with `ProbeWord.probe_rows`, on the probe word
  of value `v` the rows `0 … v` are forced passes with keys `continue` for rows
  `0 … v - 1` and `terminal` for row `v`, each row writing the next row's word.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverProbe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser (tileOf)
open Tile.Section4.Round3.ProbeWord

/-! ## The driver -/

/-- The physical station route read in state `s` with bit `b` at parity `p`. -/
def localMoves (p : Parity) (s : PState) (b : Bool) : List (PhysicalMove 3 Label) :=
  (ptemplate p s b).map (stock.decode (N := labelCount))

/-- The LU tile entered in state `s`. -/
def luTile (p : Parity) (s : PState) : PhysicalTile 3 Label := tileOf (pLu p s)

/-- The handoff tile after a pass ending in `t` (row `0` when there is none;
never used there). -/
def headTile (p : Parity) (t : PState) : PhysicalTile 3 Label := tileOf ((pHead p t).getD 0)

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **One PROBE6 pass** at parity `p`, as a pass driver. -/
def probeDriver (p : Parity) : Driver 3 Label where
  State := PState
  step := fun s b => (pdelta s b).2
  shift := pos (-32) 0 0
  template := localMoves p
  first := fun s _ => (pos (-1) 1 1, luTile p s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile p (pdelta s b).2)
    else (pos 31 1 1, luTile p (pdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => (pHead p (pdelta s b).2).isSome

theorem stationOK_parts (p : Parity) (s : PState) (b : Bool) :
    (ptemplate p s b).head? = some (pos (-1) 1 1, pLu p s) ∧
    pos 31 1 0 ∈ (ptemplate p s b).map Prod.fst ∧
    ((ptemplate p s b).map Prod.fst).all pcellOK = true ∧
    ((ptemplate p s b).map Prod.fst ++ [pos 31 1 1]).Nodup ∧
    stock.rawRouteCheck [pos (-1) 1 0, readGuard b, pos 31 2 0]
      (ptemplate p s b ++ [(pos 31 1 1, pLu p (pdelta s b).2)]) = true ∧
    (∀ k, pHead p (pdelta s b).2 = some k →
      ((ptemplate p s b).map Prod.fst ++ [pos 31 2 0]).Nodup ∧
      stock.rawRouteCheck [pos (-1) 1 0, readGuard b, pos 31 1 1]
        (ptemplate p s b ++ [(pos 31 2 0, k)]) = true) ∧
    (pgeom (pgeoOf p s b)).length = (pidx p s b).length ∧
    nextReadGuard (pdelta s b).1 ∈ pgeom (pgeoOf p s b) ∧
    nextReadGuard (!(pdelta s b).1) ∉ pgeom (pgeoOf p s b) := by
  have h := pstationOK_all p s b
  unfold pstationOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9⟩
  intro k hk
  simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at h6
  exact h6

theorem localMoves_fst (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = (ptemplate p s b).map Prod.fst := by
  simp [localMoves, Stock.decode, Function.comp_def]

/-- Every station deposits the bit at the end of its store constructor. -/
theorem probe_write_mem (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (localMoves p s b).map Prod.fst := by
  rw [localMoves_fst]
  exact pwrite_mem p s b

theorem localMoves_geometry (p : Parity) (s : PState) (b : Bool) :
    ∀ q ∈ localMoves p s b,
      -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
      (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
      (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  intro q hq
  have hmem : q.1 ∈ pgeom (pgeoOf p s b) := by
    rw [← ptemplate_fst, ← localMoves_fst]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have h := pcell_ok p s b q.1 hmem
  simpa [pcellOK, imp_iff_not_or] using h

/-- A station has no repeated position, by its source line segments. -/
theorem probe_template_nodup (p : Parity) (s : PState) (b : Bool) :
    (((probeDriver p).template s b).map Prod.fst).Nodup := by
  change ((localMoves p s b).map Prod.fst).Nodup
  rw [localMoves_fst, ptemplate_fst]
  exact pgeom_nodup p s b

/-- The extent of the PROBE6 templates: the slab `-1 ≤ x ≤ 31`, shift `-32`. -/
def probeExtent (p : Parity) : (probeDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [probeDriver, pos]
  extent := fun s b q hq =>
    ⟨(localMoves_geometry p s b q hq).1, (localMoves_geometry p s b q hq).2.1⟩
  lo_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.1 h
  hi_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.2 h
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [probeDriver, pos, Position.translate_apply]
    · simp [probeDriver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    simp [probeDriver, pos]
  exit_lo := by
    intro s b _ h
    exfalso
    simp [probeDriver, pos] at h

theorem live_head (p : Parity) (s : PState) (b : Bool)
    (hl : (probeDriver p).live s b = true) :
    ∃ k, pHead p (pdelta s b).2 = some k :=
  Option.isSome_iff_exists.mp hl

set_option backward.isDefEq.respectTransparency false in
-- the route fields unfold the driver on generated tables
/-- **The PROBE6 pass owes only its checked tables.** -/
theorem probe_obligations (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (p : Parity) :
    (probeDriver p).Obligations S (stock.portIndex (N := labelCount)) where
  head_first := by
    intro s b
    change ((ptemplate p s b).map (stock.decode (N := labelCount))).head? = _
    rw [List.head?_map, (stationOK_parts p s b).1]
    rfl
  nodup := by
    intro s b final hlive
    change ((localMoves p s b ++ [(probeDriver p).exit s b final]).map Prod.fst).Nodup
    rw [List.map_append, localMoves_fst]
    cases final with
    | false => exact (stationOK_parts p s b).2.2.2.1
    | true =>
        obtain ⟨k, hk⟩ := live_head p s b (hlive rfl)
        exact ((stationOK_parts p s b).2.2.2.2.2.1 k hk).1
  route := by
    intro s b final hlive
    cases final with
    | false =>
        have h := Stock.rawRouteCheck_sound S hphysics stock_ok _ _
          (stationOK_parts p s b).2.2.2.2.1
        have hlist : (probeDriver p).template s b ++ [(probeDriver p).exit s b false] =
            (ptemplate p s b).map (stock.decode (N := labelCount)) ++
              [(pos 31 1 1, pLu p (pdelta s b).2)].map (stock.decode (N := labelCount)) := rfl
        have hset : (probeDriver p).carried s b false ∪ (probeDriver p).parent s b false =
            [pos (-1) 1 0, readGuard b, pos 31 2 0].toFinset := by
          ext q
          show q ∈ ({readGuard b, exitGuard false} ∪ {pos (-1) 1 0} : Finset (Position 3)) ↔ _
          simp only [exitGuard, Bool.false_eq_true, ↓reduceIte, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]
          generalize readGuard b = r
          tauto
        rw [List.map_append] at h
        rw [hlist, hset]
        exact h
    | true =>
        obtain ⟨k, hk⟩ := live_head p s b (hlive rfl)
        have h := Stock.rawRouteCheck_sound S hphysics stock_ok _ _
          ((stationOK_parts p s b).2.2.2.2.2.1 k hk).2
        have hexit : (probeDriver p).exit s b true = (pos 31 2 0, tileOf k) := by
          show (pos 31 2 0, headTile p (pdelta s b).2) = _
          unfold headTile
          rw [hk]
          all_goals rfl
        have hlist : (probeDriver p).template s b ++ [(probeDriver p).exit s b true] =
            (ptemplate p s b).map (stock.decode (N := labelCount)) ++
              [(pos 31 2 0, k)].map (stock.decode (N := labelCount)) := by
          rw [hexit]
          all_goals rfl
        have hset : (probeDriver p).carried s b true ∪ (probeDriver p).parent s b true =
            [pos (-1) 1 0, readGuard b, pos 31 1 1].toFinset := by
          ext q
          show q ∈ ({readGuard b, exitGuard true} ∪ {pos (-1) 1 0} : Finset (Position 3)) ↔ _
          simp only [exitGuard, ↓reduceIte, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]
          generalize readGuard b = r
          tauto
        rw [List.map_append] at h
        rw [hlist, hset]
        exact h
  exit_nonfinal := by
    intro s b b'
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [probeDriver, translateMove, pos, Position.translate_apply]
    · rfl
  parent_produced := by
    intro s b _ _ q hq
    simp only [probeDriver, Finset.mem_singleton] at hq
    subst hq
    have hfork := (stationOK_parts p s b).2.1
    rw [← localMoves_fst] at hfork
    obtain ⟨m, hm, hmpos⟩ := List.mem_map.mp hfork
    refine ⟨m, hm, ?_⟩
    rw [hmpos]
    funext axis
    fin_cases axis <;> simp [probeDriver, pos, Position.translate_apply]
  separated := (probeExtent p).separated
  exit_separated := (probeExtent p).exit_separated

/-! ## The pass theorem -/

set_option backward.isDefEq.respectTransparency false in
theorem lastStation_step (p : Parity) :
    ∀ (w : List Bool) (s : PState) (b : Bool),
      (pdelta ((probeDriver p).lastStation s b w).1 ((probeDriver p).lastStation s b w).2).2 =
        (prun s (b :: w)).2 := by
  intro w
  induction w with
  | nil => intro s b; rfl
  | cons b' w ih =>
      intro s b
      rw [Driver.lastStation_cons]
      exact ih _ _

/-- **One PROBE6 pass is forced.**  In the Q6SER / PROBE6 system, at parity
`p`, for every input row `b :: w` and entered state `s` whose run ends in a
state with a reset key, from a `PassCut` the system has one forced prefix
placing exactly the station schedule of the row, whose endpoint frontier is
exactly the handoff `(31, 2, 0)` of that key (continue tail or terminal
bridge). -/
theorem probe_pass_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (w : List Bool) (s : PState) (b : Bool) (st : S.State)
    (hlive : (pHead p (prun s (b :: w)).2).isSome = true)
    (hcut : (probeDriver p).PassCut S st s b w) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S s (b :: w) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {(pos 31 2 0, headTile p (prun s (b :: w)).2)} := by
  have hindex : (stock.portIndex (N := labelCount)).checkB S.tileSet = true := by
    rw [hstock]; exact portIndex_check
  have hlast := lastStation_step p w s b
  have hlive' : (probeDriver p).live ((probeDriver p).lastStation s b w).1
      ((probeDriver p).lastStation s b w).2 = true := by
    show (pHead p _).isSome = true
    rw [hlast]; exact hlive
  obtain ⟨L, F, hstart, hplaces, fr, hfr⟩ :=
    (probeDriver p).pass_forced S _ (probe_obligations S hphysics p) hindex hτ
      w s b st hlive' hcut
  refine ⟨L, F, hstart, hplaces, fr, ?_⟩
  rw [hfr]
  unfold Driver.finalExit
  change {(pos 31 2 0, headTile p (pdelta ((probeDriver p).lastStation s b w).1
    ((probeDriver p).lastStation s b w).2).2)} = _
  rw [hlast]

/-- **A PROBE6 station writes its output bit** into the next row. -/
theorem probe_writes (p : Parity) (s : PState) (b : Bool) :
    nextReadGuard (pdelta s b).1 ∈ (localMoves p s b).map Prod.fst ∧
    nextReadGuard (!(pdelta s b).1) ∉ (localMoves p s b).map Prod.fst := by
  have hlen := (stationOK_parts p s b).2.2.2.2.2.2.1
  have hgeom : (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
    rw [localMoves_fst]
    unfold ptemplate
    rw [List.map_fst_zip (le_of_eq hlen)]
  rw [hgeom]
  exact ⟨(stationOK_parts p s b).2.2.2.2.2.2.2.1, (stationOK_parts p s b).2.2.2.2.2.2.2.2⟩

/-- The two PROBE6 keys have their handoff in the stock. -/
theorem pHead_done (p : Parity) (c : Bool) : (pHead p (pDone c)).isSome = true := by
  cases p <;> cases c <;> decide

/-- **The probe rows.**  On the probe word of a nonempty value field `ds`, row
`k ≤ val ds` (reading `probeWord (rowWord ds k)` at any parity) is a forced
pass from its cut, whose endpoint frontier is the handoff of `pDone` of its
final borrow; that borrow is `false` (key `continue`) for `k < val ds` and
`true` (key `terminal`) for `k = val ds`, and the row writes the probe word of
row `k + 1`. -/
theorem probe_rows_forced (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (ds : List Bool) (hds : ds ≠ []) (k : Nat) (hk : k ≤ val ds)
    (st : S.State)
    (hcut : (probeDriver p).PassCut S st pInitial true
      (probeWord (rowWord ds k)).tail) :
    (prun pInitial (probeWord (rowWord ds k))).1 = probeWord (rowWord ds (k + 1)) ∧
    pkey (prun pInitial (probeWord (rowWord ds k))).2 = (if k < val ds then .cont else .term) ∧
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S pInitial (probeWord (rowWord ds k)) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {(pos 31 2 0, headTile p (prun pInitial (probeWord (rowWord ds k))).2)} := by
  obtain ⟨hw, hkey⟩ := probe_rows ds hds k hk
  refine ⟨hw, hkey, ?_⟩
  have hword : probeWord (rowWord ds k) = true :: (probeWord (rowWord ds k)).tail := rfl
  have hne : rowWord ds k ≠ [] := by
    intro h
    have := rowWord_length ds k
    rw [h] at this
    exact hds (List.length_eq_zero_iff.mp this.symm)
  have hlive : (pHead p (prun pInitial (true :: (probeWord (rowWord ds k)).tail)).2).isSome
      = true := by
    rw [← hword, probe_pass_word _ hne]
    exact pHead_done p _
  have h := probe_pass_forced S hstock hphysics hτ p _ pInitial true st hlive hcut
  rw [← hword] at h
  exact h

#print axioms probe_obligations
#print axioms probe_pass_forced
#print axioms probe_writes
#print axioms probe_rows_forced

end Tile.Section4.Round3.PassDriverProbe
