/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowLedger
public import Tile.Construction.Probe.LedgerSeamData
public import Tile.Construction.Probe.ResetBoxes
public import Tile.Construction.Prefix.ReaderProbeLedgerSeparation

@[expose] public section


/-!
# The initial chain is disjoint from future probe/reset vacancies

Finite pitch-32 checks isolate the only possible contacts. TC can meet a
probe only one column to its east; HS can meet one only one column west;
W can meet the reset tail only at its own column. The coupled word length
puts all three contacts outside their target roles. Later generations are
above the entire chain. Occupied contacts are retained as producer facts.
-/
set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared
open Tile.Construction.Chain.Chain Tile.Construction.Chain.ProbeCut
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset
open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame
open Tile.Construction.Probe.ResetBoxes (tailBoxes tail_covers colBoxes headBoxes head_covers)
open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation
open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Put a local probe/reset cell in generation `k`, leaving its column free. -/
def frameCell (k : ℕ) (c : Cell) : Cell :=
  (c.1, c.2.1 + 17 * ((k : ℤ) + 1), c.2.2 - 14)

/-- Permitted relative columns for chain writes versus probe routes.
The exit X is not a chain write and is explicitly excluded. -/
def probeColumns : CKind → ℤ → Bool
  | .TC, d => decide (d ≠ 1)
  | .HS, d => decide (d ≠ -1)
  | .X, _ => false
  | _, _ => true

/-- The only chain/reset contact is W against the tail at the same column. -/
def resetColumns (k : CKind) (r : ℕ) (d : ℤ) : Bool :=
  if k = .X then false else if k = .W ∧ r = 0 then decide (d ≠ 0) else true

/-! ## The chain pieces as polylines

Each chain template is the polyline of the source corners
`Tile.Construction.Chain.Chain.chainTurns`; the boxes of its corner segments cover it.  The station
geometries and reset pieces have covers from their source corners
(`Tile.Construction.Probe.RowReset`); `frameCell 0` moves them by `(0, 17, -14)`.  Each separation
below is then one `sepAllB` check on boxes (`Tile.Construction.Chain.SepXBoxes.sepX_of_covers`). -/

theorem cover_of_polyline {L xs : List Cell} (h : L = Tile.Construction.Prefix.Guide.polyline xs) :
    Cover L (cornerBoxes xs) := by
  subst h
  exact cover_q6polyline xs

/-- The boxes of a chain piece: its corner segments. -/
def chainBoxes (k : CKind) : List Box := cornerBoxes (chainTurns k)

theorem chain_covers (k : CKind) : Cover (cellsK k) (chainBoxes k) :=
  cover_of_polyline ((cellsK_poly k).trans (q6_polyline_eq (chainTurns k)).symm)

/-- `frameCell 0` is the translation by `(0, 17, -14)`. -/
theorem map_frameCell0 (L : List Cell) :
    L.map (frameCell 0) = L.map fun c => shift c (0, 17, -14) :=
  List.map_congr_left fun c _ => by
    obtain ⟨x, y, z⟩ := c
    simp only [frameCell, shift, Prod.mk.injEq]
    omega

theorem frame_probe_covers (g : Fin 8) :
    Cover ((pgCells g).map (frameCell 0)) (probeBoxes.map fun s => shiftBox s (0, 17, -14)) := by
  rw [map_frameCell0]
  exact (pgCells_covers g).map_shift _

/-- The boxes of the reset classes: tail, first column, middle column, head, exit. -/
def resetClassBoxes : ℕ → List Box
  | 0 => tailBoxes
  | 1 => colBoxes true
  | 2 => colBoxes false
  | 3 => headBoxes
  | 4 => [segBox (-1, 18, 1) (-1, 18, 1)]
  | _ => []

theorem resetClass_covers (p : Parity) (r : Fin 5) :
    Cover (resetClassCells p r) (resetClassBoxes r) := by
  fin_cases r
  · exact tail_covers p
  · exact col_covers p true
  · exact col_covers p false
  · exact head_covers p
  · show Cover [((-1 : ℤ), (18 : ℤ), (1 : ℤ))] [segBox (-1, 18, 1) (-1, 18, 1)]
    exact cover_single _

theorem frame_reset_covers (p : Parity) (r : Fin 5) :
    Cover ((resetClassCells p r).map (frameCell 0))
      ((resetClassBoxes r).map fun s => shiftBox s (0, 17, -14)) := by
  rw [map_frameCell0]
  exact (resetClass_covers p r).map_shift _

/-- Constant-size source geometry certificate, including both probe parities. -/
theorem chain_probe_checked (k : CKind) (g : Fin 8) :
    sepX (probeColumns k) (cellsK k) ((pgCells g).map (frameCell 0)) = true :=
  sepX_of_covers (chain_covers k) (frame_probe_covers g) (by cases k <;> decide +kernel)

/-- Constant-size certificate for all reset pieces and the unplaced exit. -/
theorem chain_reset_checked (k : CKind) (p : Parity) (r : Fin 5) :
    sepX (resetColumns k r) (cellsK k)
      ((resetClassCells p r).map (frameCell 0)) = true :=
  sepX_of_covers (chain_covers k) (frame_reset_covers p r)
    (by cases k <;> fin_cases r <;> decide +kernel)

/-- The final probe handoff has the same column restriction as the reset tail. -/
theorem chain_final_checked (k : CKind) :
    sepX (resetColumns k 0) (cellsK k) [frameCell 0 (31, 2, 0)] = true :=
  sepX_of_covers (chain_covers k) (cover_single _) (by cases k <;> decide +kernel)

/-- Every chain cell is below the next probe generation: each template lies in its corner box
(`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top is at height at most 25. -/
theorem chain_y_checked (k : CKind) :
    (cellsK k).all (fun c => decide (c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true]
  intro c hc
  unfold cellsK at hc
  obtain ⟨e, he, hce⟩ := List.mem_map.mp hc
  subst hce
  have hb := (Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he).2.2.2.1
  have htop : (Tile.Construction.Chain.TemplateBoxes.chainHi k).2.1 ≤ 25 := by
    cases k <;> simp [Tile.Construction.Chain.TemplateBoxes.chainHi]
  exact decide_eq_true (le_trans hb htop)

/-- The finite certificate plus the coupled column range excludes every
chain/probe contact in generation zero. -/
theorem chain_cell_miss_probe0 {n m : ℕ} (k : CKind) (a b : ℤ)
    (ha : R n m k a) (hk : k ≠ .X)
    (hb0 : (n : ℤ) - m ≤ b) (hb1 : b ≤ (n : ℤ) + 1)
    (c : Cell) (hc : c ∈ cellsK k) (g : Fin 8) (d : Cell) (hd : d ∈ pgCells g) :
    cp a c ≠ cp b (frameCell 0 d) := by
  apply sepX_sound (chain_probe_checked k g) hc (List.mem_map.mpr ⟨d, hd, rfl⟩)
  cases k <;> simp_all [probeColumns, R] <;> omega

/-- Reset columns are unrestricted except that the tail must be at `n+1`,
strictly east of all W pieces. Head and exit positions need no extra premise. -/
theorem chain_cell_miss_reset0 {n m : ℕ} (k : CKind) (a b : ℤ)
    (ha : R n m k a) (hk : k ≠ .X) (p : Parity) (r : Fin 5)
    (htail : (r : ℕ) = 0 → b = (n : ℤ) + 1)
    (c : Cell) (hc : c ∈ cellsK k) (d : Cell) (hd : d ∈ resetClassCells p r) :
    cp a c ≠ cp b (frameCell 0 d) := by
  apply sepX_sound (chain_reset_checked k p r) hc (List.mem_map.mpr ⟨d, hd, rfl⟩)
  unfold resetColumns
  rw [if_neg hk]
  split_ifs with h
  · obtain ⟨rfl, hr⟩ := h
    have hb := htail hr
    simp only [R] at ha
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- The final probe exit is strictly east of every W piece. -/
theorem chain_cell_miss_final0 {n m : ℕ} (k : CKind) (a : ℤ)
    (ha : R n m k a) (hk : k ≠ .X) (c : Cell) (hc : c ∈ cellsK k) :
    cp a c ≠ cp ((n : ℤ) + 1) (frameCell 0 (31, 2, 0)) := by
  apply sepX_sound (chain_final_checked k) hc (List.mem_singleton_self _)
  unfold resetColumns
  rw [if_neg hk]
  split_ifs with h
  · obtain ⟨rfl, _⟩ := h
    simp only [R] at ha
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- Above row zero, the y bounds alone separate a chain cell from any
probe/reset route or handoff cell; no horizontal restriction is needed. -/
theorem chain_cell_miss_later (k : CKind) (a b : ℤ)
    (c : Cell) (hc : c ∈ cellsK k) (r : ℕ) (hr : 1 ≤ r)
    (d : Cell) (hd : (-1 : ℤ) ≤ d.2.1) : cp a c ≠ cp b (frameCell r d) := by
  have hyc := List.all_eq_true.mp (chain_y_checked k) c hc
  have hc' : c.2.1 ≤ 25 := by simpa using hyc
  intro heq
  have hy := congrArg (fun q : Position 3 => q 1) heq
  simp only [cp, cellPos_one, addCell, col, frameCell, zero_add] at hy
  omega

/-- The actual pieces written by the chain, excluding its unplaced handoff. -/
def writePieces (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ wtail n m))

/-- Every actual piece has its source column range and is not the exit X. -/
theorem writePiece_range {n m : ℕ} {x : CKind × ℤ} (hx : x ∈ writePieces n m) :
    R n m x.1 x.2 ∧ x.1 ≠ .X := by
  have hf : x ∈ full n m := by
    have he : full n m = writePieces n m ++ [(.X, (n : ℤ) - m)] := by
      simp [full, writePieces, List.append_assoc]
    rw [he]
    exact List.mem_append_left _ hx
  refine ⟨mem_full hf, ?_⟩
  simp only [writePieces, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | h | h | h
  · change CKind.P ≠ CKind.X
    decide
  · change CKind.F ≠ CKind.X
    decide
  · rcases mem_mtail n x h with ⟨hk, _, _⟩ | he <;> simp_all
  · rcases mem_qtail n 2 x h with ⟨hk, _, _⟩ | he <;> simp_all
  · rcases mem_wtail m n x h with ⟨hk, _, _⟩ | he <;> simp_all

/-- A chain effect cell comes from an actual finite template in its allowed
column range. This connects the certificates to the public ledger effect. -/
theorem chain_write_geometry {n m : ℕ} {q : Position 3}
    (hq : q ∈ (chainEffect n m).mayWrite) :
    ∃ k a c, R n m k a ∧ k ≠ .X ∧ c ∈ cellsK k ∧ q = cp a c := by
  have hmem : q ∈ (route (writePieces n m)).map Prod.fst := by
    exact List.mem_toFinset.mp hq
  obtain ⟨x, hx, hq⟩ := mem_route hmem
  rw [pm_fst] at hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr, hk⟩ := writePiece_range hx
  exact ⟨x.1, x.2, c, hr, hk, hc, rfl⟩

/-- Convert the absolute row frame and a local column into certificate form. -/
theorem row_translate_cp (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (k : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds k) (cp a c) =
      cp ((n : ℤ) + 1 + a) (frameCell k c) := by
  rw [rowOffset_of_coupling n m ds hlen k]
  funext i
  fin_cases i <;> simp [Position.translate_apply, cp, cellPos, col, addCell, frameCell,
                      pos] <;> ring

/-- Each placed row move has a finite probe geometry at its suffix column. -/
theorem row_placed_geometry (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (j : ℕ) (move : PhysicalMove 3 Label)
    (hm : move ∈ (rowDriver n m ds k).placed s b j) :
    ∃ g : Fin 8, ∃ c ∈ pgCells g,
      move.1 = Position.translate (rowOffset n m ds k) (cp (-(j : ℤ)) c) := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  refine ⟨⟨pgeoOf (rowParity k) s b, Tile.Construction.Probe.GuideProducer.pgeoOf_lt _ _ _⟩,
    posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf (rowParity k) s b) := by
      rw [← Tile.Construction.Probe.RowChain.geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate ((rowDriver n m ds k).origin j)
        (Position.translate (rowOffset n m ds k) q.1) = _
    rw [rowDriver_origin, Position.translate_commute]
    congr 1
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp _ _ _

/-- The final exit is in the row's rightmost column, regardless of state. -/
theorem row_final_position (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (w : List Bool) :
    ((rowDriver n m ds k).finalExit s b w).1 =
      Position.translate (rowOffset n m ds k) (pos 31 2 0) := by
  rfl

/-- No chain write belongs to the first probe row's required-vacant set.
The only added domain premise is the machine's actual word-length coupling. -/
theorem chain_write_miss_probe0 (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (rowDriver n m ds 0).cutVacant pInitial true (probeTail ds 0) := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨t, ht, hpos⟩ := mem_listUnion.mp h
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos)
    obtain ⟨g, d, hd, hcoord⟩ := row_placed_geometry n m ds 0 t.1 t.2.1 t.2.2.length move hmove
    have hlt := (rowDriver n m ds 0).stations_length_lt pInitial
      (true :: probeTail ds 0) t ht
    have hlen' := tail_length_of_coupling m ds hlen 0
    have hj : t.2.2.length ≤ m + 1 := by simp only [List.length_cons] at hlt; omega
    have hb0 : (n : ℤ) - m ≤ (n : ℤ) + 1 + -(t.2.2.length : ℤ) := by omega
    have hb1 : (n : ℤ) + 1 + -(t.2.2.length : ℤ) ≤ (n : ℤ) + 1 := by omega
    apply chain_cell_miss_probe0 k a _ ha hk hb0 hb1 c hc g d hd
    rw [row_translate_cp n m ds hlen] at hcoord
    exact heq.symm.trans hcoord
  · have heq := Finset.mem_singleton.mp h
    rw [row_final_position] at heq
    have hf : Position.translate (rowOffset n m ds 0) (pos 31 2 0) =
        cp ((n : ℤ) + 1) (frameCell 0 (31, 2, 0)) := by
      simpa only [cp_zero, cellPos, add_zero] using row_translate_cp n m ds hlen 0 0 (31, 2, 0)
    exact chain_cell_miss_final0 k a ha hk c hc (heq.trans hf)

/-- Every later probe required vacancy is above the chain. -/
theorem chain_write_miss_probe_later (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (r : ℕ) (hr : 1 ≤ r)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (rowDriver n m ds r).cutVacant pInitial true (probeTail ds r) := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨t, ht, hpos⟩ := mem_listUnion.mp h
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos)
    obtain ⟨g, d, hd, hcoord⟩ := row_placed_geometry n m ds r t.1 t.2.1 t.2.2.length move hmove
    rw [row_translate_cp n m ds hlen] at hcoord
    exact chain_cell_miss_later k a _ c hc r hr d (probe_y_bounds g d hd).1
      (heq.symm.trans hcoord)
  · have heq := Finset.mem_singleton.mp h
    rw [row_final_position] at heq
    have hf : Position.translate (rowOffset n m ds r) (pos 31 2 0) =
        cp ((n : ℤ) + 1) (frameCell r (31, 2, 0)) := by
      simpa only [cp_zero, cellPos, add_zero] using row_translate_cp n m ds hlen r 0 (31, 2, 0)
    exact chain_cell_miss_later k a _ c hc r hr (31, 2, 0) (by norm_num) (heq.trans hf)

/-- Every reset-required vacancy is a translated finite class. Only the tail
class needs its exact column for the initial-chain separation. -/
theorem reset_need_geometry (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ cls : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p cls,
      ((cls : ℕ) = 0 → a = 0) ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨out, hout, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hout
    simp only [resetSchedule, List.mem_append] at hpl
    rcases hpl with (htail | hcol) | hhead
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl htail
      refine ⟨0, 0, Entry.cell e, ?_, (by intro _; rfl), ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hcol
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
    · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hhead
      refine ⟨3, -(r : ℤ), Entry.cell e, ?_, (by norm_num), ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
  · have heq := Finset.mem_singleton.mp hq
    refine ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _, (by norm_num), ?_⟩
    exact heq

/-- The initial chain misses all first-reset route cells and its handoff. -/
theorem chain_write_miss_reset0 (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (resetNeedAt S (rowOffset n m ds 0) (rowParity 0) (probeTail ds 0).length).vacant := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  obtain ⟨cls, b, d, hd, hb, heq⟩ := reset_need_geometry S _ _ _ _ h
  rw [row_translate_cp n m ds hlen] at heq
  exact chain_cell_miss_reset0 k a _ ha hk _ cls
    (fun h => by rw [hb h]; ring) c hc d hd heq

/-- All later reset route/handoff cells are above the initial chain. -/
theorem chain_write_miss_reset_later (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (r : ℕ) (hr : 1 ≤ r)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (resetNeedAt S (rowOffset n m ds r) (rowParity r) (probeTail ds r).length).vacant := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  obtain ⟨cls, b, d, hd, hb, heq⟩ := reset_need_geometry S _ _ _ _ h
  rw [row_translate_cp n m ds hlen] at heq
  exact chain_cell_miss_later k a _ c hc r hr d (reset_y_bounds _ cls d hd).1 heq

/-! ## Occupied contacts are retained as producers -/

/-- Every TC endpoint occurs at the end of its Q-tail, for arbitrary length. -/
theorem tc_mem_qtail (c : ℤ) (k : ℕ) : (.TC, c + k - 1) ∈ qtail c k := by
  induction k generalizing c with
  | zero => simp [qtail]
  | succ k ih =>
    have he : c + ((k + 1 : ℕ) : ℤ) - 1 = (c + 1) + k - 1 := by omega
    rw [qtail, he]
    exact List.mem_cons_of_mem _ (ih (c + 1))

/-- Every HS endpoint occurs at the end of its W-tail. -/
theorem hs_mem_wtail (c : ℤ) (k : ℕ) : (.HS, c - k) ∈ wtail c k := by
  induction k generalizing c with
  | zero => simp [wtail]
  | succ k ih =>
    have he : c - ((k + 1 : ℕ) : ℤ) = (c - 1) - k := by omega
    rw [wtail, he]
    exact List.mem_cons_of_mem _ (ih (c - 1))

/-- W pieces fill every integer column in the seal interval. -/
theorem w_mem_wtail (c a : ℤ) (k : ℕ) (hlo : c - k ≤ a) (hhi : a ≤ c) :
    (.W, a) ∈ wtail c k := by
  induction k generalizing c a with
  | zero => have h : a = c := by omega
            subst a
            simp [wtail]
  | succ k ih =>
    by_cases h : a = c
    · subst a; simp [wtail]
    · rw [wtail]
      exact List.mem_cons_of_mem _ (ih (c - 1) a (by omega) (by omega))

/-- Template membership in any actual piece gives a chain must-write cell. -/
theorem piece_cell_written {n m : ℕ} {x : CKind × ℤ}
    (hx : x ∈ writePieces n m) {c : Cell} (hc : c ∈ cellsK x.1) :
    cp x.2 c ∈ (chainEffect n m).mustWrite := by
  apply List.mem_toFinset.mpr
  change cp x.2 c ∈ (route (writePieces n m)).map Prod.fst
  have hpm : cp x.2 c ∈ (pm x).map Prod.fst := by
    rw [pm_fst]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have lift : ∀ pieces : List (CKind × ℤ), x ∈ pieces →
      cp x.2 c ∈ (route pieces).map Prod.fst := by
    intro pieces
    induction pieces with
    | nil => intro hx; simp at hx
    | cons y ys ih =>
      intro hx
      rw [show route (y :: ys) = pm y ++ route ys from rfl, List.map_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hpm
      · exact Or.inr (ih hx)
  exact lift _ hx

/-- TC writes the cap at column `n+1`; it is an occupied requirement. -/
theorem chain_cap_written (n m : ℕ) :
    cp ((n : ℤ) + 1) (31, 18, -13) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.TC, (n : ℤ) + 1))
  · have ht : (.TC, (n : ℤ) + 1) ∈ qtail 2 n := by
      convert tc_mem_qtail 2 n using 1 <;> congr 1 <;> omega
    simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
  · exact Tile.Construction.Probe.LedgerSeamData.tc_cap_mem

/-- HS writes the parent beneath the first probe LU. -/
theorem chain_parent_written (n m : ℕ) :
    cp ((n : ℤ) - m) (-1, 18, -14) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.HS, (n : ℤ) - m))
  · simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (hs_mem_wtail n m))))
  · change (-1, 18, -14) ∈ cellsK .HS
    decide +kernel

/-- Every W column writes the corresponding nonfinal probe exit guard. -/
theorem chain_nonfinal_guard_written (n m : ℕ) (a : ℤ)
    (hlo : (n : ℤ) - m ≤ a) (hhi : a ≤ n) :
    cp a (31, 19, -14) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.W, a))
  · simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (w_mem_wtail n a m hlo hhi))))
  · change (31, 19, -14) ∈ cellsK .W
    decide +kernel

/-- The cap producer in the public row frame, under the machine coupling. -/
theorem row0_cap_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) :
    Position.translate (rowOffset n m ds 0) (pos 31 1 1) ∈ (chainEffect n m).mustWrite := by
  rw [rowOffset_zero, ← Tile.Construction.Probe.LedgerSeamData.tc_cap_eq_probe_final_guard n m _
    (tail_length_of_coupling m ds hlen 0)]
  exact chain_cap_written n m

/-- The parent producer in the public row frame. -/
theorem row0_parent_written (n m : ℕ) (ds : List Bool) :
    Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin (probeTail ds 0).length) (pos (-1) 1 0))
      ∈ (chainEffect n m).mustWrite := by
  have he : Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin (probeTail ds 0).length) (pos (-1) 1 0)) =
      cp ((n : ℤ) - m) (-1, 18, -14) := by
    funext i
    fin_cases i <;> simp [rowOffset, Tile.Construction.Passes.Driver.Driver.origin_apply,
        probeDriver,
      Position.translate_apply, cp, cellPos, col, addCell, pos] <;> ring
  rw [he]
  exact chain_parent_written n m

/-- The nonfinal-guard producer for every nonzero suffix in row zero. -/
theorem row0_nonfinal_guard_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (j : ℕ)
    (hj0 : 1 ≤ j) (hj1 : j ≤ (probeTail ds 0).length) :
    Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin j) (pos 31 2 0))
      ∈ (chainEffect n m).mustWrite := by
  have he : Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin j) (pos 31 2 0)) =
      cp ((n : ℤ) + 1 - j) (31, 19, -14) := by
    rw [rowOffset_of_coupling n m ds hlen 0]
    funext i
    fin_cases i <;> simp [Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver,
      Position.translate_apply, cp, cellPos, col, addCell, pos] <;> ring
  rw [he]
  rw [tail_length_of_coupling m ds hlen 0] at hj1
  exact chain_nonfinal_guard_written n m _ (by omega) (by omega)

/-- The only row-zero carried cells not supplied by the chain are the input
read guards. The initial ledger must reserve these exact occupied cells. -/
def initialReadCells (n m : ℕ) (ds : List Bool) : Finset (Position 3) :=
  listUnion ((rowDriver n m ds 0).stations pInitial (true :: probeTail ds 0))
    (fun t => {Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin t.2.2.length) (readGuard t.2.1))})

/-- Every occupied need of the first cut is either an explicit initial input
read guard or a must-write of the chain. No frontier/vacancy fact is assumed. -/
theorem first_occupied_initial_or_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3)
    (hq : q ∈ (rowDriver n m ds 0).cutOccupied pInitial true (probeTail ds 0)) :
    q ∈ initialReadCells n m ds ∨ q ∈ (chainEffect n m).mustWrite := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change v ∈ {readGuard t.2.1, exitGuard t.2.2.isEmpty} at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · left
      apply mem_listUnion.mpr
      refine ⟨t, ht, ?_⟩
      rw [Finset.mem_singleton]
      change Position.translate ((rowDriver n m ds 0).origin t.2.2.length)
        (Position.translate (rowOffset n m ds 0) (readGuard t.2.1)) = _
      rw [rowDriver_origin, Position.translate_commute]
      rfl
    · right
      have hlt := (rowDriver n m ds 0).stations_length_lt pInitial
        (true :: probeTail ds 0) t ht
      have hj : t.2.2.length ≤ (probeTail ds 0).length := by
        simp only [List.length_cons] at hlt
        omega
      have hguard : Position.translate (rowOffset n m ds 0)
          (Position.translate ((probeDriver .even).origin t.2.2.length)
            (exitGuard t.2.2.isEmpty)) ∈ (chainEffect n m).mustWrite := by
        cases hw : t.2.2 with
        | nil =>
          simpa [hw, exitGuard, Tile.Construction.Passes.Driver.Driver.origin_zero, translate_zero]
              using row0_cap_written n m ds hlen
        | cons b w =>
          have hbound : w.length + 1 ≤ (probeTail ds 0).length := by simpa [hw] using hj
          simpa [hw, exitGuard] using
            row0_nonfinal_guard_written n m ds hlen (w.length + 1) (by omega) hbound
      change Position.translate ((rowDriver n m ds 0).origin t.2.2.length)
        (Position.translate (rowOffset n m ds 0) (exitGuard t.2.2.isEmpty)) ∈ _
      rw [rowDriver_origin, Position.translate_commute]
      exact hguard
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change v ∈ {pos (-1) 1 0} at hv
    have hv' := Finset.mem_singleton.mp hv
    subst v
    right
    change Position.translate ((rowDriver n m ds 0).origin (probeTail ds 0).length)
      (Position.translate (rowOffset n m ds 0) (pos (-1) 1 0)) ∈ _
    rw [rowDriver_origin, Position.translate_commute]
    exact row0_parent_written n m ds


#print axioms chain_write_miss_probe0
#print axioms chain_write_miss_probe_later
#print axioms chain_write_miss_reset0
#print axioms chain_write_miss_reset_later
#print axioms chain_cap_written
#print axioms chain_parent_written
#print axioms chain_nonfinal_guard_written
#print axioms first_occupied_initial_or_written

end Tile.Construction.Probe.LedgerChainSeparation
