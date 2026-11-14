/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverDelayStage
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.U4.DelayStructuralExitReceivers
public import Tile.Section4.U4.DelayStructuralHeadGeometry
public import Tile.Section4.U4.DelayStructuralIndexedRoute
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency
public import Tile.Section4.U4.DelayStructuralPrefixGeometry
public import Tile.Section4.U4.DelayStructuralRoute
public import Tile.Section4.U4.DelayStructuralSegmentReceivers
public import Tile.Section4.U4.DelayStructuralStageGeometry
public import Tile.Section4.U4.DelayStructuralTailForkReceivers
public import Tile.Section4.U4.DelayStructuralWord
public import Tile.Section4.U4.DelayStructuralPrefixReceivers
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralHeadConsumer
public import Tile.Section4.U4.DelayStructuralPrefixConsumer
public import Tile.Section4.U4.DelayStructuralContinuingConsumer

@[expose] public section


/-!
# A whole DELAY stage is forced

R4 §6.12: a DELAY stage on a word `w` (`L = |w| ≥ 2`, header `1`) runs
`P(L) = p_{L-1} + 1` R1 passes.  Round `g < p_{L-1}` is

1. the pass of generation `g` (`PassDriverDelay`, at offset `(0, 17 g)`),
   reading row `g` of the stage and writing row `g + 1`;
2. the prefix of the key `k_g` it exposes (reset head `(31, 2, 0)` to the fork
   `(31, 8, 5)`);
3. `L` return segments (`PassDriverDelayRoute.routeDriver`, east to west);
4. the head, which climbs to generation `g + 1` and exposes its first LU.

The last round `g = p_{L-1}` is its pass followed by the gate route of the
final key, ending at the rotated `LAUNCH_R` gate, after which nothing of the
DELAY stock can attach.

The invariant carried from round to round is `RoundCut g`: the read guards of
row `g`, the exit guards of generation `g`, the launch parent and the head
guard are occupied, every cell of every round `≥ g` is vacant, and the first
LU of generation `g` is the unique enabled move.  Round `g` re-establishes it
at `g + 1`: the stations write the read guards of row `g + 1`
(`stationWrites`), the segments leave the exit guards of generation `g + 1`,
the head leaves the launch parent and the head guard, and no cell of a later
round is touched (`round_apart`).

`delay_stage_forced` is the headline: from `RoundCut 0` the whole stage is one
forced prefix placing exactly `stageSched` (every station of every pass reads
the stage row, `DelayWord.stageRow`), whose last placement is the gate with
`zp` label `.gate μ p0`, where the final key's UNIFORM launch parity is the
entry parity `p0`, and after which no move is enabled.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverDelayStage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralInventory Tile.Section4.U4.DelayStructuralStageGeometry
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation (nextState nextLaunch)
open Tile.Section4.U4.DelayStructuralSegmentGeometry
open Tile.Section4.Round3.PassDriverDelay Tile.Section4.Round3.PassDriverDelayRoute
open Tile.Section4.U4.DelayStructuralWord (run passStart stageRow passKey)

/-! ## Forced runs between two states -/

section Run

variable {RunLabel : Type*} [DecidableEq RunLabel] {S : System 3 RunLabel}

/-- `Run S st st' P`: one forced prefix from `st` to `st'` placing exactly `P`. -/
def Run (S : System 3 RunLabel) (st st' : S.State) (P : List S.Placement) : Prop :=
  ∃ (n : ℕ) (F : ForcedPrefix S n), F.state 0 = st ∧ F.state (Fin.last n) = st' ∧
    List.ofFn (fun i : Fin n =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) = P

theorem Run.append {st st' st'' : S.State} {P Q : List S.Placement}
    (h1 : Run S st st' P) (h2 : Run S st' st'' Q) : Run S st st'' (P ++ Q) := by
  obtain ⟨n1, F1, h10, h1l, h1p⟩ := h1
  obtain ⟨n2, F2, h20, h2l, h2p⟩ := h2
  refine ⟨_, ForcedPrefix.append F1 F2 (h1l.trans h20.symm), ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero]; exact h10
  · rw [ForcedPrefix.append_state_last]; exact h2l
  · rw [placements_append, h1p, h2p]

theorem Run.occ {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {q : Position 3} (hq : ¬ Configuration.Vacant st.1 q) :
    ¬ Configuration.Vacant st'.1 q := by
  obtain ⟨n, F, h0, hl, -⟩ := h
  rw [← hl]
  exact F.endpoint_occupied_of_initial q (by rw [h0]; exact hq)

theorem Run.occ_mem {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {pl : S.Placement} (hpl : pl ∈ P) : ¬ Configuration.Vacant st'.1 pl.position := by
  obtain ⟨n, F, -, hl, hp⟩ := h
  rw [← hl]
  exact F.endpoint_occupied_of_mem P hp pl hpl

theorem Run.vac {st st' : S.State} {P : List S.Placement} (h : Run S st st' P)
    {q : Position 3} (hq : Configuration.Vacant st.1 q)
    (hmiss : ∀ pl ∈ P, q ≠ pl.position) : Configuration.Vacant st'.1 q := by
  obtain ⟨n, F, h0, hl, hp⟩ := h
  rw [← hl]
  exact F.endpoint_vacant_of_not_mem P hp q (by rw [h0]; exact hq) hmiss

end Run

/-! ## Offsets, drivers and finite facts -/

theorem tr_ofs {a b c d a' b' : ℤ} (h1 : a + c = a') (h2 : b + d = b') (q : Position 3) :
    Position.translate (ofs a b) (Position.translate (ofs c d) q) =
      Position.translate (ofs a' b') q := by
  rw [translate_ofs_ofs, h1, h2]

theorem tm_ofs {MoveLabel : Type*} {a b c d a' b' : ℤ} (h1 : a + c = a') (h2 : b + d = b')
    (m : PhysicalMove 3 MoveLabel) :
    translateMove (ofs a b) (translateMove (ofs c d) m) = translateMove (ofs a' b') m := by
  simp only [translateMove, tr_ofs h1 h2]

theorem ofs0 (b : ℤ) : ofs (-32 * ((0 : ℕ) : ℤ)) b = ofs 0 b := by simp

set_option backward.isDefEq.respectTransparency false in
theorem offset_finalExit {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb)
    (v : Position d) : ∀ (s : D.State) (b : Bool) (u : List Bool),
    (D.offset v).finalExit s b u = translateMove v (D.finalExit s b u)
  | _, _, [] => rfl
  | s, b, b' :: u => by
      exact offset_finalExit D v (D.step s b) b' u

set_option backward.isDefEq.respectTransparency false in
theorem offset_lastStation {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb)
    (v : Position d) : ∀ (s : D.State) (b : Bool) (u : List Bool),
    (D.offset v).lastStation s b u = D.lastStation s b u
  | _, _, [] => rfl
  | s, b, b' :: u => by
      exact offset_lastStation D v (D.step s b) b' u

theorem isEmpty_eq {α : Type*} (l : List α) : l.isEmpty = decide (l.length = 0) := by
  cases l <;> simp

theorem getLast?_append_ne {α : Type*} (l₁ l₂ : List α) (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  rw [List.getLast?_append]
  cases h2 : l₂.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h2) h
  | some a => rfl

/-- The declared handoff of a DELAY pass: the reset head of the key of the run. -/
theorem delay_finalExit (μ : Mode) (p : Parity) (s : DState) (b : Bool) (u : List Bool) :
    (delayDriver μ p).finalExit s b u = (pos 31 2 0, headTile μ p (run s (b :: u)).2) := by
  rw [← lastStation_step μ p u s b]
  rfl

/-- Station cells used as blockers and launches. -/
theorem st_marks (p : Parity) (b bp : Bool) :
    pos 31 1 0 ∈ geom p b bp ∧ pos 31 8 6 ∈ geom p b bp ∧ pos (-1) 1 1 ∈ geom p b bp := by
  cases p <;> cases b <;> cases bp <;> decide +kernel

/-- Segment and head cells used as markers, guards and entries. -/
theorem route_marks : pos 31 18 1 ∈ segGeomF ∧ pos 31 19 0 ∈ segGeomM ∧
    pos 31 8 4 ∈ segGeomF ∧ pos (-1) 18 0 ∈ headGeom ∧ pos (-1) 25 4 ∈ headGeom ∧
    pos (-1) 8 6 ∈ headGeom := by
  decide +kernel

/-- Every live source key begins at the reset cell; continuing prefixes
include the reset fork. This follows the source constructor, with no key table. -/
theorem key_marks (k : DKey) (hlive : k.live = true) :
    (k.final = false → pos 31 2 0 ∈ prefixGeom k ∧ pos 31 8 5 ∈ prefixGeom k) ∧
    (k.final = true → pos 31 2 0 ∈ zGeom k) := by
  have hmem : pos 31 2 0 ∈ serialPrefixPositions k := by
    apply List.mem_map.mpr
    refine ⟨DelayStructuralRouteEntry.firstIndex 31 0 k hlive,List.mem_finRange _,?_⟩
    have hfirst := DelayStructuralRouteEntry.getElem_zero_of_head _ _
      (DelayStructuralRouteEntry.prefixPoints_head 31 0 k hlive)
      (DelayStructuralRouteEntry.prefixPoints_pos 31 0 k hlive)
    change pointPosition ((prefixPoints 31 0 k)[0]'_) = pos 31 2 0
    exact congrArg pointPosition hfirst
  constructor
  · intro hfinal
    have hc : DelayStructuralWest.continuing k = true := by
      cases k <;> simp_all [DKey.live,DKey.final,DelayStructuralWest.continuing]
    simp only [prefixGeom,hc,↓reduceIte,List.mem_append,List.mem_singleton]
    exact ⟨Or.inl hmem,Or.inr trivial⟩
  · intro hfinal
    simpa [zGeom,hfinal] using hmem

/-- The continuing source head increments the phase once. -/
theorem nextStart_live (k : DKey) (hlive : k.live = true) (hf : k.final = false) :
    nextState k = startOf ((k.phase + 1) % 32) false := by cases k <;> rfl

/-- Mode remains distinguishable at the physical gate label, independently
of the launch parity selected by UNIFORM. -/
theorem gateCode_ne (p q : Parity) : Label.gate .D p ≠ Label.gate .T q := by
  cases p <;> cases q <;> decide

theorem mem_template {α : Type*} {T : List (Position 3 × α)} {G : List (Position 3)}
    (hT : T.map Prod.fst = G) {q : Position 3} (hq : q ∈ G) : ∃ e ∈ T, e.1 = q := by
  rw [← hT] at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact ⟨e, he, rfl⟩

theorem mem_piece {PieceLabel : Type*} [DecidableEq PieceLabel] (S : System 3 PieceLabel) (v : Position 3) {T : List (PhysicalMove 3 PieceLabel)}
    {e : PhysicalMove 3 PieceLabel} (he : e ∈ T) :
    ∃ pl ∈ (piece v T).map (Move.toPlacement S), pl.position = Position.translate v e.1 :=
  ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

theorem piece_pos {PieceLabel : Type*} [DecidableEq PieceLabel] (S : System 3 PieceLabel) (v : Position 3) (T : List (PhysicalMove 3 PieceLabel)) :
    ∀ pl ∈ (piece v T).map (Move.toPlacement S), ∃ e ∈ T, pl.position = Position.translate v e.1 := by
  intro pl hpl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, rfl⟩

/-! ## The stage -/

section Stage

variable (S : System 3 Label) (μ : Mode) (p0 : Parity) (w : List Bool)

/-- The pass of generation `g`. -/
abbrev passD (g : ℕ) : Driver 3 Label :=
  (delayDriver μ (par p0 g)).offset (ofs 0 (17 * (g : ℤ)))

/-- The return segments of generation `g` (east segment at `x`-index `0`). -/
abbrev segD (g : ℕ) : Driver 3 Label :=
  (routeDriver μ (par p0 g) (passState w g)).offset
    (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))

/-- The placements of the pass of generation `g`. -/
def passSched (g : ℕ) : List S.Placement :=
  (passD μ p0 g).passSchedule S (passStart g) (stageRow w g)

/-- Physical source prefix, including the continuing reset fork. -/
def prefixTemplate (μ : Mode) (p : Parity) (k : DKey) : List (PhysicalMove 3 Label) :=
  if DelayStructuralWest.continuing k then
    prefixPiece μ p k 31 0 ++ [(pos 31 8 5, DelayStructuralRouteContinuation.tailForkTile μ p k)]
  else []

/-- Physical source head to the next-generation reader. -/
def headTemplate (μ : Mode) (p : Parity) (k : DKey) : List (PhysicalMove 3 Label) :=
  DelayStructuralRouteContinuation.headPiece μ p k (nextLaunch μ p k) (-1) 0

/-- A final source prefix ends at the rotated launch gate. -/
def zTemplate (μ : Mode) (p : Parity) (k : DKey) : List (PhysicalMove 3 Label) :=
  if k.final then prefixPiece μ p k 31 0 else []

theorem prefixTemplate_fst (μ : Mode) (p : Parity) (k : DKey) :
    (prefixTemplate μ p k).map Prod.fst = prefixGeom k := by
  unfold prefixTemplate prefixGeom
  split <;> simp [prefixPiece_positions]

theorem headTemplate_fst (μ : Mode) (p : Parity) (k : DKey) :
    (headTemplate μ p k).map Prod.fst = headGeom := headPiece_positions μ p k _

theorem zTemplate_fst (μ : Mode) (p : Parity) (k : DKey) :
    (zTemplate μ p k).map Prod.fst = zGeom k := by
  unfold zTemplate zGeom
  split <;> simp [prefixPiece_positions]

/-- The source segment template selected by first-station status. -/
def segTemplate (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    List (PhysicalMove 3 Label) :=
  DelayStructuralRouteContinuation.segmentPiece μ p k first 31 0

theorem segTemplate_fst (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segTemplate μ p k first).map Prod.fst = (if first then segGeomF else segGeomM) := by
  rw [segTemplate,segmentPiece_positions]
  cases first <;> rfl

theorem fork_mem : pos (-1) 8 5 ∈ segGeomF ∧ pos (-1) 8 5 ∈ segGeomM := by decide

/-- The placements of the prefix of round `g`. -/
def preSched (g : ℕ) : List S.Placement :=
  (piece (ofs 0 (17 * (g : ℤ))) (prefixTemplate μ (par p0 g) (passKey w g))).map
    (Move.toPlacement S)

/-- The placements of the return segments of round `g`. -/
def segSched (g : ℕ) : List S.Placement :=
  (segD μ p0 w g).passSchedule S true (stageRow w g)

/-- The placements of the head of round `g`. -/
def hdSched (g : ℕ) : List S.Placement :=
  (piece (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
    (headTemplate μ (par p0 g) (passKey w g))).map (Move.toPlacement S)

/-- The placements of the gate route of the last round. -/
def zSched (g : ℕ) : List S.Placement :=
  (piece (ofs 0 (17 * (g : ℤ))) (zTemplate μ (par p0 g) (passKey w g))).map
    (Move.toPlacement S)

/-- The placements of round `g < p_{L-1}`. -/
def roundSched (g : ℕ) : List S.Placement :=
  passSched S μ p0 w g ++ preSched S μ p0 w g ++ segSched S μ p0 w g ++ hdSched S μ p0 w g

/-- The placements of rounds `g, …, g + d`, the last one ending at the gate. -/
def schedFrom : ℕ → ℕ → List S.Placement
  | 0, g => passSched S μ p0 w g ++ zSched S μ p0 w g
  | d + 1, g => roundSched S μ p0 w g ++ schedFrom d (g + 1)

/-- **The placements of the whole stage.** -/
def stageSched : List S.Placement := schedFrom S μ p0 w (lastPass w) 0

/-- **The round invariant** at the start of round `g`. -/
structure RoundCut (g : ℕ) (st : S.State) : Prop where
  read : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (readGuard (rowBit w g k)))
  exitG : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (exitGuard (decide (k = 0))))
  parent : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 1 0))
  headG : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 8 4))
  vacant : ∀ g', g ≤ g' → g' ≤ lastPass w → ∀ c, RoundCell p0 w g' c →
    Configuration.Vacant st.1 c
  frontier : ∃ F : EnabledFrontier S st,
    F.moves = {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
      (pos (-1) 1 1, luTile μ (par p0 g) (passStart g))}

/-! ### Stations of a pass -/

variable {S μ p0 w}

theorem station_bits (g : ℕ) (t : DState × Bool × List Bool)
    (ht : t ∈ (delayDriver μ (par p0 g)).stations (passStart g) (stageRow w g)) :
    rowBit w g t.2.2.length = t.2.1 ∧ rowBit w (g + 1) t.2.2.length = (delta t.1 t.2.1).1 := by
  obtain ⟨h1, h2⟩ := stations_run μ (par p0 g) _ _ t ht
  rw [stageRow_length] at h1 h2
  refine ⟨?_, ?_⟩
  · simp only [rowBit, h1, Option.getD_some]
  · simp only [rowBit, stageRow, h2, Option.getD_some]

theorem station_cell (g : ℕ) (t : DState × Bool × List Bool)
    (ht : t ∈ (delayDriver μ (par p0 g)).stations (passStart g) (stageRow w g))
    (q : PhysicalMove 3 Label) (hq : q ∈ localMoves μ (par p0 g) t.1 t.2.1) :
    StCell p0 w g (Position.translate (ofs (-32 * (t.2.2.length : ℤ)) (17 * (g : ℤ))) q.1) := by
  obtain ⟨hb1, hb2⟩ := station_bits g t ht
  have hlt := (delayDriver μ (par p0 g)).stations_length_lt _ _ t ht
  rw [stageRow_length] at hlt
  refine ⟨t.2.2.length, hlt, q.1, ?_, rfl⟩
  rw [hb1, hb2, ← localMoves_fst μ]
  exact List.mem_map_of_mem (f := Prod.fst) hq

set_option backward.isDefEq.respectTransparency false in
theorem passSched_pos (g : ℕ) : ∀ pl ∈ passSched S μ p0 w g, StCell p0 w g pl.position := by
  intro pl hpl
  obtain ⟨t, ht, q, hq, rfl⟩ :=
    ((passD μ p0 g).mem_passSchedule S (passStart g) (stageRow w g) pl).mp hpl
  have ht := (congrArg (fun xs => t ∈ xs)
    (offset_stations (delayDriver μ (par p0 g)) (ofs 0 (17 * (g : ℤ)))
      (passStart g) (stageRow w g))).mp ht
  change q ∈ (localMoves μ (par p0 g) t.1 t.2.1).map (translateMove (ofs 0 (17 * (g : ℤ))))
    at hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  have h := station_cell g t ht q0 hq0
  simp only [Move.toPlacement_position, translateMove, Driver.offset_origin, delay_origin,
    translate_ofs_ofs, add_zero, zero_add]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem station_placed (g : ℕ) (t : DState × Bool × List Bool)
    (ht : t ∈ (delayDriver μ (par p0 g)).stations (passStart g) (stageRow w g))
    (q : PhysicalMove 3 Label) (hq : q ∈ localMoves μ (par p0 g) t.1 t.2.1) :
    ∃ pl ∈ passSched S μ p0 w g,
      pl.position = Position.translate (ofs (-32 * (t.2.2.length : ℤ)) (17 * (g : ℤ))) q.1 := by
  refine ⟨Move.toPlacement S (translateMove ((passD μ p0 g).origin t.2.2.length)
    (translateMove (ofs 0 (17 * (g : ℤ))) q)), ?_, ?_⟩
  · apply ((passD μ p0 g).mem_passSchedule S (passStart g) (stageRow w g) _).mpr
    refine ⟨t, (congrArg (fun xs => t ∈ xs)
      (offset_stations (delayDriver μ (par p0 g)) (ofs 0 (17 * (g : ℤ)))
        (passStart g) (stageRow w g))).mpr ht, _, ?_, rfl⟩
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · simp only [Move.toPlacement_position, translateMove, Driver.offset_origin, delay_origin,
      translate_ofs_ofs, add_zero, zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- A cell of a station template of the pass of generation `g` at `x`-index
`k`, present in every station geometry, is placed by the pass. -/
theorem pass_places (g : ℕ) (k : ℕ) (hk : k < w.length) (q : Position 3)
    (hq : ∀ p b bp, q ∈ geom p b bp) :
    ∃ pl ∈ passSched S μ p0 w g,
      pl.position = Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) q := by
  obtain ⟨t, ht, htk⟩ := stations_cover (delayDriver μ (par p0 g)) (passStart g) (stageRow w g) k
    (by rw [stageRow_length]; exact hk)
  have hq' : q ∈ (template μ (par p0 g) t.1 t.2.1).map Prod.fst := by
    exact (congrArg (fun xs => q ∈ xs)
      (template_fst μ (par p0 g) t.1 t.2.1)).mpr (hq _ _ _)
  obtain ⟨e, he, hee⟩ := mem_template rfl hq'
  obtain ⟨pl, hpl, hpos⟩ := station_placed (S := S) g t ht e he
  refine ⟨pl, hpl, ?_⟩
  rw [hpos, ← htk, ← hee]

/-! ### Keys -/

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

theorem key_live (g : ℕ) (hg : g ≤ lastPass w) :
    (passKey w g).live = true := passKey_live hw hL g hg

theorem key_cont (g : ℕ) (hg : g < lastPass w) :
    DelayStructuralWest.continuing (passKey w g) = true := by
  have hlive := passKey_live hw hL g hg.le
  have hfinal := (passKey_final_iff hw hL g hg.le).not.mpr (by omega)
  cases hk : passKey w g <;> simp_all [DKey.live,DKey.final,DelayStructuralWest.continuing]

theorem key_final (g : ℕ) (hg : g = lastPass w) :
    (passKey w g).final = true := (passKey_final_iff hw hL g hg.le).mpr hg

omit hw hL in
theorem preSched_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ preSched S μ p0 w g, PreCell w g pl.position := by
  intro pl hpl
  obtain ⟨e, he, hpos⟩ := piece_pos S _ _ pl hpl
  have hmem : e.1 ∈ prefixGeom (passKey w g) := by
    rw [← prefixTemplate_fst μ (par p0 g)]
    exact List.mem_map_of_mem (f := Prod.fst) he
  exact ⟨e.1, hmem, by rw [hpos, ofs0]⟩

omit hw hL in
theorem hdSched_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ hdSched S μ p0 w g, HeadCell w g pl.position := by
  intro pl hpl
  obtain ⟨e, he, hpos⟩ := piece_pos S _ _ pl hpl
  have hmem : e.1 ∈ headGeom := by
    rw [← headTemplate_fst μ (par p0 g) (passKey w g)]
    exact List.mem_map_of_mem (f := Prod.fst) he
  exact ⟨e.1, hmem, hpos⟩

omit hw hL in
theorem zSched_pos (g : ℕ) (hk : (passKey w g).final = true) :
    ∀ pl ∈ zSched S μ p0 w g, ZCell w g pl.position := by
  intro pl hpl
  obtain ⟨e, he, hpos⟩ := piece_pos S _ _ pl hpl
  have hmem : e.1 ∈ zGeom (passKey w g) := by
    rw [← zTemplate_fst μ (par p0 g)]
    exact List.mem_map_of_mem (f := Prod.fst) he
  exact ⟨e.1, hmem, by rw [hpos, ofs0]⟩

/-! ### The segments of a round -/

set_option backward.isDefEq.respectTransparency false in
omit hw hL in
theorem route_station_state (μ' : Mode) (p : Parity) (k : DState) (v : Position 3) :
    ∀ (u : List Bool) (t : ((routeDriver μ' p k).offset v).State × Bool × List Bool),
      t ∈ ((routeDriver μ' p k).offset v).stations true u →
      t.1 = decide (t.2.2.length + 1 = u.length)
  | [], t, ht => by exact absurd ht List.not_mem_nil
  | b :: u, t, ht => by
      change t ∈ (true, b, u) :: ((routeDriver μ' p k).offset v).stations false u at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp <;> rfl
      · have hlt := Driver.stations_length_lt _ _ _ t ht
        have hfalse : ∀ u' : List Bool, ∀ t' ∈ ((routeDriver μ' p k).offset v).stations false u',
            t'.1 = false := by
          intro u'
          induction u' with
          | nil => intro t' ht'; exact absurd ht' List.not_mem_nil
          | cons b' u' ih =>
              intro t' ht'
              change t' ∈ (false, b', u') ::
                ((routeDriver μ' p k).offset v).stations false u' at ht'
              rcases List.mem_cons.mp ht' with rfl | ht'
              · rfl
              · exact ih t' ht'
        rw [hfalse u t ht]
        have : ¬ (t.2.2.length = u.length) := by omega
        simp [this] <;> rfl

set_option backward.isDefEq.respectTransparency false in
omit hw hL in
theorem seg_cell (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true)
    (t : (segD μ p0 w g).State × Bool × List Bool)
    (ht : t ∈ (segD μ p0 w g).stations true (stageRow w g))
    (q : PhysicalMove 3 Label) (hq : q ∈ (segD μ p0 w g).template t.1 t.2.1) :
    SegCell w g (Position.translate ((segD μ p0 w g).origin t.2.2.length) q.1) := by
  have hstate := route_station_state μ _ _ _ _ t ht
  have hlt := Driver.stations_length_lt _ _ _ t ht
  rw [stageRow_length] at hlt hstate
  change q ∈ (segTemplate μ (par p0 g) (passKey w g) t.1).map
    (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))) at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  refine ⟨w.length - 1 - t.2.2.length, by omega, e.1, ?_, ?_⟩
  · have hmem : e.1 ∈ (segTemplate μ (par p0 g) (passKey w g) t.1).map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) he
    have hmem := (congrArg (fun xs => e.1 ∈ xs)
      (segTemplate_fst μ (par p0 g) (passKey w g) t.1)).mp hmem
    have hmem : e.1 ∈ (if decide (t.2.2.length + 1 = w.length) then segGeomF else segGeomM) :=
      (congrArg (fun first : Bool => e.1 ∈ (if first then segGeomF else segGeomM)) hstate).mp hmem
    by_cases h0 : w.length - 1 - t.2.2.length = 0
    · rw [if_pos h0]
      rwa [if_pos (by simp; omega)] at hmem
    · rw [if_neg h0]
      rwa [if_neg (by simp; omega)] at hmem
  · simp only [translateMove, Driver.offset_origin, route_origin]
    exact tr_ofs (by omega) (by omega) _

set_option backward.isDefEq.respectTransparency false in
omit hw hL in
theorem segSched_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ segSched S μ p0 w g, SegCell w g pl.position := by
  intro pl hpl
  obtain ⟨t, ht, q, hq, rfl⟩ :=
    ((segD μ p0 w g).mem_passSchedule S true (stageRow w g) pl).mp hpl
  exact seg_cell g hk t ht q hq

omit hw hL in
set_option backward.isDefEq.respectTransparency false in
/-- A segment cell at `x`-index `i`, present in the segment geometry of that
index, is placed by the segments. -/
theorem seg_places (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) (i : ℕ)
    (hi : i < w.length) (q : Position 3) (hq : q ∈ (if i = 0 then segGeomF else segGeomM)) :
    ∃ pl ∈ segSched S μ p0 w g,
      pl.position = Position.translate (ofs (-32 * (i : ℤ)) (17 * (g : ℤ))) q := by
  obtain ⟨t, ht, htk⟩ := stations_cover (segD μ p0 w g) true (stageRow w g)
    (w.length - 1 - i) (by rw [stageRow_length]; omega)
  have hstate := route_station_state μ _ _ _ _ t ht
  rw [stageRow_length, htk] at hstate
  have hs : t.1 = decide (i = 0) := by
    rw [hstate]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hq' : q ∈ (segTemplate μ (par p0 g) (passKey w g) t.1).map Prod.fst := by
    apply (congrArg (fun xs => q ∈ xs)
      (segTemplate_fst μ (par p0 g) (passKey w g) t.1)).mpr
    apply (congrArg (fun first : Bool => q ∈ (if first then segGeomF else segGeomM)) hs).mpr
    by_cases h0 : i = 0
    · rw [if_pos h0] at hq; simpa [h0] using hq
    · rw [if_neg h0] at hq; simpa [h0] using hq
  obtain ⟨e, he, hee⟩ := mem_template rfl hq'
  refine ⟨Move.toPlacement S (translateMove ((segD μ p0 w g).origin t.2.2.length)
    (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) e)), ?_, ?_⟩
  · apply ((segD μ p0 w g).mem_passSchedule S true (stageRow w g) _).mpr
    exact ⟨t, ht, _, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
  · simp only [Move.toPlacement_position, translateMove, Driver.offset_origin, route_origin,
      hee, htk]
    exact tr_ofs (by omega) (by omega) _

/-! ### Round phases -/


omit hw hL in
/-- The tile of the reset head of pass `g` is the first tile of the key's
prefix or gate route. -/
theorem headTile_eq (g : ℕ) (hlive : (passKey w g).live = true) :
    headTile μ (par p0 g) (passState w g) =
      prefixTile μ (par p0 g) (passKey w g) 31 0
        (DelayStructuralRouteEntry.firstIndex 31 0 (passKey w g) hlive) :=
  DelayStructuralExitReceivers.headTile_eq_first μ (par p0 g) (passState w g) hlive

/-- **Phase 2: the prefix.** -/
theorem prefix_phase (hstock : S.tileSet = delayFamily.stock) (hphysics : ∀ l, 0 < S.glue.strength l)
    (hτ : S.temperature = 1) (g : ℕ) (hg : g < lastPass w) (st st1 : S.State)
    (hcut : RoundCut S μ p0 w g st) (h1 : Run S st st1 (passSched S μ p0 w g))
    (hfr1 : ∃ fr : EnabledFrontier S st1, fr.moves = {translateMove (ofs 0 (17 * (g : ℤ)))
        (pos 31 2 0, headTile μ (par p0 g) (run (passStart g) (stageRow w g)).2)}) :
    ∃ st2, Run S st1 st2 (preSched S μ p0 w g) ∧
      ∃ fr : EnabledFrontier S st2, fr.moves = {translateMove (ofs 0 (17 * (g : ℤ)))
        (DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
          (DelayStructuralSegmentStarts.lowerZero true))} := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  let ex := DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
    (DelayStructuralSegmentStarts.lowerZero true)
  have hsource : prefixTemplate μ (par p0 g) (passKey w g) ++ [ex] =
      DelayStructuralContinuingIndexed.sourceMoves μ (par p0 g) (passState w g) := by
    simp only [prefixTemplate,hk,↓reduceIte,DelayStructuralContinuingIndexed.sourceMoves,
      DelayStructuralContinuingIndexed.forkMove,DelayStructuralContinuingIndexed.lowerMove,List.append_assoc]
    rfl
  have hchk := DelayStructuralContinuingConsumer.continuing_route_ok S hstock hphysics
    μ (par p0 g) (passState w g) hk
  have hnd := DelayStructuralContinuingIndexed.source_nodup μ (par p0 g) (passState w g) hk
  have hpre : ∀ c, PreCell w g c → ∀ pl ∈ passSched S μ p0 w g, c ≠ pl.position :=
    fun c hc pl hpl heq => apart_st_pre hw hL hg le_rfl (passSched_pos g pl hpl) (heq ▸ hc)
  have hseg : ∀ c, SegCell w g c → ∀ pl ∈ passSched S μ p0 w g, c ≠ pl.position :=
    fun c hc pl hpl heq => apart_st_seg le_rfl (passSched_pos g pl hpl) (heq ▸ hc)
  obtain ⟨forced, hf0, hfpl, fr, hfr⟩ := checked_piece_forced S hτ
    (prefixTemplate μ (par p0 g) (passKey w g))
    ex [pos 31 1 0, pos 31 8 6] (by rw [hsource]; simpa using hchk)
    (by rw [hsource]; exact hnd) (ofs 0 (17 * (g : ℤ))) st1
    (by
      intro q hq
      obtain ⟨pl, hpl, hpos⟩ := pass_places (S := S) (μ := μ) (p0 := p0) (w := w) g 0 (by omega) q
        (by
          intro p b bp
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact (st_marks p b bp).1
          · exact (st_marks p b bp).2.1)
      have := h1.occ_mem hpl
      rw [hpos, ofs0] at this
      exact this)
    (by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have hc : PreCell w g (Position.translate (ofs 0 (17 * (g : ℤ))) m.1) := by
          refine ⟨m.1, ?_, by rw [ofs0]⟩
          rw [← prefixTemplate_fst μ (par p0 g)]
          exact List.mem_map_of_mem (f := Prod.fst) hm
        exact h1.vac (hcut.vacant g le_rfl hg.le _ (Or.inr (Or.inl ⟨hg, Or.inl hc⟩)))
          (hpre _ hc)
      · rw [List.mem_singleton] at hm
        subst hm
        have hc : SegCell w g (Position.translate (ofs 0 (17 * (g : ℤ))) (pos 31 8 4)) :=
          ⟨0, by omega, pos 31 8 4, by simpa using route_marks.2.2.1, by rw [ofs0]⟩
        exact h1.vac (hcut.vacant g le_rfl hg.le _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inl hc)⟩)))
          (hseg _ hc))
    (by
      obtain ⟨fr1, hfr1⟩ := hfr1
      refine ⟨fr1, ?_⟩
      rw [hfr1,hsource,DelayStructuralContinuingIndexed.source_head
        μ (par p0 g) (passState w g) hlive ex,headTile_eq g hlive]
      rfl)
  exact ⟨_, ⟨_, forced, hf0, rfl, hfpl⟩, fr, hfr⟩

/-- **Phase 3: the segments.** -/
theorem seg_phase (hphysics : ∀ l, 0 < S.glue.strength l) (hstock : S.tileSet = delayFamily.stock)
    (hτ : S.temperature = 1) (g : ℕ) (hg : g < lastPass w) (st st1 st2 : S.State)
    (hcut : RoundCut S μ p0 w g st) (h1 : Run S st st1 (passSched S μ p0 w g))
    (h2 : Run S st1 st2 (preSched S μ p0 w g))
    (hfr2 : ∃ fr : EnabledFrontier S st2, fr.moves = {translateMove (ofs 0 (17 * (g : ℤ)))
        (DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
          (DelayStructuralSegmentStarts.lowerZero true))}) :
    ∃ st3, Run S st2 st3 (segSched S μ p0 w g) ∧
      ∃ fr : EnabledFrontier S st3, fr.moves =
        {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
          (DelayStructuralSegmentIndexed.segmentExitMove μ (par p0 g) (passState w g) true)} := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  have hnf : (passKey w g).final = false := by
    cases h : (passKey w g).final
    · rfl
    · exact absurd ((passKey_final_iff hw hL g hg.le).mp h) (by omega)
  have hindex := canonicalIndex_checkB S.tileSet
  have O := (route_obligations S hstock hphysics μ (par p0 g) (passState w g) hk).offset
    (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
  have hlen := stageRow_length w g
  obtain ⟨b, rest, hu⟩ : ∃ b rest, stageRow w g = b :: rest := by
    cases h : stageRow w g with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hrest : rest.length = w.length - 1 := by
    rw [hu] at hlen; simp only [List.length_cons] at hlen; omega
  -- a segment or head cell of round `g` is vacant after the pass and the prefix
  have hmiss : ∀ c, (SegCell w g c ∨ HeadCell w g c) →
      Configuration.Vacant st2.1 c := by
    intro c hc
    have hv : Configuration.Vacant st.1 c := by
      apply hcut.vacant g le_rfl hg.le
      rcases hc with hc | hc
      · exact Or.inr (Or.inl ⟨hg, Or.inr (Or.inl hc)⟩)
      · exact Or.inr (Or.inl ⟨hg, Or.inr (Or.inr hc)⟩)
    refine h2.vac (h1.vac hv ?_) ?_
    · intro pl hpl heq
      rcases hc with hc | hc
      · exact apart_st_seg le_rfl (passSched_pos g pl hpl) (heq ▸ hc)
      · exact apart_st_hd le_rfl (passSched_pos g pl hpl) (heq ▸ hc)
    · intro pl hpl heq
      rcases hc with hc | hc
      · exact apart_pre_seg hw hL hg le_rfl (preSched_pos g hk pl hpl) (heq ▸ hc)
      · exact apart_pre_hd hw hL hg le_rfl (preSched_pos g hk pl hpl) (heq ▸ hc)
  have hcutR : (segD μ p0 w g).PassCut S st2 true b rest := by
    constructor
    · intro t ht q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hlt := Driver.stations_length_lt _ _ _ t ht
      simp only [List.length_cons] at hlt
      simp only [routeDriver, DelayStructuralRouteDriver.routeDriver, Finset.mem_singleton] at hq0
      subst hq0
      rw [Driver.offset_origin, route_origin, translate_ofs_ofs]
      cases hE : t.2.2.isEmpty
      · -- a nonfinal segment: its `(-1, 8, 6)` is the station cell `(31, 8, 6)` one index west
        rw [if_neg Bool.false_ne_true]
        have hne : t.2.2.length ≠ 0 := by rw [isEmpty_eq] at hE; simpa using hE
        obtain ⟨pl, hpl, hpos⟩ := pass_places (S := S) (μ := μ) (p0 := p0) (w := w) g
          (w.length - t.2.2.length) (by omega) (pos 31 8 6)
          (fun p b bp => (st_marks p b bp).2.1)
        have := h2.occ (h1.occ_mem hpl)
        rw [hpos] at this
        convert this using 2
        funext i
        fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
      · -- the final segment: its `(-1, 8, 4)` is the head guard
        rw [if_pos rfl]
        have h0 : t.2.2.length = 0 := by rw [isEmpty_eq] at hE; simpa using hE
        have := h2.occ (h1.occ hcut.headG)
        convert this using 2
        funext i
        fin_cases i <;> simp [Position.translate_apply, pos, h0] <;> omega
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      simp only [routeDriver, DelayStructuralRouteDriver.routeDriver, Finset.mem_singleton] at hq0
      subst hq0
      rw [Driver.offset_origin, route_origin, hrest, translate_ofs_ofs]
      -- the prefix fork
      have hmem : pos 31 8 5 ∈ prefixGeom (passKey w g) := ((key_marks _ hlive).1 hnf).2
      rw [← prefixTemplate_fst μ (par p0 g)] at hmem
      obtain ⟨e, he, hee⟩ := mem_template rfl hmem
      obtain ⟨pl, hpl, hpos⟩ := mem_piece S (ofs 0 (17 * (g : ℤ))) he
      have := h2.occ_mem hpl
      rw [hpos, hee] at this
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
    · intro t ht m hm
      rw [Driver.placed] at hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have ht' : t ∈ (segD μ p0 w g).stations true (stageRow w g) := by rw [hu]; exact ht
      exact hmiss _ (Or.inl (seg_cell g hk t ht' q hq))
    · apply hmiss
      right
      exact ⟨pos (-1) 8 6, route_marks.2.2.2.2.2, rfl⟩
    · obtain ⟨F, hF⟩ := hfr2
      refine ⟨F, ?_⟩
      rw [hF, Driver.offset_origin, route_origin, hrest]
      exact congrArg (fun m => ({m} : Finset (PhysicalMove 3 Label)))
        (tm_ofs (by omega) (by omega) _).symm
  obtain ⟨L3, F, h0, hpl, fr, hfr⟩ :=
    (segD μ p0 w g).pass_forced S _ O hindex hτ rest true b st2 rfl hcutR
  refine ⟨_, ⟨L3, F, h0, rfl, ?_⟩, fr, ?_⟩
  · rw [hpl, segSched, hu]
  · rw [hfr]
    rfl

/-- **Phase 4: the head.** The exact physical source route is forced;
its final handoff is the next generation's reader tile. -/
theorem head_phase (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ l, 0 < S.glue.strength l)
    (hτ : S.temperature = 1) (g : ℕ) (hg : g < lastPass w) (st st1 st2 st3 : S.State)
    (hcut : RoundCut S μ p0 w g st) (h1 : Run S st st1 (passSched S μ p0 w g))
    (h2 : Run S st1 st2 (preSched S μ p0 w g)) (h3 : Run S st2 st3 (segSched S μ p0 w g))
    (hfr3 : ∃ fr : EnabledFrontier S st3, fr.moves =
        {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
          (DelayStructuralSegmentIndexed.segmentExitMove μ (par p0 g) (passState w g) true)}) :
    ∃ st4, Run S st3 st4 (hdSched S μ p0 w g) ∧
      ∃ fr : EnabledFrontier S st4, fr.moves =
        {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
          (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g))} := by
  have hk := key_cont hw hL g hg
  obtain ⟨forced, hf0, hfpl, fr, hfr⟩ := checked_piece_forced S hτ
    (headTemplate μ (par p0 g) (passKey w g))
    (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g)) [pos (-1) 8 5]
    (DelayStructuralHeadConsumer.head_route_ok S hstock hpositive μ (par p0 g) (passState w g) hk)
    (DelayStructuralHeadIndexed.sourceMoves_nodup μ (par p0 g) (passState w g))
    (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) st3
    (by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨pl, hpl, hpos⟩ := seg_places (S := S) (μ := μ) (p0 := p0) g hk (w.length - 1)
        (by omega) (pos (-1) 8 5)
        (by
          by_cases h0 : w.length - 1 = 0
          · rw [if_pos h0]; exact fork_mem.1
          · rw [if_neg h0]; exact fork_mem.2)
      have := h3.occ_mem hpl
      rw [hpos] at this
      exact this)
    (by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have hc : HeadCell w g (Position.translate
            (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) m.1) := by
          refine ⟨m.1, ?_, rfl⟩
          rw [← headTemplate_fst μ (par p0 g) (passKey w g)]
          exact List.mem_map_of_mem (f := Prod.fst) hm
        refine h3.vac (h2.vac (h1.vac (hcut.vacant g le_rfl hg.le _
          (Or.inr (Or.inl ⟨hg, Or.inr (Or.inr hc)⟩))) ?_) ?_) ?_
        · intro pl hpl heq
          exact apart_st_hd le_rfl (passSched_pos g pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_pre_hd hw hL hg le_rfl (preSched_pos g hk pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_seg_hd le_rfl (segSched_pos g hk pl hpl) (heq ▸ hc)
      · -- the exit is the first LU of generation `g + 1`
        rw [List.mem_singleton] at hm
        subst hm
        have hc : StCell p0 w (g + 1) (Position.translate
            (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 18 1)) := by
          refine ⟨w.length - 1, by omega, pos (-1) 1 1, (st_marks _ _ _).2.2, ?_⟩
          funext i
          fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
        refine h3.vac (h2.vac (h1.vac (hcut.vacant (g + 1) (by omega) hg _ (Or.inl hc)) ?_) ?_) ?_
        · intro pl hpl heq
          exact apart_st_st (Nat.lt_succ_self g) (passSched_pos g pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_pre_st hw hL hg (Nat.lt_succ_self g) (preSched_pos g hk pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_seg_st (Nat.lt_succ_self g) (segSched_pos g hk pl hpl) (heq ▸ hc))
    (by
      obtain ⟨fr3, hfr3⟩ := hfr3
      refine ⟨fr3, ?_⟩
      rw [hfr3]
      rfl)
  exact ⟨_, ⟨_, forced, hf0, rfl, hfpl⟩, fr, hfr⟩

/-- **The round invariant is re-established at the next generation.** -/
theorem next_cut (g : ℕ) (hg : g < lastPass w) (st st1 st2 st3 st4 : S.State)
    (hcut : RoundCut S μ p0 w g st) (h1 : Run S st st1 (passSched S μ p0 w g))
    (h2 : Run S st1 st2 (preSched S μ p0 w g)) (h3 : Run S st2 st3 (segSched S μ p0 w g))
    (h4 : Run S st3 st4 (hdSched S μ p0 w g))
    (hfr4 : ∃ fr : EnabledFrontier S st4, fr.moves =
        {translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
          (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g))}) :
    RoundCut S μ p0 w (g + 1) st4 := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  have hnf : (passKey w g).final = false := by
    cases h : (passKey w g).final
    · rfl
    · exact absurd ((passKey_final_iff hw hL g hg.le).mp h) (by omega)
  have hsh : ∀ (a : ℤ) (q : Position 3),
      Position.translate (ofs a (17 * ((g + 1 : ℕ) : ℤ))) q =
        Position.translate (ofs a (17 * (g : ℤ))) (Position.translate (pos 0 17 0) q) := by
    intro a q
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring
  have hhead : ∀ q ∈ headGeom, ¬ Configuration.Vacant st4.1
      (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) q) := by
    intro q hq
    have hmem : q ∈ (headTemplate μ (par p0 g) (passKey w g)).map Prod.fst := by
      rw [headTemplate_fst]
      exact hq
    obtain ⟨e, he, hee⟩ := mem_template rfl hmem
    obtain ⟨pl, hpl, hpos⟩ := mem_piece S
      (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) he
    have := h4.occ_mem hpl
    rw [hpos, hee] at this
    exact this
  constructor
  · intro k hk'
    obtain ⟨t, ht, htk⟩ := stations_cover (delayDriver μ (par p0 g)) (passStart g)
      (stageRow w g) k (by rw [stageRow_length]; exact hk')
    obtain ⟨-, hb2⟩ := station_bits g t ht
    have hw1 := (stationWrites μ (par p0 g) t.1 t.2.1).1
    obtain ⟨e, he, hee⟩ := mem_template rfl hw1
    obtain ⟨pl, hpl, hpos⟩ := station_placed (S := S) g t ht e he
    have := h4.occ (h3.occ (h2.occ (h1.occ_mem hpl)))
    rw [hpos, hee] at this
    rw [hsh, ← htk, hb2]
    exact this
  · intro k hk'
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨pl, hpl, hpos⟩ := seg_places (S := S) (μ := μ) (p0 := p0) g hk 0 (by omega)
        (pos 31 18 1) (by simpa using route_marks.1)
      have := h4.occ (h3.occ_mem hpl)
      rw [hpos] at this
      rw [hsh]
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos, exitGuard, DelayStructuralPassDriver.exitGuard] <;> omega
    · obtain ⟨pl, hpl, hpos⟩ := seg_places (S := S) (μ := μ) (p0 := p0) g hk k hk'
        (pos 31 19 0) (by rw [if_neg h0]; exact route_marks.2.1)
      have := h4.occ (h3.occ_mem hpl)
      rw [hpos] at this
      rw [hsh]
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos, exitGuard, DelayStructuralPassDriver.exitGuard, h0] <;> omega
  · have := hhead _ route_marks.2.2.2.1
    rw [hsh]
    convert this using 2
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
  · have := hhead _ route_marks.2.2.2.2.1
    rw [hsh]
    convert this using 2
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
  · intro g' hg' hg'G c hc
    have hv := hcut.vacant g' (by omega) hg'G c hc
    have hne : ∀ c', RoundCell p0 w g c' → c ≠ c' := by
      intro c' hc' heq
      subst heq
      exact round_apart hw hL (by omega : g < g') hg'G hc' hc
    refine h4.vac (h3.vac (h2.vac (h1.vac hv ?_) ?_) ?_) ?_
    · intro pl hpl; exact hne _ (Or.inl (passSched_pos g pl hpl))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inl (preSched_pos g hk pl hpl)⟩))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inl (segSched_pos g hk pl hpl))⟩))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inr (hdSched_pos g hk pl hpl))⟩))
  · obtain ⟨F, hF⟩ := hfr4
    refine ⟨F, ?_⟩
    rw [hF]
    congr 1
    have hph := passKey_phase hw hL g hg.le
    have hns := nextStart_live _ hlive hnf
    have hps : passStart (g + 1) = startOf ((g + 1) % 32) false := by
      simp [DelayStructuralWord.passStart]
    change translateMove _ (pos (-1) 18 1, luTile μ (par p0 g).flip (nextState (passKey w g))) = _
    rw [par_succ, hps, hns, hph, show (g % 32 + 1) % 32 = (g + 1) % 32 by omega]
    simp only [translateMove]
    congr 1
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> omega

omit hw hL in
theorem getLast_schedFrom (d : ℕ) :
    ∀ g, zSched S μ p0 w (g + d) ≠ [] →
      (schedFrom S μ p0 w d g).getLast? = (zSched S μ p0 w (g + d)).getLast? := by
  induction d with
  | zero =>
      intro g hne
      exact getLast?_append_ne _ _ hne
  | succ d ih =>
      intro g hne
      have hne' : zSched S μ p0 w (g + 1 + d) ≠ [] := by
        rw [show g + 1 + d = g + (d + 1) by omega]; exact hne
      have hih := ih (g + 1) hne'
      have hsne : schedFrom S μ p0 w d (g + 1) ≠ [] := by
        intro h0
        rw [h0, List.getLast?_nil] at hih
        exact hne' (List.getLast?_eq_none_iff.mp hih.symm)
      show (roundSched S μ p0 w g ++ schedFrom S μ p0 w d (g + 1)).getLast? = _
      rw [getLast?_append_ne _ _ hsne, hih, show g + 1 + d = g + (d + 1) by omega]

end Stage

#check @prefix_phase
#print axioms prefix_phase
end Tile.Section4.Round3.PassDriverDelayStage
