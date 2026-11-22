/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.KeyedReturnContact
import Tile.Construction.Select.GuideOccupied
import Tile.Construction.Select.CdSelectRawRegistration

/-!
# SourceRegistration: births whose raw parent is a SELECT extra or keyed-return cell

Case `AuthSourceEdge.selectReturn` of `SourceRegistration`: the registered raw parent is a
SELECT return role `R` (`.selectReturn R ch`) that is not the final head of the body (the final
head launches the first dispatch CBP: `selectDispatch`, proved separately).

`raw_select_return_admitted`: the child is the next return role of the same exit, frame and
choice, and is admitted along `AuthSourceEdge.selectReturn`.

* **Body cell** (`R.extra = false`): `Tile.Construction.Return.KeyedReturnContact.body_contact`
  gives the next body cell, or a reference blocker, or an earlier body cell.  The head cell is the
  extra (source-earlier, in `prior`), the stop `(-1,8,4)` is a SELECT strip need, an earlier body
  cell is in `prior`: all three are in `Blk`, excluded by `birth_contact`.  A station guide is the
  cell of an earlier occurrence (`Tile.Construction.Select.GuideOccupied.guide_earlier`), excluded
  by the vacancy of the birth cell in its finite past.
* **Extra** (`R.extra = true`): the key head has two faces.  `-y` looks at its predecessor (the
  final station fork, `predCell`); `+z` carries the keyed `tailEdge 0`, and the whole-U* keyed
  fibre (`Tile.Construction.Return.KeyedFibre.star_fibre`) makes the child the first tail cell
  `tailRest 0`, the first body move.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin
    EntryRef)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)
open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. Literal cells -/

theorem cell_head (side : Fin 4) (odd : Bool) (L : Nat) (hL : 0 < L) :
    P (headCell (L - 1)) =
      Position.translate (cbpStationOrigin side odd L (L - 1))
          (Tile.Checker.TreeStock.pos 31 2 0) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L (L - 1) (by omega)]
  funext axis
  fin_cases axis <;>
    simp [headCell, P, sh, Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cell_stop : P ((0, 8, 4) + sh 0) = Tile.Checker.TreeStock.pos (-1) 8 4 := by
  funext axis
  fin_cases axis <;> simp [P, sh, Tile.Checker.TreeStock.pos]

theorem cell_guide (side : Fin 4) (odd : Bool) (L j : Nat) (hj : j < L) :
    P ((0, 8, 6) + sh (j + 1)) =
      Position.translate (cbpStationOrigin side odd L j)
          (Tile.Construction.Select.Select.pos 31 8 6) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L j hj]
  funext axis
  fin_cases axis <;>
    simp [P, sh, Position.translate, Tile.Checker.TreeStock.pos,
        Tile.Construction.Select.Select.pos] <;> omega

theorem cell_tail0 (side : Fin 4) (odd : Bool) (L : Nat) (hL : 0 < L) :
    nbr (Position.translate (cbpStationOrigin side odd L (L - 1))
        (Tile.Checker.TreeStock.pos 31 2 0))
        Tile.Construction.Family.SelectKeyedRoute.zp = P ((0, 2, 1) + sh (L - 1 + 1)) := by
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L (L - 1) (by omega)]
  funext axis
  fin_cases axis <;>
    simp [nbr, P, sh, Position.translate, Tile.Checker.TreeStock.pos, Direction.step,
      AxisSign.coefficient] <;> omega

theorem cell_pred (side : Fin 4) (odd : Bool) (L : Nat) (hL : 0 < L) :
    nbr (Position.translate (cbpStationOrigin side odd L (L - 1))
        (Tile.Checker.TreeStock.pos 31 2 0))
        Tile.Construction.Family.SelectKeyedRoute.ym =
      Position.translate (columnOrigin L (L - 1)) (Tile.Checker.TreeStock.pos 31 1 0) := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq side odd,
    Tile.Construction.Return.KeyedReturnLinks.origin_val side odd L (L - 1) (by omega)]
  funext axis
  fin_cases axis <;>
    simp [nbr, Position.translate, Tile.Checker.TreeStock.pos, Direction.step,
      AxisSign.coefficient]

/-- The key head has only its `-y` and `+z` faces. -/
theorem head_blank_check (side : Fin 4) (odd : Bool) (key : Key) :
    (directions 3).all (fun q => decide (q = Tile.Construction.Family.SelectKeyedRoute.ym) ||
      decide (q = Tile.Construction.Family.SelectKeyedRoute.zp) ||
      ((cbpData side odd).head (keyId key) q).isNone) = true := by
  -- The head of a live key is an extra (`wf_head_mem`), and the extras check
  -- (`Tile.Construction.Return.KeyedFibre.even_extras_ok`, `odd_extras_ok`) leaves only its `-y`
  -- and `+z` faces.
  have hkey : keyId key ∈ ([0, 1, 2, 3] : List ℕ) := by cases key <;> decide
  have hlive : keyId key ∈ (cbpData side odd).liveKeys := by
    rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys side odd]
    exact hkey
  rw [List.all_eq_true]
  intro q _
  have hface : ∃ R, Tile.Construction.Return.KeyedFibre.extraFace R q
      ((cbpData side odd).head (keyId key) q) = true := by
    cases odd with
    | false =>
        exact ⟨37, Tile.Construction.Return.KeyedFibre.even_extras_ok side _
          (Tile.Construction.Passes.Cbp.Stock.wf_head_mem
              (Tile.Construction.Passes.Cbp.StationLinks.even_wf side) _ hlive) q⟩
    | true =>
        exact ⟨42, Tile.Construction.Return.KeyedFibre.odd_extras_ok side _
          (Tile.Construction.Passes.Cbp.Stock.wf_head_mem
              (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side) _ hlive) q⟩
  obtain ⟨R, hR⟩ := hface
  generalize (cbpData side odd).head (keyId key) q = o at hR ⊢
  cases o with
  | none => simp
  | some L =>
      obtain ⟨c, vals⟩ := L
      simp only [Tile.Construction.Return.KeyedFibre.extraFace, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hR
      rcases hR with ⟨⟨hq, -⟩, -⟩ | ⟨⟨hq, -⟩, -⟩ <;> simp [hq]

theorem head_blank (side : Fin 4) (odd : Bool) (key : Key) (q : Direction 3)
    (h1 : q ≠ Tile.Construction.Family.SelectKeyedRoute.ym)
        (h2 : q ≠ Tile.Construction.Family.SelectKeyedRoute.zp) :
    (cbpData side odd).head (keyId key) q = none := by
  have h := List.all_eq_true.mp (head_blank_check side odd key) q (mem_directions q)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  rcases h with (h | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

/-! ## 2. Moves of a return role -/

theorem body_len (R : SelectReturnRole) (hx : R.extra = false) :
    R.moves.length = (bodyM (R.word.bits.length - 1)).length := by
  have h := congrArg List.length (Tile.Construction.Tower.BlockedOccupied.moves_cells R)
  rw [List.length_map, hx] at h
  rw [h]
  simp [Tile.Construction.Tower.BlockedOccupied.retCells]

theorem body_move (R : SelectReturnRole) (hx : R.extra = false)
    (hi : R.index.val < (bodyM (R.word.bits.length - 1)).length) :
    (R.position, R.tile) =
      placeMove R.side R.odd R.exit.key R.frame ((bodyM (R.word.bits.length -
          1))[R.index.val]'hi) := by
  obtain ⟨word, side, odd, frame, frame_eq, exit, extra, index⟩ := R
  subst hx
  simp only [SelectReturnRole.position, SelectReturnRole.tile, SelectReturnRole.localMove,
    SelectReturnRole.moves, placeMove, List.get_eq_getElem]
  simp only [Bool.false_eq_true, ↓reduceIte, CbpExit.returnMoves, List.getElem_map]

theorem extra_move (R : SelectReturnRole) (hx : R.extra = true) :
    R.position = R.frame.place (Position.translate
        (cbpStationOrigin R.side R.odd R.word.bits.length R.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0)) ∧
      R.tile =
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          R.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell R.side
            (R.odd, l))
          ((cbpData R.side R.odd).head (keyId R.exit.key))) ∧
      R.predecessorPosition = R.frame.place (Position.translate
        (columnOrigin R.word.bits.length (R.word.bits.length - 1))
        (Tile.Checker.TreeStock.pos 31 1 0)) := by
  obtain ⟨word, side, odd, frame, frame_eq, exit, extra, index⟩ := R
  subst hx
  have h0 : index.val = 0 := by
    have := index.isLt
    simp [CbpExit.extraMoves] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [SelectReturnRole.position, SelectReturnRole.localMove, SelectReturnRole.moves,
      List.get_eq_getElem]
    simp only [↓reduceIte, CbpExit.extraMoves, h0, List.getElem_cons_zero]
  · simp only [SelectReturnRole.tile, SelectReturnRole.localMove, SelectReturnRole.moves,
      List.get_eq_getElem]
    simp only [↓reduceIte, CbpExit.extraMoves, h0, List.getElem_cons_zero, exit.live]
  · simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal, h0,
      dite_true, ↓reduceIte]

theorem extra_index (R : SelectReturnRole) (hx : R.extra = true) :
    R.index.val + 1 = R.moves.length := by
  obtain ⟨word, side, odd, frame, frame_eq, exit, extra, index⟩ := R
  subst hx
  have := index.isLt
  simp only [SelectReturnRole.moves, ↓reduceIte, CbpExit.extraMoves, List.length_singleton]
      at this ⊢
  omega

/-- The next role of the same exit in the same list. -/
def nextRole (R : SelectReturnRole) (h : R.index.val + 1 < R.moves.length) : SelectReturnRole :=
  { R with index := ⟨R.index.val + 1, h⟩ }

/-- The first body role after the extra. -/
def bodyRole (R : SelectReturnRole) (h : 0 < R.exit.returnMoves.length) : SelectReturnRole :=
  { R with extra := false, index := ⟨0, h⟩ }

theorem returnMoves_pos (R : SelectReturnRole) : 0 < R.exit.returnMoves.length := by
  obtain ⟨C, hC⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (R.word.bits.length - 1)
  simp [CbpExit.returnMoves, hC]

/-! ## 3. The child node -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem prior_mem_Blk (R : SelectReturnRole) (ch : EntryRef) (q : Position 3)
    (h : q ∈ (AuthSource.selectReturn R ch : AuthSource code hcode hseed).prior) :
    q ∈ (AuthSource.selectReturn R ch : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem stop_mem_Blk (R : SelectReturnRole) (ch : EntryRef) :
    R.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.selectReturn R ch : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.select ⟨R.word, R.side, R.odd, R.frame, R.frame_eq⟩)).map
    Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop, R.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩, ?_, rfl⟩
  simp [strip]

theorem extra_mem_prior (R : SelectReturnRole) (ch : EntryRef) (hx : R.extra = false) :
    R.frame.place (Position.translate
        (cbpStationOrigin R.side R.odd R.word.bits.length R.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0)) ∈
      (AuthSource.selectReturn R ch : AuthSource code hcode hseed).prior := by
  rw [Tile.Construction.Tower.BlockedOccupied.return_prior]
  simp only [Tile.Construction.Tower.BlockedOccupied.retPrior, hx, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_singleton_self _)

theorem body_mem_prior (R : SelectReturnRole) (ch : EntryRef) (hx : R.extra = false)
    (q : Position 3)
    (hq : q ∈ ((bodyM (R.word.bits.length - 1)).take R.index.val).map Prod.fst) :
    R.frame.place q ∈ (AuthSource.selectReturn R ch : AuthSource code hcode hseed).prior := by
  rw [Tile.Construction.Tower.BlockedOccupied.return_prior]
  simp only [Tile.Construction.Tower.BlockedOccupied.retPrior,
      Tile.Construction.Tower.BlockedOccupied.retCells, hx,
    Bool.false_eq_true, ↓reduceIte]
  apply List.mem_append_right
  apply List.mem_map_of_mem
  rw [← List.map_take]
  exact hq

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

theorem exit_column (R : SelectReturnRole) :
    R.exit.column.val = R.word.bits.length - 1 := by
  have := R.exit.final
  omega

theorem word_pos (R : SelectReturnRole) : 0 < R.word.bits.length := by
  have := R.exit.final
  omega

variable {raw : RawSkeleton history} {n : Nat}

/-- **The child node of a non-final SELECT return parent.** -/
theorem return_node (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (R : SelectReturnRole) (ch : EntryRef)
    (hs : (prevOf T c hc p hp).source = .selectReturn R ch)
    (hnot : ¬ (R.extra = false ∧ R.index.val + 1 = R.moves.length)) :
    ∃ after : SelectReturnRole, SelectReturnEdge R after ∧
      (∀ ref, R.exit.choiceBinding R.frame ref (simulator code hcode hseed).seed history.lookup →
        after.exit.choiceBinding after.frame ref (simulator code hcode hseed).seed history.lookup) ∧
      ((history.placement c).position, (history.placement c).tile) =
        (after.position, after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T
      c hc p hp hpar
  rw [hs] at position positive fresh
  change (history.placement c).position = nbr R.position (raw.parent c).direction.opposite
    at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw R.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  have hL := word_pos R
  cases hx : R.extra with
  | false =>
    have hlen := body_len R hx
    have hi1 : R.index.val + 1 < R.moves.length := by
      have := R.index.isLt
      have hm : R.index.val < R.moves.length := by
        simpa only [SelectReturnRole.moves] using this
      by_contra hcon
      exact hnot ⟨hx, by omega⟩
    have hi : R.index.val + 1 < (bodyM (R.word.bits.length - 1)).length := hlen ▸ hi1
    have hmove := body_move R hx (by omega)
    have hpos : R.position = (placeMove R.side R.odd R.exit.key R.frame
        ((bodyM (R.word.bits.length - 1))[R.index.val]'(by omega))).1 := congrArg Prod.fst hmove
    have htile : R.tile = (placeMove R.side R.odd R.exit.key R.frame
        ((bodyM (R.word.bits.length - 1))[R.index.val]'(by omega))).2 := by
      have := congrArg Prod.snd hmove
      exact this
    rw [htile] at positive
    rw [hpos] at position
    rcases Tile.Construction.Return.KeyedReturnContact.body_contact R.side R.odd R.exit.key R.frame
        R.frame_eq
        (R.word.bits.length - 1) R.index.val hi (history.placement c).tile stock _ positive with
      ⟨hnb, hxt⟩ | ⟨q, hq, hnb⟩ | ⟨q, hq, hnb⟩
    · refine ⟨nextRole R hi1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨rfl, rfl⟩⟩, fun _ h => h, ?_⟩
      have hnext := body_move (nextRole R hi1) hx hi
      rw [hnext, position, hnb, hxt]
      rfl
    · exfalso
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range] at hc'
      rcases hc' with rfl | rfl | ⟨j, hj, rfl⟩
      · apply fresh
        rw [position, hnb, cell_head R.side R.odd _ hL, ← exit_column R]
        exact prior_mem_Blk R ch _ (extra_mem_prior R ch hx)
      · apply fresh
        rw [position, hnb, cell_stop]
        exact stop_mem_Blk R ch
      · obtain ⟨g, hg, hgpos⟩ := Tile.Construction.Select.GuideOccupied.guide_earlier T p (hc ▸ hp)
          R ch hs j
          (by rw [exit_column R]; omega)
        apply not_earlier_cell c g (by omega)
        rw [hgpos, position, hnb, cell_guide R.side R.odd R.word.bits.length j (by omega)]
    · exfalso
      apply fresh
      rw [position, hnb]
      exact prior_mem_Blk R ch _ (body_mem_prior R ch hx q hq)
  | true =>
    obtain ⟨hpos, htile, hpred⟩ := extra_move R hx
    rw [htile] at positive
    obtain ⟨e, he⟩ : ∃ e, turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex R.side) e =
        (raw.parent c).direction.opposite :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [← he] at positive position
    obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
    have hnb : ∀ q, nbr R.position (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex R.side)
        q) =
        R.frame.place (nbr (Position.translate
          (cbpStationOrigin R.side R.odd R.word.bits.length R.exit.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0)) q) := by
      intro q
      rw [hpos, ← R.frame_eq]
      exact place_nbr R.frame _ q
    by_cases hym : e = Tile.Construction.Family.SelectKeyedRoute.ym
    · exfalso
      subst hym
      apply fresh
      rw [position, hnb, exit_column R, cell_pred R.side R.odd _ hL, ← hpred]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
    by_cases hzp : e = Tile.Construction.Family.SelectKeyedRoute.zp
    · subst hzp
      rw [Tile.Construction.Return.KeyedReturnLinks.head_zp, Option.map_some] at hX
      have hopp : (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex R.side)
          Tile.Construction.Family.SelectKeyedRoute.zp).opposite =
          turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex R.side)
              Tile.Construction.Family.SelectKeyedRoute.zm :=
        (Tile.Construction.Family.OwnedFrame.turnJ_opp _
            Tile.Construction.Family.SelectKeyedRoute.zp).symm
      rw [hopp, ← Option.some.inj hX] at hT
      have hc := Tile.Construction.Return.KeyedFibre.star_fibre R.side R.odd R.exit.key
          (.tailEdge 0) (by decide) _
        stock _ hT
      have hs' : (Tile.Construction.Return.KeyedFibre.σ R.side).symm
          (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex R.side)
              Tile.Construction.Family.SelectKeyedRoute.zm) =
          Tile.Construction.Family.SelectKeyedRoute.zm := Equiv.symm_apply_apply _ _
      rw [Tile.Construction.Return.KeyedFibre.Concl, hs'] at hc
      have hxt : (history.placement c).tile =
          Tile.Construction.Return.KeyedFibre.keyedTile R.side R.odd R.exit.key (.tailRest 0) := by
        rcases hc with ⟨r', hr', hxr⟩ | ⟨-, hz⟩
        · rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r') _ _ hr' with ⟨h1, -⟩ | h2
          · simp only [Tile.Construction.Passes.Out.BtermLiftJ.recvR,
              Tile.Construction.Passes.Out.BtermLiftJ.RT.role.injEq] at h1
            subst h1
            exact hxr
          · exact absurd h2 (by decide)
        · exact absurd hz (by decide)
      refine ⟨bodyRole R (returnMoves_pos R), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨hx, rfl, extra_index R hx, rfl⟩⟩, fun _ h => h, ?_⟩
      obtain ⟨C, hC⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons
          (R.word.bits.length - 1)
      have hb0 : 0 < (bodyM (R.word.bits.length - 1)).length := by rw [hC]; simp
      rw [body_move (bodyRole R (returnMoves_pos R)) rfl hb0]
      dsimp only [bodyRole]
      rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hC hb0]
      refine Prod.ext ?_ ?_
      · rw [position, hnb, exit_column R, cell_tail0 R.side R.odd _ hL]
        rfl
      · rw [hxt]
        rfl
    · exfalso
      rw [head_blank R.side R.odd R.exit.key e hym hzp] at hX
      cases hX

/-- **SELECT return parent.**  A birth whose registered raw parent is a SELECT extra or
keyed-return cell other than the final head is admitted, as the next return role of the same
exit, along `AuthSourceEdge.selectReturn`. -/
theorem raw_select_return_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (R : SelectReturnRole) (ch : EntryRef)
    (hs : (prevOf T c hc p hp).source = .selectReturn R ch)
    (hnot : ¬ (R.extra = false ∧ R.index.val + 1 = R.moves.length)) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after, edge, hbind, node⟩ := return_node T c hc p hp hpar R ch hs hnot
  have hcb := (prevOf T c hc p hp).choice_bound
  rw [hs] at hcb
  obtain ⟨hb, hearl⟩ := hcb
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.selectReturn after ch) node.symm
    ⟨hbind ch hb, ?_⟩ trivial trivial ?_ ?_
  · cases ch with
    | seed _ => trivial
    | birth k =>
      change k < history.rank c
      have : k < history.rank p := hearl
      omega
  · rw [hs]
    exact AuthSourceEdge.selectReturn R after ch edge
  · intro d hd
    cases hd

end

end Tile.Construction.Select.ReturnRegistration

#print axioms Tile.Construction.Select.ReturnRegistration.head_blank
#print axioms Tile.Construction.Select.ReturnRegistration.return_node
#print axioms Tile.Construction.Select.ReturnRegistration.raw_select_return_admitted
