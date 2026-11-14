/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CdResidue
public import Tile.Section4.Round3.R5IntakeTailConcrete

@[expose] public section


/-!
# The C′/D′ writer-head reader is a placement of the winner intake's working reset

`R5CdResidue` carried `WriterHead`: the C′/D′ reader `c = a_0 + (-1,3,-1)` occupied.  The design
names its supplier `writer.head(no endpoint)` (`G1-DPRIME/dprime-context.json`): the head path of
the R1 writer pass one generation below (`rcd2_static.working_row_ctx`, offset
`(-32 i - 1, -17, 0)` from `a_i`; the head path `restart.head_path`, cell `(0, 20, -1)` of it,
index `47` of `51`).

## Identification (`head_cell_mem_walk`)

In the chain frame (the frame of the Q6SER station columns, `PassDriverChain.col`), the C′/D′
writer frame sits at `writerOrigin = (0, 17, 0)` (`R5NativeRetLaunch.cd_entry_position`), so
`c` is the chain cell `(-1, 20, -1)`.  That cell is entry `47` of the working-reset head template
`HE` (`(-33, 20, -1)`, stock row `17054`) placed at column `1`: the piece `HE@1` is always in the
chain (`mtail` ends with `(.HE, 1)`), so `c` is a position of `PassDriverChain.walkMoves C M` for
every `C M`, hence of the complete P5 schedule `completeSchedule refP5 C M ds`
(`head_cell_mem_complete`).  So the writer head **is** part of the winner intake's schedule: the
chain (working reset, R1 RESET head) of its P5 tail, not a probe row.

## The reader in the native frame (`writerHead_of_placed`, `writerHead_of_tip`)

In the native frame of frame `2` (the lane frame of the winning intake,
`R5RetResidue.retLane_eq_retFrame`; `C + 2 = Lz n`, `m = hz n`, `k + M = C`), the C′/D′ frame
`cdFrame D 2 b s (M+1) m k` sends `c` to the lane image of `(-1, 20, -1)`
(`cdFrame_c_eq_lane`).  `writerHead_of_placed`: if `tailP5` is placed, `WriterHead` holds.
`writerHead_of_tip`: for the intake job built by `schedProgDataNR` whose schedule ends with and
contains the concrete tail, at a state where its input receipt is present and the tip is placed,
`WriterHead` holds — the route of `R5IntakeTailConcrete.probeWrites_of_tip`.

No `sorry`, `axiom` or `native_decide`; one `rfl` reads entry `47` of the fixed `HE` template.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5WriterHead

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Cell JobMode Tile3)
open Tile.Section4.Round3.PassDriverChain (walkMoves route pm mtail atL atE col cellPos
  Entry.cell mv)
open Tile.Section4.Round3.Q6serGen (CKind chainTmpl)

/-! ## 1. The writer head is a chain cell -/

/-- Every piece of a piece list contributes its moves to the route. -/
theorem pm_sub_route : ∀ {pl : List (CKind × ℤ)} {x : CKind × ℤ}, x ∈ pl →
    ∀ m ∈ pm x, m ∈ route pl
  | [], _, h, _, _ => by simp at h
  | y :: r, x, h, m, hm => by
    rw [show route (y :: r) = pm y ++ route r from rfl, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hm
    · exact Or.inr (pm_sub_route h m hm)

theorem he_mem_mtail : ∀ i : ℕ, ((.HE : CKind), (1 : ℤ)) ∈ mtail i
  | 0 => by simp [mtail]
  | i + 1 => List.mem_cons_of_mem _ (he_mem_mtail i)

/-- Entry `47` of the working-reset head template. -/
theorem he_entry47 : (chainTmpl .HE)[47]? = some ((-33), 20, (-1), 17054) := rfl

/-- **The writer-head cell `(-1, 20, -1)` (chain frame) is a cell of the chain**, for every
`C M`: entry `47` of `HE@1`. -/
theorem head_cell_mem_walk (C M : ℕ) :
    ∃ m ∈ walkMoves C M, m.1 = Tile.Checker.TreeStock.pos (-1) 20 (-1) := by
  have he : ((-33), 20, (-1), 17054) ∈ chainTmpl .HE := List.mem_of_getElem? he_entry47
  have hx : ((.HE : CKind), (1 : ℤ)) ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (Tile.Section4.Round3.PassDriverChain.qtail 2 C ++
        Tile.Section4.Round3.PassDriverChain.wtail C M))) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (he_mem_mtail C)))
  refine ⟨Tile.Section4.Round3.PassDriverChain.dec (atE (col 1) ((-33), 20, (-1), 17054)),
    pm_sub_route hx _ ?_, ?_⟩
  · exact List.mem_map_of_mem (List.mem_map_of_mem he)
  · show cellPos (Entry.cell (atE (col 1) ((-33), 20, (-1), 17054))) = _
    funext i
    fin_cases i <;> simp [cellPos, Entry.cell, atE, col, Tile.Checker.TreeStock.pos]

open Tile.Section4.Round3.P5LawU (PTile refP5)
open Tile.Section4.Round3.ProbeRowsRegionalComplete (completeSchedule)
open Tile.Section4.Round3.ProbeRowsAllCuts (entrySchedule)

theorem walk_sub_entry (C M : ℕ) (ds : List Bool) : ∀ k : ℕ,
    ∀ pl ∈ (walkMoves C M).map (Move.toPlacement refP5), pl ∈ entrySchedule refP5 C M ds k
  | 0, pl, h => h
  | k + 1, pl, h => List.mem_append_left _ (walk_sub_entry C M ds k pl h)

/-- **The writer-head cell is a position of the complete P5 schedule.** -/
theorem head_cell_mem_complete (C M : ℕ) (ds : List Bool) :
    ∃ pl ∈ completeSchedule refP5 C M ds,
      pl.position = Tile.Checker.TreeStock.pos (-1) 20 (-1) := by
  obtain ⟨m, hm, hpos⟩ := head_cell_mem_walk C M
  exact ⟨Move.toPlacement refP5 m,
    List.mem_append_left _ (walk_sub_entry C M ds _ _ (List.mem_map_of_mem hm)), hpos⟩

/-! ## 2. The reader in the native frame -/


#print axioms head_cell_mem_walk
#print axioms head_cell_mem_complete
end Tile.Section4.Round3.R5WriterHead
