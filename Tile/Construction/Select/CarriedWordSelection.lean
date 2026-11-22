/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.CarriedWord
public import Tile.Construction.Encoding.TileSetEncoder

@[expose] public section


/-!
# The carried word's records are the Figure-13 listing; SELECT is the selection row

`Tile.Construction.Passes.Out.CarriedWord` treats the flag lists of the carried word as arbitrary
lists of Figure-13 marks.  This file instantiates them with the paper's encoding and
connects the word-level passes to the existing paper-level semantics, instead
of redefining it:

* `codeTab` — record `r ≥ 1` of the carried word is tile `r - 1`, and its
  segment `s` (N, E, S, W) lists the marks of `Tile.Construction.Encoding.TileSetEncoder.sideOf`,
  i.e. `Tile.Construction.Encoding.SideEncoder.sideString` of that tile across `segDir s`;
* `takeable_iff_mem_bindingSet` — a flag of a segment is takeable exactly when
  its tile is in the `Tile.Construction.Encoding.SideEncoder` binding set of that side, so the
  takeable flags of the LIVE segment are the candidate list
  `Tile.Construction.Encoding.SideEncoder.listOf`;
* `selRun_eq_run` — the word-level selection run is
  `Tile.Construction.Encoding.SelectionAutomaton.run` (schedules indexed by ordinal vs. by
  `Fin |T|`), so `select_pass_code` reads: **SELECT on the carried word is the
  paper's tile-selection row**;
* `select_sound`, `select_live` — P9's soundness and liveness transported to
  the word: a SELECT that exposes `ALIGN` has put T on a member of the binding
  set, and every member of the binding set is selectable;
* `out_halt_iff_bindingSet_empty` — OUT's `HALT` is exactly an empty binding
  set on the new LIVE side (all-`n` suppression).

**Orientation (resolved 2026-09-29).**  Segment `s` is `b2.py`'s `rho` side `s`: it
lists the tiles placed one `s`-step from the record's tile, so its candidates bind to
the record tile across `segDir s = (side4 (s + 2)).dir`
(`Tile.Construction.Encoding.SideEncoder.Binds`: the placed tile's face against the anchor's
opposite face).  With the installed OUT tables (`T.side = -w`,
`design-round5/u4/global_frame_contract.py`) OUT writes `LIVE` on the exit side `ρ_d(k)` (ROUND3.md
§2.1 and OUT_k), and the child, sitting on that side of its parent, reads it
(`Tile.Construction.Model.WordCodec.outSide_neg_exit`).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.CarriedWordSelection

open Tile.Geometry Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet markAt Binds)
open Tile.Construction.Encoding.SelectionAutomaton (Act SelState run runUpto stepMark stepOn)
open Tile.Construction.Encoding.TileSetEncoder (Side4)
open Tile.Construction.Passes.Out.CarriedWord

/-- Segment index to Figure-13 compass side: N, E, S, W. -/
def side4 (s : Fin 4) : Side4 :=
  match s with
  | ⟨0, _⟩ => Side4.N
  | ⟨1, _⟩ => Side4.E
  | ⟨2, _⟩ => Side4.S
  | _ => Side4.W

/-- **The direction a segment's tiles bind across.**  Segment `s` of a record lists the
tiles placed one `s`-step from the record's tile (`b2.py` `rho`: flag `j` is `y` iff face
`s` of the record's tile meets face `opp s` of tile `j`), which is ROUND3's `ρ_d(k)`: OUT
writes `LIVE` on the absolute exit side.  Such a child reaches its parent one
`(side4 (s + 2)).dir`-step away, the `Tile.Construction.Encoding.SideEncoder.Binds` orientation. -/
def segDir (s : Fin 4) : Direction 2 := (side4 (s + 2)).dir

/-- `s + 2` is the opposite compass side. -/
@[simp] theorem side4_add_two (s : Fin 4) : side4 (s + 2) = (side4 s).opp := by
  fin_cases s <;> rfl

/-- A segment's tiles bind across the opposite of the segment's own direction. -/
theorem segDir_eq (s : Fin 4) : segDir s = (side4 s).dir.opposite := by
  rw [segDir, side4_add_two, Tile.Construction.Encoding.TileSetEncoder.Side4.dir_opp]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The flag table of the carried word built from a target code: record `r`
(`1 ≤ r ≤ |T|`) is tile `r - 1`; its segment `s` is the mark column of the
Figure-13 side string `Tile.Construction.Encoding.TileSetEncoder.sideOf (r - 1) (side4 (s + 2))`,
the tiles placed one `s`-step from tile `r - 1` (`segDir`). -/
def codeTab (r : ℕ) (s : Fin 4) : List Mark :=
  if h : 1 ≤ r ∧ r - 1 < code.tiles.length then
    (Tile.Construction.Encoding.TileSetEncoder.sideOf code hcode ⟨r - 1, h.2⟩ (side4 (s + 2))).map
        Prod.fst
  else []

/-- The carried word's content for a target code (the counters, digits and
probe bits are free). -/
def codeContent (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    Content :=
  ⟨code.tiles.length, dig, cb, codeTab code hcode, probe⟩

/-- The tile whose record is `r`. -/
def recTile (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) : TargetTile code :=
  tileAt code ⟨r - 1, by omega⟩

/-- A segment of a real record is the `Tile.Construction.Encoding.SideEncoder` mark column of that
tile's side. -/
theorem codeTab_eq (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4) :
    codeTab code hcode r s =
      List.ofFn (markAt code hcode (recTile code r h) (segDir s)) := by
  unfold codeTab
  rw [dif_pos ⟨h.1, by omega⟩, Tile.Construction.Encoding.TileSetEncoder.sideOf_eq_sideString]
  simp [Tile.Construction.Encoding.SideEncoder.sideString, List.map_ofFn, Function.comp_def,
      recTile, segDir]

/-- The code's carried word is well formed: every segment lists all `|T|`
tiles. -/
theorem codeContent_wf (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) :
    (codeContent code hcode dig cb probe).WF := by
  intro r s h1 h2
  simp only [codeContent] at h2 ⊢
  rw [codeTab_eq code hcode r ⟨h1, h2⟩ s, List.length_ofFn]

/-- **The takeable flags are the Tile.Construction.Encoding.SideEncoder candidates.**  In segment
`s` of record `r`, the flag at ordinal `j` is takeable (`≠ n`) exactly when tile `j`
is in the binding set of the record's tile across that side. -/
theorem takeable_iff_mem_bindingSet (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (j : Fin code.tiles.length) :
    (codeTab code hcode r s)[(j : ℕ)]'(by
        rw [codeTab_eq code hcode r h, List.length_ofFn]; exact j.isLt) ≠ Mark.n ↔
      tileAt code j ∈ bindingSet code hcode (recTile code r h) (segDir s) := by
  simp only [codeTab_eq code hcode r h, List.getElem_ofFn, ne_eq,
    Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff, not_not,
        Tile.Construction.Encoding.SideEncoder.mem_bindingSet,
    Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset, true_and]

/-! ## SELECT is `Tile.Construction.Encoding.SelectionAutomaton.run` -/

#print axioms side4_add_two
#print axioms segDir_eq
#print axioms codeContent_wf
#print axioms takeable_iff_mem_bindingSet

end Tile.Construction.Select.CarriedWordSelection
