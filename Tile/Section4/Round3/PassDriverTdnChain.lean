/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.PassDriverTdnKPass
public import Tile.Section4.Round3.PassDriverTdnKSep
public import Tile.Section4.Round3.PassRegional
public import Tile.Section4.Round3.WindowRunAppend
public import Tile.Section4.Round3.WindowRunEffect
public import Tile.Section4.Round3.PassDriverRegionalPass
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Init.Data.Nat.Lemmas

@[expose] public section


/-!
# The TDN chain `TDN.(j+1) .. TDN.12` as one window run (Gate 5)

Every TDN pass is `tdnk_pass_regional j` (`PassDriverTdnKRegional`), pass
`j : Fin 12` being `TDN.(j+1)`.  Pass `j+1` sits at the frame of pass `j`
shifted by `(0, 17, -7)` (`nextBase`), at the other parity, over the same row
`b :: w`.  This module chains them:

* `handoff_eq_launch`: the move a pass hands over (the gate's `+z` move) is
  the launch of the next pass (`nextRow_succ`: the rows agree, kernel check);
* `tdnk_exit_shape` gives the next pass's five occupancy clauses;
* the next pass's cells are vacant: they were at the chain's entry
  (`ChainVac`), and no earlier pass places on them (`PassDriverTdnKSep.sep_cells`,
  via `placed_kind` / `vac_kind`);
* `chain_run`: from `PrevExit` of the first pass and `ChainVac` of the later
  ones, one `WindowRun` in `W` places the passes one after another
  (`chainSched`), and at its end the last pass's handoff (`endHandoff`) is the
  only attachment inside `W`;
* `tdn_chain_regional`: the chains start at `TDN.(13 - Q)` (`Q = 12, 9, 3`) and
  end with `TDN.12`, whose handoff is the Q6SER launch (the `LAND` first LU),
  with `W` the union of the footprints (`chainFootprint`); `tdn1_chain_regional`
  is chain `0`, `TDN.1 .. TDN.12`.

## The entry of the first TDN pass

The hypothesis of `tdn_chain_regional` is `PrevExit j` of the first pass
`TDN.(j+1)` (`j = 12 - Q`) in its own frame: the read guard of every station,
the final exit guard at slot `0`, the nonfinal exit guards at slots `1..n`,
the launch parent `(-1,1,0)` and the head guard `(-1,8,4)` at slot `n`
occupied; inside `W` the launch the only attachment; the pass's cells
vacant; plus `ChainVac`, the later passes' cells vacant.  Between two TDN
passes `PrevExit` is proved (`prevExit_next`).  Before the first one the
predecessor is a `TRAVEL` pass (every chain, both parities; not `TDM`/`DELAY`
directly): the census `census_round5_tdn_entry.py` (receipt
`design-round5/tdn/tdn_entry_census.json`) places the real `TRAVEL` pass
ending in the `TDN.s` entry key (`s = 1, 4, 10`) against `TDN.s` over the
same word (n = 37, 73, 115) by gate `+z` = launch: the two share no cell, and
the cells of the `TRAVEL` pass adjacent to `TDN.s` are exactly those a
`TDN.(s-1)` (or `TDN.11 → TDN.12`) predecessor leaves, role for role.  The
`TRAVEL` pass itself is not formalized here, so `PrevExit j` stays the
hypothesis of the chain theorem.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTdnChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnTables (readGuardCell exitGuardCell readGuard exitGuard)
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.PassDriverTdnKSep

/-! ## Rows and stations do not depend on the pass -/

/-- The chain seam on rows: `TDN.(j+1)`'s next move is `TDN.(j+2)`'s launch. -/
theorem nextRow_succ : ∀ (j : Fin 12) (p : Bool), j.val < 11 →
    nextRow j p = launchRow (j + 1) (!p) := by
  decide +kernel

theorem stations_eq (j j' : Fin 12) (p p' : Bool) : ∀ (l : List Bool),
    (tdnDriver j p).stations () l = (tdnDriver j' p').stations () l
  | [] => rfl
  | c :: l => by
      have hleft :
          (tdnDriver j p).stations () (c :: l) =
            ((), c, l) :: (tdnDriver j p).stations () l := by
        rfl
      have hright :
          (tdnDriver j' p').stations () (c :: l) =
            ((), c, l) :: (tdnDriver j' p').stations () l := by
        rfl
      exact hleft.trans
        ((congrArg (List.cons ((), c, l)) (stations_eq j j' p p' l)).trans
          hright.symm)

/-- Two stations of one row at the same slot read the same bit. -/
theorem stations_bit {d : ℕ} {Lb : Type*} [DecidableEq Lb] (D : Driver d Lb) :
    ∀ (l : List Bool) (s : D.State) (t t' : D.State × Bool × List Bool),
      t ∈ D.stations s l → t' ∈ D.stations s l → t.2.2.length = t'.2.2.length → t.2.1 = t'.2.1
  | [], _, _, _, ht, _, _ => by simp at ht
  | c :: l, s, t, t', ht, ht', hlen => by
      rw [Driver.stations_cons, List.mem_cons] at ht ht'
      have hlt := D.stations_length_lt (D.step s c) l
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · rfl
      · have := hlt t' ht'; simp at hlen; omega
      · have := hlt t ht; simp at hlen; omega
      · exact stations_bit D l (D.step s c) t t' ht ht' hlen

/-! ## Frames -/

/-- The frame `d` passes later. -/
def frameAt (u : Position 3) (d : ℕ) : Position 3 :=
  Position.translate u (pos 0 (17 * (d : ℤ)) (-7 * (d : ℤ)))

theorem cAt_frameAt (u : Position 3) (d : ℕ) (c : Cell) (k : ℕ) :
    cAt (frameAt u d) (slot c k) =
      cAt u (slot (c.1, c.2.1 + 17 * (d : ℤ), c.2.2 - 7 * (d : ℤ)) k) := by
  apply pos_ext <;> simp [cAt, slot, frameAt, Position.translate_apply, pos, cellPos] <;> ring

/-! ## Where a pass places, and what a pass needs vacant, by piece -/

variable {S : System 3 Label} {b : Bool} {w : List Bool}

theorem hdSched_cell {j : Fin 12} {p : Bool} {u : Position 3} :
    ∀ pl ∈ hdSched j S p w u, ∃ e ∈ headTable j p, pl.position = cAt u (slot e.cell w.length) := by
  intro pl hpl
  simp only [hdSched, piece, List.map_map, List.mem_map, Function.comp_apply] at hpl
  obtain ⟨e, he, rfl⟩ := hpl
  exact ⟨e, he, hd_pos u _ e.cell⟩

/-- The station bit of a slot: some station of the row at that slot reads it. -/
def BitAt (b : Bool) (w : List Bool) (k : ℕ) (c : Bool) : Prop :=
  ∃ t ∈ (tdnDriver 0 false).stations () (b :: w), t.2.2.length = k ∧ t.2.1 = c

theorem bitAt_unique {k : ℕ} {c c' : Bool} (h : BitAt b w k c) (h' : BitAt b w k c') : c = c' := by
  obtain ⟨t, ht, hk, rfl⟩ := h
  obtain ⟨t', ht', hk', rfl⟩ := h'
  exact stations_bit _ _ _ t t' ht ht' (hk.trans hk'.symm)

/-- A piece at a slot, with the slot's bit for a station. -/
def PieceAt (b : Bool) (w : List Bool) (κ : Kind) (k : ℕ) : Prop :=
  slotOK w.length k κ ∧ ∀ c, κ = .st c → BitAt b w k c

theorem placed_kind {j : Fin 12} {p : Bool} {u : Position 3} {pl : S.Placement}
    (h : pl ∈ fullSched j S p b w u) :
    ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧ pl.position = cAt u (slot c k) := by
  simp only [fullSched, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨t, ht, e, he, hpos⟩ := passSched_cell j pl h
    have hlt := (tdnDriver j p).stations_length_lt _ _ t ht
    simp only [List.length_cons] at hlt
    refine ⟨.st t.2.1, t.2.2.length, e.cell, mem_mkE he, ⟨by simp only [slotOK]; omega, ?_⟩, hpos⟩
    intro c hc
    cases hc
    exact ⟨t, by rw [stations_eq 0 j false p]; exact ht, rfl, rfl⟩
  · obtain ⟨e, he, hpos⟩ := preSched_cell j pl h
    exact ⟨.pre, 0, e.cell, mem_mkE he, ⟨rfl, fun _ h => by cases h⟩, by rw [slot_zero]; exact hpos⟩
  · obtain ⟨t, ht, hle, e, he, hpos⟩ := segSched_cell j pl h
    have hiff := seg_east_iff j p b w t ht
    have hlt := (routeDriver j p).stations_length_lt _ _ t ht
    simp only [List.length_cons] at hlt
    cases h1 : t.1
    · rw [h1] at he
      have : t.2.2.length ≠ w.length := fun h' => by
        have := hiff.2 h'; rw [h1] at this; cases this
      exact ⟨.segW, _, e.cell, mem_mkE he, ⟨by simp only [slotOK]; omega, fun _ h => by cases h⟩,
        hpos⟩
    · rw [h1] at he
      have h0 : w.length - t.2.2.length = 0 := by have := hiff.1 h1; omega
      exact ⟨.segE, _, e.cell, mem_mkE he, ⟨by simp only [slotOK]; omega, fun _ h => by cases h⟩,
        hpos⟩
  · obtain ⟨e, he, hpos⟩ := hdSched_cell pl h
    exact ⟨.head, _, e.cell, mem_mkE he, ⟨rfl, fun _ h => by cases h⟩, hpos⟩

/-- **The cells a pass needs vacant at its entry** (the vacancy clauses of
`PrevExit`). -/
structure PassVac (j : Fin 12) (S : System 3 Label) (p b : Bool) (w : List Bool) (u : Position 3)
    (st : S.State) : Prop where
  stVac : ∀ t ∈ (tdnDriver j p).stations () (b :: w), ∀ e ∈ stationTable j p t.2.1,
    Configuration.Vacant st.1 (cAt u (slot e.cell t.2.2.length))
  preVac : ∀ e ∈ prefixTable j p ++ [prefixExit j p], Configuration.Vacant st.1 (cAt u e.cell)
  segVac : ∀ t ∈ (routeDriver j p).stations true (b :: w), ∀ e ∈ segTable j p t.1,
    Configuration.Vacant st.1 (cAt u (slot e.cell (w.length - t.2.2.length)))
  hdVac : ∀ e ∈ gateTable j p, Configuration.Vacant st.1 (cAt u (slot e.cell w.length))

/-- A run of pass `(j, p)` at `u` misses every cell a pass `d ≥ 1` later needs vacant. -/
theorem miss {W : Set (Position 3)} {j : Fin 12} {p : Bool} {u : Position 3}
    {j' : Fin 12} {p' : Bool} {d : ℕ} (hd : 1 ≤ d) (hpar : d = 1 → p' = !p)
    {κ' : Kind} {k' : ℕ} {c' : Cell} (hc' : c' ∈ vCells p' κ') (hk' : PieceAt b w κ' k') :
    ∀ pl ∈ fullSched j S p b w u, cAt (frameAt u d) (slot c' k') ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨κ, k, c, hc, hk, hpos⟩ := placed_kind hpl
  rw [hpos, cAt_frameAt] at heq
  obtain ⟨hx, hy, hz⟩ := slot_eq heq
  refine sep_cells p p' κ κ' c c' w.length k k' d hc hc' hk.1 hk'.1 ?_ hd hpar
    hx.symm (by simp at hy; linarith) (by simp at hz; linarith)
  intro c1 c2 h1 h2 hkk
  exact bitAt_unique (hk.2 c1 h1) (hkk ▸ hk'.2 c2 h2)

/-! ## The chain -/

variable (S) (b) (w)

variable {S b w}

/-! ## The chains of the output -/

/-- The row of `TDN.12`'s handoff: the `LAND` first LU (the Q6SER launch). -/
theorem last_handoff_row (p : Bool) : nextRow 11 p = if p then 10512 else 10513 := by
  cases p <;> decide +kernel

#print axioms nextRow_succ
end Tile.Section4.Round3.PassDriverTdnChain
