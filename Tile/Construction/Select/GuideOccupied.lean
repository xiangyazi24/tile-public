/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.EntryAncestry
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Passes.Out.Slots

/-!
# The SELECT station guides behind a registered SELECT return are earlier cells

The keyed return of SELECT forks at every column; the unused upper branch of the tail fork and
of every middle fork but the last looks at the station guide `(31,8,6)` of a column
(`Tile.Construction.Passes.Out.BtermLiftJ.blockersL`).  That cell is not in the return's `Blk`; it
is a cell of the SELECT station of that column.  This module proves, from the corrected tower alone,
that it is the cell of an occurrence of smaller rank (the source analysis, "original-history
occupancy of the unused fork guides").

* `station_anc`: below a registered SELECT station of column `c`, every column `j < c` has a
  registered *last-slot* station of the same word, side, parity and frame.  The parent of a
  registered station is a station along a `SelectStationEdge` (serial or pending: same column;
  `nextColumn`: the previous column's last slot), or the CD gate (column `0`).
* `return_anc`: the same for every column `j ≤ exit.column` below a registered SELECT return
  (parents: an earlier return of the same exit, or the last-slot station of the exit column).
* `guide_slot`: in every station shape of every side and parity, some slot before the last one
  sits at `(31,8,6)` (one literal check per shape).
* `guide_earlier`: hence the guide of column `j` is a source-earlier cell (`prior`) of that
  last-slot station, and by `prior_cells_earlier` the cell of an occurrence of smaller rank.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Tower.EntryAncestry
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin
    EntryRef)

noncomputable section

/-- A non-last cell of a mapped list is the image of a non-last entry. -/
theorem exists_dropLast_of_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {y : β}, y ∈ (l.map f).dropLast → ∃ x ∈ l.dropLast, f x = y
  | [], _, h => by simp only [List.map, List.dropLast, List.not_mem_nil] at h
  | [_], _, h => by simp only [List.map, List.dropLast, List.not_mem_nil] at h
  | a :: a' :: l, y, h => by
    simp only [List.map, List.dropLast, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, by simp only [List.dropLast, List.mem_cons, true_or], h.symm⟩
    · obtain ⟨x, hx, hxy⟩ := exists_dropLast_of_map f (a' :: l) (by simpa only [List.map] using h)
      refine ⟨x, ?_, hxy⟩
      simp only [List.dropLast, List.mem_cons]
      exact Or.inr hx

/-- The guide cell `(31,8,6)` is a cell of the station polyline other than its last
(`Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners`). -/
theorem guide_corner (odd b bp : Bool) :
    ((31, 8, 6) : ℤ × ℤ × ℤ) ∈ (Tile.Geometry.Segments.polyline
      (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners odd b bp)).dropLast := by
  cases odd <;> cases b <;> cases bp <;> decide +kernel

/-- Every station shape has a slot at `(31,8,6)` other than its last slot: the slot positions
are the station polyline (`Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline`). -/
theorem guide_slot_check (side : Fin 4) (odd b bp : Bool) :
    ((cbpData side odd).slots b bp).dropLast.any
      (fun x => decide (x.1 = Tile.Construction.Select.Select.pos 31 8 6)) = true := by
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpData_slots side odd]
  have h := guide_corner odd b bp
  rw [← Tile.Construction.Passes.Cbp.Level.Boxes.slotPts_polyline] at h
  obtain ⟨x, hx, hxe⟩ := exists_dropLast_of_map _ _ h
  refine List.any_eq_true.mpr ⟨x, hx, decide_eq_true ?_⟩
  exact Tile.Construction.Select.SlotGeometry.toPt_inj
      (hxe.trans (Tile.Construction.Select.SlotGeometry.toPt_pos 31 8 6).symm)

theorem guide_slot (side : Fin 4) (odd b bp : Bool) :
    ∃ x ∈ ((cbpData side odd).slots b bp).dropLast, x.1 =
        Tile.Construction.Select.Select.pos 31 8 6 := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp (guide_slot_check side odd b bp)
  exact ⟨x, hx, of_decide_eq_true h⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A registered last-slot SELECT station of column `j` with the given word, side, parity and
frame. -/
def LastReg (T : Tower raw n) (W : WordVersion) (s : Fin 4) (o : Bool) (F : NativeFrame)
    (j : Nat) : Prop :=
  ∃ (R : SelectStationRole) (ch : Option EntryRef),
    Reg T (.selectStation R ch : AuthSource code hcode hseed) ∧
    R.word = W ∧ R.side = s ∧ R.odd = o ∧ R.frame = F ∧ R.column.val = j ∧
    R.slot.val + 1 = ((cbpData R.side R.odd).slots R.trace.row.b R.trace.row.bp).length

/-- **Station ancestry.** -/
theorem station_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : SelectStationRole) (ch : Option EntryRef), (T.1 a ha).source = .selectStation R ch →
      ∀ j, j < R.column.val → LastReg T R.word R.side R.odd R.frame j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R ch hs j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiverSelect context index _ last word side parity frame column first =>
      omega
    | selectStation before _ oldChoice _ edge choice =>
      cases edge with
      | serial word side odd frame column row control written next =>
        have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j (by omega)
        rw [word, side, odd, frame] at this
        exact this
      | pending refinement next =>
        obtain ⟨word, side, odd, frame, column, -⟩ := refinement
        have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j (by omega)
        rw [word, side, odd, frame] at this
        exact this
      | nextColumn word side odd frame last first column control written =>
        rw [column] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j hlt
          rw [word, side, odd, frame] at this
          exact this
        · refine ⟨before, oldChoice, ⟨p, _, hps⟩, word, side, odd, frame, heq.symm, ?_⟩
          exact last

/-- **Return ancestry.** -/
theorem return_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : SelectReturnRole) (ch : EntryRef), (T.1 a ha).source = .selectReturn R ch →
      ∀ j, j ≤ R.exit.column.val → LastReg T R.word R.side R.odd R.frame j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R ch hs j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectReset before _ _ edge =>
      obtain ⟨word, side, odd, frame, column, -, -, -, last, -, -⟩ := edge
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · have := station_anc T (history.rank p) p _ rfl before (some ch) hps j (by omega)
        rw [word, side, odd, frame] at this
        exact this
      · exact ⟨before, some ch, ⟨p, _, hps⟩, word, side, odd, frame, by omega, last⟩
    | selectReturn before _ _ edge =>
      obtain ⟨word, side, odd, frame, column, -⟩ := edge
      have := ih (history.rank p) (hk ▸ hp) p _ rfl before ch hps j (by omega)
      rw [word, side, odd, frame] at this
      exact this

theorem mem_take_map_of_dropLast {α β : Type} (L : List α) (g : α → β) (s : Nat)
    (hs : L.length = s + 1) (x : α) (hx : x ∈ L.dropLast) :
    g x ∈ ((L.take (s + 1)).map g).take s := by
  rw [List.take_of_length_le (l := L) (by omega : L.length ≤ s + 1), ← List.map_take]
  rw [List.dropLast_eq_take, hs, Nat.add_sub_cancel] at hx
  exact List.mem_map_of_mem hx

/-- The guide of a last-slot station's column is one of its source-earlier cells. -/
theorem guide_mem_prior (S : SelectStationRole) (ch : Option EntryRef)
    (hlast : S.slot.val + 1 = ((cbpData S.side S.odd).slots S.trace.row.b S.trace.row.bp).length) :
    S.frame.place (Position.translate
        (cbpStationOrigin S.side S.odd S.word.bits.length S.column.val)
        (Tile.Construction.Select.Select.pos 31 8 6)) ∈
      (AuthSource.selectStation S ch : AuthSource code hcode hseed).prior := by
  obtain ⟨x, hx, hx1⟩ := guide_slot S.side S.odd S.trace.row.b S.trace.row.bp
  change _ ∈ (S.sourcePrefix.take S.slot.val).map Prod.fst
  unfold SelectStationRole.sourcePrefix
  simp only
  refine List.mem_map.mpr ⟨_, mem_take_map_of_dropLast _ _ _ hlast.symm x hx, ?_⟩
  simp only [hx1]

/-- **The guides behind a registered SELECT return are earlier cells.** -/
theorem guide_earlier (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n)
    (R : SelectReturnRole) (ch : EntryRef) (hs : (T.1 a ha).source = .selectReturn R ch)
    (j : Nat) (hj : j ≤ R.exit.column.val) :
    ∃ g : history.NonseedOccurrence, history.rank g < n ∧
      (history.placement g).position = R.frame.place (Position.translate
        (cbpStationOrigin R.side R.odd R.word.bits.length j)
            (Tile.Construction.Select.Select.pos 31 8 6)) := by
  obtain ⟨S, ch', ⟨b, hb, hsb⟩, hW, hside, hodd, hF, hc, hlast⟩ :=
    return_anc T _ a ha rfl R ch hs j hj
  have hq := guide_mem_prior (code := code) (hcode := hcode) (hseed := hseed) S ch' hlast
  rw [hc] at hq
  rw [hW, hside, hodd, hF] at hq
  rw [← hsb] at hq
  obtain ⟨g, hg, hpos⟩ := Tile.Construction.Tower.BlockedOccupied.prior_cells_earlier T _ b hb rfl _
      hq
  exact ⟨g, lt_trans hg hb, hpos⟩

end

end Tile.Construction.Select.GuideOccupied

#print axioms Tile.Construction.Select.GuideOccupied.guide_slot
#print axioms Tile.Construction.Select.GuideOccupied.station_anc
#print axioms Tile.Construction.Select.GuideOccupied.return_anc
#print axioms Tile.Construction.Select.GuideOccupied.guide_earlier
