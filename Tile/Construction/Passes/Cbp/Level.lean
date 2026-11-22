/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.GridNodup
public import Tile.Construction.Passes.Out.Data
public import Tile.Construction.Passes.Out.BtermLiftJ
public import Tile.Geometry.SegmentBoxes
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# The CBP rows as grid levels (colored one-step proof §4.6, CBP part)

A CBP row (the SELECT row, every ALIGN/PACE phase) of a word of length `L` is, in its own
frame, the level `cbpLevel odd` of `Tile.Construction.Passes.Cbp.GridNodup`:

* station of column `a`: the slot positions of `(cbpData side odd).slots b bp` (read bit `b`,
  written bit `bp`; the positions do not depend on the side, `slotPts_side`);
* last column: the exit extra `(31,2,0)`, the keyed-return tail and its first lower segment;
* not-last columns: a middle lower segment of the keyed return;
* first column: the keyed-return head (without the next row's LU).

`cbpLevel_ok`: every check of one CBP level passes.  `cbp_cbp_ok`: two consecutive rows
(parities `odd`, `!odd`) pass the pair checks when the written bit of a column of the lower row
is the read bit of the same column of the upper row.

Both are proved in parts (`LevelData.ok_of_parts`, `pairOK_of_parts`) by `cbp_close`, which
compares the straight runs of the components (`Tile.Checker.SegmentBoxes`) instead of their cells.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- Lattice point of a position. -/
def toPt (p : Position 3) : Pt := (p 0, p 1, p 2)

/-- The slot points of a CBP station. -/
def slotPts (side : Fin 4) (odd b bp : Bool) : List Pt :=
  ((cbpData side odd).slots b bp).map fun s => toPt s.1

/-- **The slot points do not depend on the side.** -/
theorem slotPts_side (side : Fin 4) (odd b bp : Bool) :
    slotPts side odd b bp = slotPts 0 odd b bp := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

/-- The keyed-return pieces in column coordinates (`sh k` puts piece `k` at column `k - 1`
plus `x = 31`). -/
def retShift : Pt := (31, 0, 0)

/-- The last-column component: extra, tail, first lower segment. -/
def cbpLst : List Pt :=
  (31, 2, 0) :: (Tile.Construction.Passes.Out.BtermLiftJ.tailC.map (· + retShift) ++
    (Tile.Construction.Passes.Out.BtermLiftJ.segC .first).map (· + retShift))

/-- The not-last component: a middle lower segment. -/
def cbpNL : List Pt := (Tile.Construction.Passes.Out.BtermLiftJ.segC .middle).map (· + retShift)

/-- The first-column component: the head path (`sh 0 = (-1,0,0)`). -/
def cbpFst : List Pt := (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst).map
    (· + (-1, 0, 0))

/-- The bits of a CBP column: read bit, written bit. -/
def cbpDom : List Bits :=
  [(false, false, 0), (false, true, 0), (true, false, 0), (true, true, 0)]

/-- **A CBP row as a level.** -/
def cbpLevel (odd : Bool) : LevelData where
  dom := cbpDom
  S := fun d => slotPts 0 odd d.1 d.2.1
  Lst := cbpLst
  NL := cbpNL
  Fst := cbpFst

/-! Corner geometry of the CBP components. Covers are inherited from the generic
polyline theorem, so consumers compare runs without traversing station cells. -/
end Tile.Construction.Passes.Cbp.Level
namespace Tile.Construction.Passes.Cbp.Level.Boxes
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline cover_polyline)

/-- Reader corners through the read-bit choice. -/
def readerCorners (b : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
    (2, c, 0), (1, c, 0), (1, y, 0), (0, y, 0)]

open Tile.Geometry.Segments
  (axisSegment axisSegment_nodup axisSegment_inBox axisSegment_ne_start
    polyFrom)

/-- A one-cell eastward source run consists only of its new endpoint. -/
private theorem unit_east_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x + 1, y, z)) :
    q = (x + 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x + 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x + 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (by omega : x ≤ x + 1)] at hxlo
  rw [max_eq_right (by omega : x ≤ x + 1)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x + 1 := by
    by_cases hneq : q.1 = x + 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell westward source run consists only of its new endpoint. -/
private theorem unit_west_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x - 1, y, z)) :
    q = (x - 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x - 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x - 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (by omega : x - 1 ≤ x)] at hxlo
  rw [max_eq_left (by omega : x - 1 ≤ x)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x - 1 := by
    by_cases hneq : q.1 = x - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell downward source run consists only of its new endpoint. -/
private theorem unit_down_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x, y, z - 1)) :
    q = (x, y, z - 1) := by
  have hbox := axisSegment_inBox (x, y, z) (x, y, z - 1) q hq
  have hne := axisSegment_ne_start (x, y, z) (x, y, z - 1) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  rw [min_eq_right (by omega : z - 1 ≤ z)] at hzlo
  rw [max_eq_left (by omega : z - 1 ≤ z)] at hzhi
  have hz : q.2.2 = z - 1 := by
    by_cases hneq : q.2.2 = z - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · change q.1 = x
    omega
  · change q.2.1 = y
    omega

/-- The last two ground levels remain strictly beyond the initial level. -/
private theorem reader_ground_levels (b : Bool) :
    ∀ t : Int,
      min (if b then 2 else 0) (if b then 3 else -1) ≤ t →
      t ≤ max (if b then 2 else 0) (if b then 3 else -1) →
      t ≠ 1 := by
  cases b <;> simp <;> omega

/-- Concatenating individually simple, disjoint regions preserves simplicity. -/
private theorem nodup_append_fresh {xs ys : List Pt}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hf : ∀ q ∈ xs, q ∉ ys) :
    (xs ++ ys).Nodup := by
  apply List.Nodup.append hx hy
  apply List.disjoint_left.mpr
  intro q hq hr
  exact hf q hq hr

/-- The original reader corners yield a simple path, using fresh
coordinate lanes instead of pairwise source-edge certificates. -/
theorem reader_corners_nodup (b : Bool) :
    (polyline (readerCorners b)).Nodup := by
  let c : Int := if b then 2 else 0
  let y : Int := if b then 3 else -1
  let entrance : List Pt :=
    (-1, 1, 1) :: axisSegment (-1, 1, 1) (1, 1, 1)
  let descent : List Pt :=
    axisSegment (1, 1, 1) (1, 1, 0)
  let outer_lane : List Pt :=
    axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)
  let inner_lane : List Pt :=
    axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)
  let last_lane : List Pt :=
    axisSegment (1, y, 0) (0, y, 0)

  have hshape :
      polyline (readerCorners b) =
        entrance ++ (descent ++
          (outer_lane ++ (inner_lane ++ last_lane))) := by
    dsimp only [entrance, descent, outer_lane, inner_lane, last_lane, c, y]
    simp only [readerCorners, polyline, polyFrom,
      List.cons_append, List.append_assoc, List.append_nil]

  have hlevels : ∀ t : Int, min c y ≤ t → t ≤ max c y → t ≠ 1 := by
    simpa only [c, y] using reader_ground_levels b

  have hentrance : entrance.Nodup := by
    change ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      exact (axisSegment_ne_start _ _ _ h) rfl
    · exact axisSegment_nodup _ _

  have hdescent : descent.Nodup := axisSegment_nodup _ _

  have houter : outer_lane.Nodup := by
    change (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_east_endpoint 1 1 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hinner : inner_lane.Nodup := by
    change (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_west_endpoint 2 c 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hlast : last_lane.Nodup := axisSegment_nodup _ _

  have entrance_height : ∀ q ∈ entrance, q.2.2 = 1 := by
    intro q hq
    change q ∈ ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)) at hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨_, _, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hzlo hzhi
      omega

  have descent_point : ∀ q ∈ descent, q = (1, 1, 0) := by
    intro q hq
    exact unit_down_endpoint 1 1 1 q hq

  have outer_region :
      ∀ q ∈ outer_lane, q.1 = 2 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_east_endpoint 1 1 0 q hq
      rw [heq]
      exact ⟨rfl, rfl⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega⟩

  have inner_region :
      ∀ q ∈ inner_lane,
        q.1 = 1 ∧ q.2.2 = 0 ∧ q.2.1 ≠ 1 := by
    intro q hq
    change q ∈ (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_west_endpoint 2 c 0 q hq
      rw [heq]
      have hc : c ≠ 1 := by
        dsimp [c]
        cases b <;> omega
      exact ⟨rfl, rfl, hc⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega, hlevels q.2.1 hylo hyhi⟩

  have last_region :
      ∀ q ∈ last_lane, q.1 = 0 ∧ q.2.2 = 0 := by
    intro q hq
    have heq := unit_west_endpoint 1 y 0 q hq
    rw [heq]
    exact ⟨rfl, rfl⟩

  have hinner_last : (inner_lane ++ last_lane).Nodup := by
    apply nodup_append_fresh hinner hlast
    intro q hq hlastq
    have hx := (inner_region q hq).1
    have hx' := (last_region q hlastq).1
    omega

  have houter_rest :
      (outer_lane ++ (inner_lane ++ last_lane)).Nodup := by
    apply nodup_append_fresh houter hinner_last
    intro q hq htail
    have hx := (outer_region q hq).1
    rcases List.mem_append.mp htail with hi | hf
    · have hx' := (inner_region q hi).1
      omega
    · have hx' := (last_region q hf).1
      omega

  have hdescent_rest :
      (descent ++ (outer_lane ++ (inner_lane ++ last_lane))).Nodup := by
    apply nodup_append_fresh hdescent houter_rest
    intro q hq htail
    have heq := descent_point q hq
    rcases List.mem_append.mp htail with ho | ht
    · have hx := (outer_region q ho).1
      rw [heq] at hx
      omega
    · rcases List.mem_append.mp ht with hi | hf
      · have hy := (inner_region q hi).2.2
        have hqy : q.2.1 = 1 := by simpa [heq]
        exact hy hqy
      · have hx := (last_region q hf).1
        rw [heq] at hx
        omega

  have hfull :
      (entrance ++ (descent ++
        (outer_lane ++ (inner_lane ++ last_lane)))).Nodup := by
    apply nodup_append_fresh hentrance hdescent_rest
    intro q hq htail
    have hz := entrance_height q hq
    rcases List.mem_append.mp htail with hd | ht
    · have heq := descent_point q hd
      simp [heq] at hz
    · rcases List.mem_append.mp ht with ho | ht'
      · have hz' := (outer_region q ho).2
        omega
      · rcases List.mem_append.mp ht' with hi | hf
        · have hz' := (inner_region q hi).2.1
          omega
        · have hz' := (last_region q hf).2
          omega

  rw [hshape]
  exact hfull

/-- Store and return corners, including the odd station's elbow. -/
def storeCorners (odd b bp : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  if odd then
    [(0, y, 1), (-1, y, 1), (-1, y, 2), (-1, h, 2), (-1, h, 1),
      (2, h, 1), (2, h, 0), (4, h, 0), (4, h, 3), (4, 20, 3),
      (5, 20, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(0, y, 2), (0, h, 2), (2, h, 2), (2, h, 0), (3, h, 0)] ++
      (if bp then [(3, 19, 0)] else []) ++
      [(3, 19, 3), (3, 1, 3), (3, 1, 0)]

/-- The guide corners shared by all CBP stations. -/
def guideCorners : List Pt :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7),
    (31, 9, 6), (31, 7, 6), (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- A positive x run has the strict half-open lower x boundary. -/
private theorem guide_east_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (a, y, z) (b, y, z)) :
    a < q.1 ∧ q.1 ≤ b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (a, y, z) (b, y, z) q hq
  have hn := axisSegment_ne_start (a, y, z) (b, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hxlo
  rw [max_eq_right (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨by omega, hxhi, by omega, by omega⟩

/-- A negative x run has the strict half-open upper x boundary. -/
private theorem guide_west_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (b, y, z) (a, y, z)) :
    a ≤ q.1 ∧ q.1 < b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (b, y, z) (a, y, z) q hq
  have hn := axisSegment_ne_start (b, y, z) (a, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hxlo
  rw [max_eq_left (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨hxlo, by omega, by omega, by omega⟩

/-- A positive y run has the strict half-open lower y boundary. -/
private theorem guide_north_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, a, z) (x, b, z)) :
    a < q.2.1 ∧ q.2.1 ≤ b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, a, z) (x, b, z) q hq
  have hn := axisSegment_ne_start (x, a, z) (x, b, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hylo
  rw [max_eq_right (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨by omega, hyhi, by omega, by omega⟩

/-- A negative y run has the strict half-open upper y boundary. -/
private theorem guide_south_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, b, z) (x, a, z)) :
    a ≤ q.2.1 ∧ q.2.1 < b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, b, z) (x, a, z) q hq
  have hn := axisSegment_ne_start (x, b, z) (x, a, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hylo
  rw [max_eq_left (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨hylo, by omega, by omega, by omega⟩

/-- A positive z run has the strict half-open lower z boundary. -/
private theorem guide_up_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, a) (x, y, b)) :
    a < q.2.2 ∧ q.2.2 ≤ b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, a) (x, y, b) q hq
  have hn := axisSegment_ne_start (x, y, a) (x, y, b) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hzlo
  rw [max_eq_right (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨by omega, hzhi, by omega, by omega⟩

/-- A negative z run has the strict half-open upper z boundary. -/
private theorem guide_down_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, b) (x, y, a)) :
    a ≤ q.2.2 ∧ q.2.2 < b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, b) (x, y, a) q hq
  have hn := axisSegment_ne_start (x, y, b) (x, y, a) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hzlo
  rw [max_eq_left (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨hzlo, by omega, by omega, by omega⟩

/-- Guide-only HALF-OPEN source path. Its start is not prepended. -/
theorem guide_phase_nodup (start_x : Int) (hstart : start_x < 12) :
    (polyFrom (start_x, 1, 0) guideCorners).Nodup := by
  let ingress : List Pt :=
    axisSegment (start_x, 1, 0) (12, 1, 0) ++
    axisSegment (12, 1, 0) (12, 6, 0)
  let rise : List Pt :=
    axisSegment (12, 6, 0) (12, 6, 7) ++
    axisSegment (12, 6, 7) (31, 6, 7)
  let elbow : List Pt :=
    axisSegment (31, 6, 7) (31, 9, 7) ++
    (axisSegment (31, 9, 7) (31, 9, 6) ++
     axisSegment (31, 9, 6) (31, 7, 6))
  let west : List Pt := axisSegment (31, 7, 6) (26, 7, 6)
  let drop : List Pt := axisSegment (26, 7, 6) (26, 7, 0)
  let backtrack : List Pt := axisSegment (26, 7, 0) (26, 1, 0)
  let exit_rail : List Pt := axisSegment (26, 1, 0) (31, 1, 0)

  have hshape :
      polyFrom (start_x, 1, 0) guideCorners =
        ingress ++ (rise ++
          (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail))))) := by
    dsimp only [ingress, rise, elbow, west, drop, backtrack, exit_rail]
    simp only [guideCorners, polyFrom, List.cons_append,
      List.append_assoc, List.append_nil]

  -- Corridor facts, derived directly from source half-open run bounds.
  have ingress_region : ∀ q ∈ ingress,
      q.1 ≤ 12 ∧ q.2.1 ≤ 6 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨_, hx, hy, hz⟩ :=
        guide_east_bounds start_x 12 1 0 hstart q hq
      exact ⟨hx, by omega, hz⟩
    · obtain ⟨_, hy, hx, hz⟩ :=
        guide_north_bounds 12 0 1 6 (by omega) q hq
      exact ⟨by omega, hy, hz⟩

  have rise_region : ∀ q ∈ rise,
      q.2.1 = 6 ∧ 1 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hz, _, _, hy⟩ :=
        guide_up_bounds 12 6 0 7 (by omega) q hq
      exact ⟨hy, by omega⟩
    · obtain ⟨_, _, hy, hz⟩ :=
        guide_east_bounds 12 31 6 7 (by omega) q hq
      exact ⟨hy, by omega⟩

  have elbow_region : ∀ q ∈ elbow,
      q.1 = 31 ∧ 7 ≤ q.2.1 ∧ 6 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))) at hq
    rcases List.mem_append.mp hq with hq | htail
    · obtain ⟨hy, _, hx, hz⟩ :=
        guide_north_bounds 31 7 6 9 (by omega) q hq
      exact ⟨hx, by omega, by omega⟩
    · rcases List.mem_append.mp htail with hdown | hsouth
      · obtain ⟨hz, _, hx, hy⟩ :=
          guide_down_bounds 31 9 6 7 (by omega) q hdown
        exact ⟨hx, by omega, hz⟩
      · obtain ⟨hy, _, hx, hz⟩ :=
          guide_south_bounds 31 6 7 9 (by omega) q hsouth
        exact ⟨hx, hy, by omega⟩

  have west_region : ∀ q ∈ west,
      q.1 ≤ 30 ∧ q.2.1 = 7 ∧ q.2.2 = 6 := by
    intro q hq
    have h := guide_west_bounds 26 31 7 6 (by omega) q hq
    exact ⟨by omega, h.2.2.1, h.2.2.2⟩

  have drop_region : ∀ q ∈ drop,
      q.1 = 26 ∧ q.2.1 = 7 ∧ q.2.2 ≤ 5 := by
    intro q hq
    obtain ⟨_, hz, hx, hy⟩ :=
      guide_down_bounds 26 7 0 6 (by omega) q hq
    exact ⟨hx, hy, by omega⟩

  have backtrack_region : ∀ q ∈ backtrack,
      q.1 = 26 ∧ q.2.2 = 0 ∧ q.2.1 ≤ 6 := by
    intro q hq
    obtain ⟨_, hy, hx, hz⟩ :=
      guide_south_bounds 26 0 1 7 (by omega) q hq
    exact ⟨hx, hz, by omega⟩

  have exit_region : ∀ q ∈ exit_rail,
      27 ≤ q.1 ∧ q.2.1 = 1 ∧ q.2.2 = 0 := by
    intro q hq
    obtain ⟨hx, _, hy, hz⟩ :=
      guide_east_bounds 26 31 1 0 (by omega) q hq
    exact ⟨by omega, hy, hz⟩

  -- Internal freshness at the source joins of the multi-run corridors.
  have ingress_nodup : ingress.Nodup := by
    change (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hy, _⟩ :=
      guide_east_bounds start_x 12 1 0 hstart q hleft
    obtain ⟨hygt, _, _, _⟩ :=
      guide_north_bounds 12 0 1 6 (by omega) q hright
    omega

  have rise_nodup : rise.Nodup := by
    change (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hx, _⟩ :=
      guide_up_bounds 12 6 0 7 (by omega) q hleft
    obtain ⟨hxgt, _, _, _⟩ :=
      guide_east_bounds 12 31 6 7 (by omega) q hright
    omega

  have elbow_tail_nodup :
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6)).Nodup := by
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, _, hy⟩ :=
      guide_down_bounds 31 9 6 7 (by omega) q hleft
    obtain ⟨_, hylt, _, _⟩ :=
      guide_south_bounds 31 6 7 9 (by omega) q hright
    omega

  have elbow_nodup : elbow.Nodup := by
    change (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) elbow_tail_nodup
    intro q hleft htail
    obtain ⟨_, _, _, hz⟩ :=
      guide_north_bounds 31 7 6 9 (by omega) q hleft
    rcases List.mem_append.mp htail with hdown | hsouth
    · have h := guide_down_bounds 31 9 6 7 (by omega) q hdown
      omega
    · have h := guide_south_bounds 31 6 7 9 (by omega) q hsouth
      omega

  have west_nodup : west.Nodup := axisSegment_nodup _ _
  have drop_nodup : drop.Nodup := axisSegment_nodup _ _
  have backtrack_nodup : backtrack.Nodup := axisSegment_nodup _ _
  have exit_nodup : exit_rail.Nodup := axisSegment_nodup _ _

  -- Concatenation of the coordinate corridors preserves simplicity.
  have backtrack_exit_nodup : (backtrack ++ exit_rail).Nodup := by
    apply nodup_append_fresh backtrack_nodup exit_nodup
    intro q hback hexit
    have hx := (backtrack_region q hback).1
    have hx' := (exit_region q hexit).1
    omega

  have drop_tail_nodup :
      (drop ++ (backtrack ++ exit_rail)).Nodup := by
    apply nodup_append_fresh drop_nodup backtrack_exit_nodup
    intro q hdrop htail
    have h := drop_region q hdrop
    rcases List.mem_append.mp htail with hback | hexit
    · have hy := (backtrack_region q hback).2.2
      omega
    · have hx := (exit_region q hexit).1
      omega

  have west_tail_nodup :
      (west ++ (drop ++ (backtrack ++ exit_rail))).Nodup := by
    apply nodup_append_fresh west_nodup drop_tail_nodup
    intro q hwest htail
    have hz := (west_region q hwest).2.2
    rcases List.mem_append.mp htail with hdrop | htail
    · have hz' := (drop_region q hdrop).2.2
      omega
    · rcases List.mem_append.mp htail with hback | hexit
      · have hz' := (backtrack_region q hback).2.1
        omega
      · have hz' := (exit_region q hexit).2.2
        omega

  have elbow_tail_all_nodup :
      (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail)))).Nodup := by
    apply nodup_append_fresh elbow_nodup west_tail_nodup
    intro q helbow htail
    have he := elbow_region q helbow
    rcases List.mem_append.mp htail with hwest | htail
    · have hx := (west_region q hwest).1
      omega
    · rcases List.mem_append.mp htail with hdrop | htail
      · have hx := (drop_region q hdrop).1
        omega
      · rcases List.mem_append.mp htail with hback | hexit
        · have hx := (backtrack_region q hback).1
          omega
        · have hz := (exit_region q hexit).2.2
          omega

  have rise_tail_nodup :
      (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail))))).Nodup := by
    apply nodup_append_fresh rise_nodup elbow_tail_all_nodup
    intro q hrise htail
    have hr := rise_region q hrise
    rcases List.mem_append.mp htail with helbow | htail
    · have hy := (elbow_region q helbow).2.1
      omega
    · rcases List.mem_append.mp htail with hwest | htail
      · have hy := (west_region q hwest).2.1
        omega
      · rcases List.mem_append.mp htail with hdrop | htail
        · have hy := (drop_region q hdrop).2.1
          omega
        · rcases List.mem_append.mp htail with hback | hexit
          · have hz := (backtrack_region q hback).2.1
            omega
          · have hz := (exit_region q hexit).2.2
            omega

  have full_nodup :
      (ingress ++ (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail)))))).Nodup := by
    apply nodup_append_fresh ingress_nodup rise_tail_nodup
    intro q hingress htail
    have hi := ingress_region q hingress
    rcases List.mem_append.mp htail with hrise | htail
    · have hz := (rise_region q hrise).2
      omega
    · rcases List.mem_append.mp htail with helbow | htail
      · have hz := (elbow_region q helbow).2.2
        omega
      · rcases List.mem_append.mp htail with hwest | htail
        · have hz := (west_region q hwest).2.2
          omega
        · rcases List.mem_append.mp htail with hdrop | htail
          · have hx := (drop_region q hdrop).1
            omega
          · rcases List.mem_append.mp htail with hback | hexit
            · have hx := (backtrack_region q hback).1
              omega
            · have hx := (exit_region q hexit).1
              omega

  rw [hshape]
  exact full_nodup

/-- CBP guide at the actual store endpoint, for both source parities. -/
theorem guide_phase_nodup_station (odd : Bool) :
    (polyFrom ((if odd then 5 else 3), 1, 0) guideCorners).Nodup := by
  apply guide_phase_nodup
  cases odd <;> omega

private theorem axis_segment_self (x y z : Int) :
    axisSegment (x, y, z) (x, y, z) = [] := by
  simp [axisSegment]

private theorem even_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp) →
      q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h ≤ 19 := by
    dsimp [h]
    cases bp <;> omega

  -- The five ordered source ducts; the optional h-to-19 run is empty for h=19.
  let inlet : List Pt :=
    axisSegment (0, y, 0) (0, y, 2) ++
    axisSegment (0, y, 2) (0, h, 2)
  let high : List Pt :=
    axisSegment (0, h, 2) (2, h, 2) ++
    axisSegment (2, h, 2) (2, h, 0)
  let ground : List Pt :=
    axisSegment (2, h, 0) (3, h, 0) ++
    axisSegment (3, h, 0) (3, 19, 0)
  let rise : List Pt := axisSegment (3, 19, 0) (3, 19, 3)
  let finish : List Pt :=
    axisSegment (3, 19, 3) (3, 1, 3) ++
    axisSegment (3, 1, 3) (3, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners false b bp) =
        inlet ++ high ++ ground ++ rise ++ finish := by
    cases bp <;>
      simp [storeCorners, polyFrom, inlet, high, ground,
        rise, finish, y, h, List.append_assoc, axis_segment_self]

  have ground_north (q : Pt)
      (hq : q ∈ axisSegment (3, h, 0) (3, 19, 0)) :
      h < q.2.1 ∧ q.2.1 ≤ 19 ∧ q.1 = 3 ∧ q.2.2 = 0 := by
    by_cases hlt : h < 19
    · exact guide_north_bounds 3 0 h 19 hlt q hq
    · have heq : h = 19 := by omega
      rw [heq] at hq
      simp [axis_segment_self] at hq

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      q.1 = 0 ∧
      ((q.2.2 = 1 ∧ q.2.1 = y) ∨
       (q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · have hbound := guide_north_bounds 0 2 y h hyh (x, t, z) hb
      change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega

  have high_region (q : Pt) (hq : q ∈ high) :
      (1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.1 = h ∧ q.2.2 = 2) ∨
      (q.1 = 2 ∧ q.2.1 = h ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
      change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega
    · have hbound := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega

  have ground_region (q : Pt) (hq : q ∈ ground) :
      q.1 = 3 ∧ h ≤ q.2.1 ∧ q.2.1 ≤ 19 ∧ q.2.2 = 0 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 2 h 0 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega
    · have he := ground_north (x, t, z) hb
      change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 3 ∧ q.2.1 = 19 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by
    rcases q with ⟨x, t, z⟩
    have hb := guide_up_bounds 3 19 0 3 (by omega) (x, t, z) hq
    change 0 < z ∧ z ≤ 3 ∧ x = 3 ∧ t = 19 at hb
    change x = 3 ∧ t = 19 ∧ 1 ≤ z ∧ z ≤ 3
    omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 3 ∧
      ((q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 < 19) ∨
       (q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
      change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega
    · have he := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega

  -- Each phase itself is simple; shared waypoints are excluded at the
  -- starts of later half-open segments.
  have inlet_nodup : inlet.Nodup := by
    change (axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
    have hright := guide_north_bounds 0 2 y h hyh (x, t, z) hb
    change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hleft
    change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hright
    omega

  have high_nodup : high.Nodup := by
    change (axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
    have hright := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
    change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hleft
    change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hright
    omega

  have ground_nodup : ground.Nodup := by
    change (axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have he := unit_east_endpoint 2 h 0 (x, t, z) ha
    simp only [Prod.mk.injEq] at he
    have hn := ground_north (x, t, z) hb
    change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at hn
    omega

  have rise_nodup : rise.Nodup := axisSegment_nodup _ _

  have finish_nodup : finish.Nodup := by
    change (axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hs := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
    have hd := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
    change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at hs
    change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at hd
    omega

  -- The coordinate regions remain disjoint under concatenation.
  have inlet_high_nodup : (inlet ++ high).Nodup := by
    apply nodup_append_fresh inlet_nodup high_nodup
    intro q hi hh'
    have ha := inlet_region q hi
    have hb := high_region q hh'
    omega

  have inlet_high_ground_nodup : ((inlet ++ high) ++ ground).Nodup := by
    apply nodup_append_fresh inlet_high_nodup ground_nodup
    intro q hprefix hg
    have hc := ground_region q hg
    rcases List.mem_append.mp hprefix with hi | hh'
    · have ha := inlet_region q hi
      omega
    · have ha := high_region q hh'
      omega

  have inlet_high_ground_rise_nodup :
      (((inlet ++ high) ++ ground) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_high_ground_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hg
    · rcases List.mem_append.mp hprefix with hi | hh'
      · have ha := inlet_region q hi
        omega
      · have ha := high_region q hh'
        omega
    · have ha := ground_region q hg
      omega

  have all_nodup :
      ((((inlet ++ high) ++ ground) ++ rise) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_high_ground_rise_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hi | hh'
        · have ha := inlet_region q hi
          omega
        · have ha := high_region q hh'
          omega
      · have ha := ground_region q hg
        omega
    · have ha := rise_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners false b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners false b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (high ++ (ground ++ (rise ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hh' | hrest
      · have ha := high_region q hh'
        omega
      · rcases List.mem_append.mp hrest with hg | hrest
        · have ha := ground_region q hg
          omega
        · rcases List.mem_append.mp hrest with hr | hf
          · have ha := rise_region q hr
            omega
          · have ha := finish_region q hf
            omega


private theorem odd_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp) →
      q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h < 20 := by
    dsimp [h]
    cases bp <;> omega

  -- The four short/long legs of the inlet duct.
  let mouth : List Pt := axisSegment (0, y, 0) (0, y, 1)
  let west : List Pt := axisSegment (0, y, 1) (-1, y, 1)
  let up : List Pt := axisSegment (-1, y, 1) (-1, y, 2)
  let climb : List Pt := axisSegment (-1, y, 2) (-1, h, 2)
  let inlet : List Pt := mouth ++ west ++ up ++ climb

  -- Upper elbow, rightward bridge, drop and eastward high-ground turn.
  let upper_down : List Pt := axisSegment (-1, h, 2) (-1, h, 1)
  let upper_east : List Pt := axisSegment (-1, h, 1) (2, h, 1)
  let ground_down : List Pt := axisSegment (2, h, 1) (2, h, 0)
  let ground_east : List Pt := axisSegment (2, h, 0) (4, h, 0)
  let upper : List Pt :=
    upper_down ++ upper_east ++ ground_down ++ ground_east

  let rise : List Pt :=
    axisSegment (4, h, 0) (4, h, 3) ++
    axisSegment (4, h, 3) (4, 20, 3)
  let return_run : List Pt :=
    axisSegment (4, 20, 3) (5, 20, 3) ++
    axisSegment (5, 20, 3) (5, 1, 3)
  let finish : List Pt := axisSegment (5, 1, 3) (5, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners true b bp) =
        inlet ++ upper ++ rise ++ return_run ++ finish := by
    simp [storeCorners, polyFrom, inlet, upper, mouth, west, up, climb,
      upper_down, upper_east, ground_down, ground_east,
      rise, return_run, finish, y, h, List.append_assoc]

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧
      ((q.2.1 = y ∧ q.2.2 = 1) ∨
       (q.1 = -1 ∧ q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ mouth ++ west ++ up ++ climb at hq
    have hq_normal : (x, t, z) ∈ (mouth ++ (west ++ (up ++ climb))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hm | hrest
    · have he := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at he
      change -1 ≤ x ∧ x ≤ 0 ∧
        ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · rcases List.mem_append.mp hrest with hw | hrest
      · have he := unit_west_endpoint 0 y 1 (x, t, z) hw
        simp only [Prod.mk.injEq] at he
        change -1 ≤ x ∧ x ≤ 0 ∧
          ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
        omega
      · rcases List.mem_append.mp hrest with hu | hc
        · have he := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
          change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega
        · have he := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
          change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega

  have upper_region (q : Pt) (hq : q ∈ upper) :
      q.2.1 = h ∧
      ((-1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.2 = 1) ∨
       (2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.2 = 0)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈
      upper_down ++ upper_east ++ ground_down ++ ground_east at hq
    have hq_normal : (x, t, z) ∈ (upper_down ++ (upper_east ++ (ground_down ++ ground_east))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hd | hrest
    · have hb := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at hb
      change t = h ∧
        ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
         (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
      omega
    · rcases List.mem_append.mp hrest with he | hrest
      · have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
        change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
        change t = h ∧
          ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
           (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
        omega
      · rcases List.mem_append.mp hrest with hg | ht
        · have hb := unit_down_endpoint 2 h 1 (x, t, z) hg
          simp only [Prod.mk.injEq] at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega
        · have hb := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) ht
          change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 4 ∧
      ((q.2.1 = h ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3) ∨
       (q.2.2 = 3 ∧ h < q.2.1 ∧ q.2.1 ≤ 20)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega
    · have he := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hb
      change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega

  have return_region (q : Pt) (hq : q ∈ return_run) :
      q.1 = 5 ∧ q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ 20 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 4 20 3 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega
    · have he := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hb
      change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 5 ∧ q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2 := by
    rcases q with ⟨x, t, z⟩
    have he := guide_down_bounds 5 1 0 3 (by omega) (x, t, z) hq
    change 0 ≤ z ∧ z < 3 ∧ x = 5 ∧ t = 1 at he
    change x = 5 ∧ t = 1 ∧ 0 ≤ z ∧ z ≤ 2
    omega

  -- Inlet is a monotone west elbow followed by a strict north ascent.
  have mouth_west_nodup : (mouth ++ west).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hm hw
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
    have hb := unit_west_endpoint 0 y 1 (x, t, z) hw
    change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
    simp only [Prod.mk.injEq] at hb
    omega

  have mouth_west_up_nodup : ((mouth ++ west) ++ up).Nodup := by
    apply nodup_append_fresh mouth_west_nodup (axisSegment_nodup _ _)
    intro q hprefix hu
    rcases q with ⟨x, t, z⟩
    have hc := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
    change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at hc
    rcases List.mem_append.mp hprefix with hm | hw
    · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
      omega
    · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
      simp only [Prod.mk.injEq] at ha
      omega

  have inlet_nodup : inlet.Nodup := by
    have hr : (((mouth ++ west) ++ up) ++ climb).Nodup := by
      apply nodup_append_fresh mouth_west_up_nodup (axisSegment_nodup _ _)
      intro q hprefix hc
      rcases q with ⟨x, t, z⟩
      have hn := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
      change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at hn
      rcases List.mem_append.mp hprefix with hprefix | hu
      · rcases List.mem_append.mp hprefix with hm | hw
        · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
          change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
          omega
        · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
          simp only [Prod.mk.injEq] at ha
          omega
      · have ha := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
        change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at ha
        omega
    change (mouth ++ west ++ up ++ climb).Nodup
    simpa only [List.append_assoc] using hr

  -- Upper duct changes from z=1 to z=0 before the high-ground east run.
  have upper_down_east_nodup : (upper_down ++ upper_east).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hd he
    rcases q with ⟨x, t, z⟩
    have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
    have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
    simp only [Prod.mk.injEq] at ha
    change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
    omega

  have upper_down_east_ground_nodup :
      ((upper_down ++ upper_east) ++ ground_down).Nodup := by
    apply nodup_append_fresh upper_down_east_nodup (axisSegment_nodup _ _)
    intro q hprefix hg
    rcases q with ⟨x, t, z⟩
    have hc := unit_down_endpoint 2 h 1 (x, t, z) hg
    simp only [Prod.mk.injEq] at hc
    rcases List.mem_append.mp hprefix with hd | he
    · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at ha
      omega
    · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
      change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
      omega

  have upper_nodup : upper.Nodup := by
    have hr :
        (((upper_down ++ upper_east) ++ ground_down) ++ ground_east).Nodup := by
      apply nodup_append_fresh upper_down_east_ground_nodup (axisSegment_nodup _ _)
      intro q hprefix he
      rcases q with ⟨x, t, z⟩
      have hc := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) he
      change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hc
      rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hd | he'
        · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
          simp only [Prod.mk.injEq] at ha
          omega
        · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he'
          change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
          omega
      · have ha := unit_down_endpoint 2 h 1 (x, t, z) hg
        simp only [Prod.mk.injEq] at ha
        omega
    change (upper_down ++ upper_east ++ ground_down ++ ground_east).Nodup
    simpa only [List.append_assoc] using hr

  have rise_nodup : rise.Nodup := by
    change (axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hu hn
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) hu
    have hb := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hn
    change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at ha
    change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at hb
    omega

  have return_nodup : return_run.Nodup := by
    change (axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q he hs
    rcases q with ⟨x, t, z⟩
    have ha := unit_east_endpoint 4 20 3 (x, t, z) he
    have hb := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hs
    simp only [Prod.mk.injEq] at ha
    change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at hb
    omega

  have finish_nodup : finish.Nodup := axisSegment_nodup _ _

  -- The five coordinate ducts are mutually disjoint.
  have inlet_upper_nodup : (inlet ++ upper).Nodup := by
    apply nodup_append_fresh inlet_nodup upper_nodup
    intro q hi hu
    have ha := inlet_region q hi
    have hb := upper_region q hu
    omega

  have inlet_upper_rise_nodup : ((inlet ++ upper) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_upper_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hi | hu
    · have ha := inlet_region q hi
      omega
    · have ha := upper_region q hu
      omega

  have inlet_upper_rise_return_nodup :
      (((inlet ++ upper) ++ rise) ++ return_run).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_nodup return_nodup
    intro q hprefix hr
    have hc := return_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hs
    · rcases List.mem_append.mp hprefix with hi | hu
      · have ha := inlet_region q hi
        omega
      · have ha := upper_region q hu
        omega
    · have ha := rise_region q hs
      omega

  have all_nodup :
      ((((inlet ++ upper) ++ rise) ++ return_run) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_return_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hs
      · rcases List.mem_append.mp hprefix with hi | hu
        · have ha := inlet_region q hi
          omega
        · have ha := upper_region q hu
          omega
      · have ha := rise_region q hs
        omega
    · have ha := return_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners true b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners true b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (upper ++ (rise ++ (return_run ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hu | hrest
      · have ha := upper_region q hu
        omega
      · rcases List.mem_append.mp hrest with hr | hrest
        · have ha := rise_region q hr
          omega
        · rcases List.mem_append.mp hrest with hs | hf
          · have ha := return_region q hs
            omega
          · have ha := finish_region q hf
            omega

/-- Simplicity of the store phase for either source parity. -/
theorem store_phase_nodup (odd b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)).Nodup := by
  cases odd
  · exact (even_store_phase b bp).1
  · exact (odd_store_phase b bp).1

theorem store_phase_region (odd b bp : Bool) (q : Pt)
    (hq : q ∈ polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)) :
    q.1 ≤ (if odd then 5 else 3) ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  cases odd
  · exact (even_store_phase b bp).2 q hq
  · exact (odd_store_phase b bp).2 q hq

def stationCorners (odd b bp : Bool) : List Pt :=
  readerCorners b ++ storeCorners odd b bp ++ guideCorners

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

def segsS (odd : Bool) (d : Bits) : List Box :=
  cornerBoxes (stationCorners odd d.1 d.2.1)

/-- Every station cell lies in one of its run boxes. -/
theorem cover_S (odd : Bool) (d : Bits) : Cover ((cbpLevel odd).S d) (segsS odd d) := by
  change Cover (slotPts 0 odd d.1 d.2.1) (cornerBoxes (stationCorners odd d.1 d.2.1))
  rw [slotPts_polyline]
  exact cover_polyline _

/-- Corners of the last return component in column coordinates. -/
def lastCorners : List Pt :=
  [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5), (31, 8, 4), (31, 9, 4),
    (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1), (32, 18, -1), (30, 18, -1),
    (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

theorem last_polyline : cbpLst = polyline lastCorners := by
  rfl

/-- Corners of the middle return component in column coordinates. -/
def middleCorners : List Pt :=
  [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
    (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

theorem middle_polyline : cbpNL = polyline middleCorners := by
  rfl

/-- Corners of the head return component in column coordinates. -/
def headCorners : List Pt :=
  [(-1, 8, 6), (-3, 8, 6), (-3, 8, 11), (-3, 24, 11), (-3, 24, 4), (-3, 25, 4), (1, 25, 4),
    (1, 25, -1), (-1, 25, -1), (-1, 18, -1), (-1, 18, 0)]

theorem head_polyline : cbpFst = polyline headCorners := by
  rfl

def segsFst : List Box := cornerBoxes headCorners

theorem cover_Fst (odd : Bool) : Cover (cbpLevel odd).Fst segsFst := by
  change Cover cbpFst (cornerBoxes headCorners)
  rw [head_polyline]
  exact cover_polyline _

def segsNL : List Box := cornerBoxes middleCorners

theorem cover_NL (odd : Bool) : Cover (cbpLevel odd).NL segsNL := by
  change Cover cbpNL (cornerBoxes middleCorners)
  rw [middle_polyline]
  exact cover_polyline _

def segsLst : List Box := cornerBoxes lastCorners

theorem cover_Lst (odd : Bool) : Cover (cbpLevel odd).Lst segsLst := by
  change Cover cbpLst (cornerBoxes lastCorners)
  rw [last_polyline]
  exact cover_polyline _

/-! A closed coordinate rectangle contains every segment box between two
of its points. This works on the source corners, not emitted polyline cells. -/
private theorem in_box_of_segment_box {a b q : Pt}
    (ha : InBox a) (hb : InBox b)
    (hq : Tile.Checker.SegmentBoxes.inBoxB
      (Tile.Checker.SegmentBoxes.segBox a b) q = true) : InBox q := by
  rcases ha with ⟨haxlo, haxhi, haylo, hayhi, hazlo, hazhi⟩
  rcases hb with ⟨hbxlo, hbxhi, hbylo, hbyhi, hbzlo, hbzhi⟩
  rcases (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).mp hq with
    ⟨⟨⟨⟨⟨hxlo, hxhi⟩, hylo⟩, hyhi⟩, hzlo⟩, hzhi⟩
  change min a.1 b.1 ≤ q.1 at hxlo
  change q.1 ≤ max a.1 b.1 at hxhi
  change min a.2.1 b.2.1 ≤ q.2.1 at hylo
  change q.2.1 ≤ max a.2.1 b.2.1 at hyhi
  change min a.2.2 b.2.2 ≤ q.2.2 at hzlo
  change q.2.2 ≤ max a.2.2 b.2.2 at hzhi
  have hxmin : -3 ≤ min a.1 b.1 := le_min haxlo hbxlo
  have hxmax : max a.1 b.1 ≤ 32 := max_le haxhi hbxhi
  have hymin : -1 ≤ min a.2.1 b.2.1 := le_min haylo hbylo
  have hymax : max a.2.1 b.2.1 ≤ 25 := max_le hayhi hbyhi
  have hzmin : -44 ≤ min a.2.2 b.2.2 := le_min hazlo hbzlo
  have hzmax : max a.2.2 b.2.2 ≤ 18 := max_le hazhi hbzhi
  unfold InBox
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A source corner chain bounded in InBox has every corner-segment box
bounded there too. Induction visits only the corner chain. -/
private theorem in_box_of_corner_boxes :
    ∀ xs : List Pt, (∀ p ∈ xs, InBox p) →
      ∀ box ∈ Tile.Checker.SegmentBoxes.cornerBoxes xs,
        ∀ q, Tile.Checker.SegmentBoxes.inBoxB box q = true → InBox q
  | [], _, box, hbox, _, _ => by
      simp [Tile.Checker.SegmentBoxes.cornerBoxes] at hbox
  | [a], hall, box, hbox, q, hq => by
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_singleton] at hbox
      subst box
      have ha : InBox a := hall a (by simp)
      exact in_box_of_segment_box ha ha hq
  | a :: b :: rest, hall, box, hbox, q, hq => by
      have ha : InBox a := hall a (by simp)
      have hb : InBox b := hall b (by simp)
      have htail : ∀ p ∈ b :: rest, InBox p := by
        intro p hp
        exact hall p (List.mem_cons.mpr (Or.inr hp))
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_cons] at hbox
      rcases hbox with rfl | hother
      · exact in_box_of_segment_box ha hb hq
      · exact in_box_of_corner_boxes (b :: rest) htail box hother q hq

/-- A covered point inherits the coordinate bound from source corners.
The Boolean check is discharged by membership, not by evaluating its list. -/
private theorem boxB_of_corner_cover {A xs : List Pt}
    (hcover : Tile.Checker.SegmentBoxes.Cover A
      (Tile.Checker.SegmentBoxes.cornerBoxes xs))
    (hall : ∀ p ∈ xs, InBox p) : boxB A = true := by
  unfold boxB
  apply List.all_eq_true.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  obtain ⟨box, hbox, hqbox⟩ := hcover q hq
  exact in_box_of_corner_boxes xs hall box hbox q hqbox

/-- Convex source-corner containment, through the existing polyline cover. -/
private theorem boxB_polyline_of_corners (xs : List Pt)
    (hall : ∀ p ∈ xs, InBox p) : boxB (polyline xs) = true :=
  boxB_of_corner_cover (cover_polyline xs) hall

/-- Source reader corners, with only the input-bit choice. -/
private theorem reader_corners_in_box (b : Bool) :
    ∀ p ∈ readerCorners b, InBox p := by
  cases b <;> simp [readerCorners, InBox]

/-- Source store corners, including both parity paths and the odd elbow. -/
private theorem store_corners_in_box (odd b bp : Bool) :
    ∀ p ∈ storeCorners odd b bp, InBox p := by
  cases odd <;> cases b <;> cases bp <;>
    simp [storeCorners, InBox]

private theorem guide_corners_in_box :
    ∀ p ∈ guideCorners, InBox p := by
  simp [guideCorners, InBox]

private theorem station_corners_in_box (odd b bp : Bool) :
    ∀ p ∈ stationCorners odd b bp, InBox p := by
  intro p hp
  simp only [stationCorners, List.mem_append] at hp
  rcases hp with (hr | hs) | hg
  · exact reader_corners_in_box b p hr
  · exact store_corners_in_box odd b bp p hs
  · exact guide_corners_in_box p hg

private theorem head_corners_in_box :
    ∀ p ∈ headCorners, InBox p := by
  simp [headCorners, InBox]

private theorem middle_corners_in_box :
    ∀ p ∈ middleCorners, InBox p := by
  simp [middleCorners, InBox]

private theorem last_corners_in_box :
    ∀ p ∈ lastCorners, InBox p := by
  simp [lastCorners, InBox]

/-- Points in a ground corridor stay below its coordinate ceilings. -/
private theorem poly_from_ground_profile :
    ∀ (corners : List Pt) (start : Pt),
      (start.1 ≤ 2 ∧ start.2.1 ≤ 3 ∧ start.2.2 = 0) →
      (∀ c ∈ corners, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0) →
      ∀ (q : Pt), q ∈ polyFrom start corners →
        q.1 ≤ 2 ∧ q.2.1 ≤ 3 ∧ q.2.2 = 0 := by
  intro corners
  induction corners with
  | nil =>
      intro start hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start hs hc q hq
      have hn : next.1 ≤ 2 ∧ next.2.1 ≤ 3 ∧ next.2.2 = 0 :=
        hc next (by simp)
      have ht : ∀ c ∈ rest, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hxmax : max start.1 next.1 ≤ 2 := max_le hs.1 hn.1
        have hymax : max start.2.1 next.2.1 ≤ 3 :=
          max_le hs.2.1 hn.2.1
        have hzmin : min start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        have hzmax : max start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        simp only [Tile.Geometry.Segments.InBox, hzmin, hzmax] at hbox
        omega
      · exact ih next hn ht q htail

/-- The reader's upper rail and ground corridor have distinct heights. -/
private theorem reader_phase_profile (b : Bool) (q : Pt)
    (hq : q ∈ polyline (readerCorners b)) :
    (q.2.2 = 1 ∧ q.2.1 = 1 ∧ q.1 ≤ 1) ∨
    (q.2.2 = 0 ∧ q.1 ≤ 2 ∧ q.2.1 ≤ 3) := by
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  let ground : List Pt := (readerCorners b).drop 3
  change q ∈ ((-1, 1, 1) : Pt) ::
    (axisSegment (-1, 1, 1) (1, 1, 1) ++
      (axisSegment (1, 1, 1) (1, 1, 0) ++
        polyFrom (1, 1, 0) ground)) at hq
  rcases List.mem_cons.mp hq with hpoint | htail
  · subst q
    left
    exact ⟨rfl, rfl, by change (-1 : Int) ≤ 1; omega⟩
  · rcases List.mem_append.mp htail with heast | htail
    · have he := guide_east_bounds (-1) 1 1 1 (by omega) q heast
      rcases he with ⟨_, hx, hy, hz⟩
      exact Or.inl ⟨hz, hy, hx⟩
    · rcases List.mem_append.mp htail with hdown | hground
      · have hd := guide_down_bounds 1 1 0 1 (by omega) q hdown
        rcases hd with ⟨hzlo, hzhi, hx, hy⟩
        right
        exact ⟨by omega, by omega, by omega⟩
      · have hcorners :
            ∀ a ∈ ground, a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0 := by
          change ∀ a ∈ [((2 : Int), (1 : Int), (0 : Int)), (2, if b then 2 else 0, 0),
              (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0), (0, if b then 3 else -1, 0)],
            a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0
          cases b <;> decide
        have hstart :
            ((1, 1, 0) : Pt).1 ≤ 2 ∧
            ((1, 1, 0) : Pt).2.1 ≤ 3 ∧
            ((1, 1, 0) : Pt).2.2 = 0 := by
          change (1 : Int) ≤ 2 ∧ (1 : Int) ≤ 3 ∧ (0 : Int) = 0
          omega
        have hg := poly_from_ground_profile ground (1, 1, 0)
          hstart hcorners q hground
        exact Or.inr ⟨hg.2.2, hg.1, hg.2.1⟩

/-- A polyline through corners east of a bound stays east of it. -/
private theorem poly_from_x_lower :
    ∀ (corners : List Pt) (start : Pt) (floor : Int),
      floor ≤ start.1 →
      (∀ c ∈ corners, floor ≤ c.1) →
      ∀ (q : Pt), q ∈ polyFrom start corners → floor ≤ q.1 := by
  intro corners
  induction corners with
  | nil =>
      intro start floor hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start floor hs hc q hq
      have hn : floor ≤ next.1 := hc next (by simp)
      have ht : ∀ c ∈ rest, floor ≤ c.1 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hmin : floor ≤ min start.1 next.1 := le_min hs hn
        simp only [Tile.Geometry.Segments.InBox] at hbox
        omega
      · exact ih next floor hn ht q htail

/-- Every point of the guide after its entrance is east of its start. -/
private theorem guide_phase_strict_x (start_x : Int) (hstart : start_x < 12)
    (q : Pt) (hq : q ∈ polyFrom (start_x, 1, 0) guideCorners) :
    start_x < q.1 := by
  let tail : List Pt := guideCorners.tail
  change q ∈ axisSegment (start_x, 1, 0) (12, 1, 0) ++
    polyFrom (12, 1, 0) tail at hq
  rcases List.mem_append.mp hq with hfirst | htail
  · exact (guide_east_bounds start_x 12 1 0 hstart q hfirst).1
  · have hcorners : ∀ a ∈ tail, 12 ≤ a.1 := by
      change ∀ a ∈ [((12 : Int), (6 : Int), (0 : Int)), (12, 6, 7), (31, 6, 7),
          (31, 9, 7), (31, 9, 6), (31, 7, 6),
          (26, 7, 6), (26, 7, 0), (26, 1, 0),
          (31, 1, 0)], (12 : Int) ≤ a.1
      decide
    have hx : 12 ≤ q.1 :=
      poly_from_x_lower tail (12, 1, 0) 12
        (by change (12 : Int) ≤ 12; omega) hcorners q htail
    omega

/-- Interpolation of the station is the concatenation of its source phases. -/
private theorem station_phase_split (odd b bp : Bool) :
    polyline (stationCorners odd b bp) =
      polyline (readerCorners b) ++
        polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp) ++
        polyFrom (if odd then 5 else 3, 1, 0) guideCorners := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- A station has no repeated cell by separation of its half-open runs. -/
theorem nodup_S (odd : Bool) (d : Bits) : ((cbpLevel odd).S d).Nodup := by
  rcases d with ⟨b, bp, k⟩
  let reader : List Pt := polyline (readerCorners b)
  let store : List Pt :=
    polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp)
  let guide : List Pt :=
    polyFrom (if odd then 5 else 3, 1, 0) guideCorners
  have hread : reader.Nodup := reader_corners_nodup b
  have hstore : store.Nodup := store_phase_nodup odd b bp
  have hguide : guide.Nodup := guide_phase_nodup_station odd
  have hy_ne : (if b then (3 : Int) else -1) ≠ 1 :=
    reader_ground_levels b (if b then (3 : Int) else -1)
      (min_le_right _ _) (le_max_right _ _)
  have hend : (2 : Int) < (if odd then 5 else 3) := by
    cases odd <;> omega
  have hstart : (if odd then (5 : Int) else 3) < 12 := by
    cases odd <;> omega
  have reader_store_nodup : (reader ++ store).Nodup := by
    apply nodup_append_fresh hread hstore
    intro q hr hs
    have hp := reader_phase_profile b q hr
    have ht := store_phase_region odd b bp q hs
    rcases ht with ⟨_, _, _, hzground, hzupper⟩
    rcases hp with hupper | hground
    · rcases hupper with ⟨hz, hy, hx⟩
      have hcases := hzupper hz
      rcases hcases with hentry | hnorth | heast
      · have hyentry := hentry.1
        omega
      · omega
      · omega
    · rcases hground with ⟨hz, hx, hy⟩
      have hcases := hzground hz
      rcases hcases with hnorth | heast
      · omega
      · omega
  have station_nodup : ((reader ++ store) ++ guide).Nodup := by
    apply nodup_append_fresh reader_store_nodup hguide
    intro q hprefix hg
    have hxguide := guide_phase_strict_x
      (if odd then 5 else 3) hstart q hg
    rcases List.mem_append.mp hprefix with hr | hs
    · have hp := reader_phase_profile b q hr
      rcases hp with hupper | hground
      · have hx := hupper.2.2
        omega
      · have hx := hground.2.1
        omega
    · have hx := (store_phase_region odd b bp q hs).1
      omega
  change (slotPts 0 odd b bp).Nodup
  rw [slotPts_polyline, station_phase_split]
  simpa only [reader, store, guide, List.append_assoc] using station_nodup

theorem boxB_S (odd : Bool) (d : Bits) : boxB ((cbpLevel odd).S d) = true := by
  change boxB (slotPts 0 odd d.1 d.2.1) = true
  rw [slotPts_polyline]
  exact boxB_polyline_of_corners _
    (station_corners_in_box odd d.1 d.2.1)

theorem nodup_Fst (odd : Bool) : ((cbpLevel odd).Fst).Nodup := by
  change cbpFst.Nodup
  rw [head_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_Fst (odd : Bool) : boxB (cbpLevel odd).Fst = true := by
  change boxB cbpFst = true
  rw [head_polyline]
  exact boxB_polyline_of_corners _ head_corners_in_box

theorem nodup_NL (odd : Bool) : ((cbpLevel odd).NL).Nodup := by
  change cbpNL.Nodup
  rw [middle_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_NL (odd : Bool) : boxB (cbpLevel odd).NL = true := by
  change boxB cbpNL = true
  rw [middle_polyline]
  exact boxB_polyline_of_corners _ middle_corners_in_box

theorem nodup_Lst (odd : Bool) : ((cbpLevel odd).Lst).Nodup := by
  change cbpLst.Nodup
  rw [last_polyline]
  exact Tile.Geometry.Segments.nodup_polyline (by decide +kernel) (by decide +kernel)

theorem boxB_Lst (odd : Bool) : boxB (cbpLevel odd).Lst = true := by
  change boxB cbpLst = true
  rw [last_polyline]
  exact boxB_polyline_of_corners _ last_corners_in_box

end Tile.Construction.Passes.Cbp.Level.Boxes
namespace Tile.Construction.Passes.Cbp.Level
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **A CBP row as corner geometry.** Each component of `cbpLevel` written as the polyline of its
corners (`Boxes.stationCorners`, `Boxes.lastCorners`, `Boxes.middleCorners`, `Boxes.headCorners`).
The level and pair checks are stated on this level, which reads no generated station table;
`cbpGeom_eq` identifies it with the installed level through `Boxes.slotPts_polyline` and the three
return polylines. -/
def cbpGeom (odd : Bool) : LevelData where
  dom := cbpDom
  S := fun d => Tile.Checker.SegmentBoxes.polyline (Boxes.stationCorners odd d.1 d.2.1)
  Lst := Tile.Checker.SegmentBoxes.polyline Boxes.lastCorners
  NL := Tile.Checker.SegmentBoxes.polyline Boxes.middleCorners
  Fst := Tile.Checker.SegmentBoxes.polyline Boxes.headCorners

/-- **The installed CBP level is its corner geometry.** -/
theorem cbpGeom_eq (odd : Bool) : cbpGeom odd = cbpLevel odd := by
  unfold cbpGeom cbpLevel
  rw [Boxes.last_polyline, Boxes.middle_polyline, Boxes.head_polyline]
  congr 1
  funext d
  exact (Boxes.slotPts_polyline odd d.1 d.2.1).symm

theorem cbpGeom_dom (odd : Bool) : (cbpGeom odd).dom = cbpDom := rfl

theorem cbpLevel_dom (odd : Bool) : (cbpLevel odd).dom = cbpDom := by
  rw [← cbpGeom_eq]
  exact cbpGeom_dom odd

/-- `disjB` from a cell-pair fact (`disjB` keeps the pairs at offset `v`). -/
theorem _root_.Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall {A B : List Pt} {v : Pt}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b + v) : disjB A B v = true := by
  unfold disjB
  simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  intro a ha b hb
  exact h a ha.1 b hb.1

/-- Separation of covered components implies the windowed grid separation. -/
theorem Boxes.disjB_of_covers {A B : List Pt}
    {S T : List Tile.Checker.SegmentBoxes.Box} {v : Pt}
    (hA : Tile.Checker.SegmentBoxes.Cover A S)
    (hB : Tile.Checker.SegmentBoxes.Cover B T)
    (h : Tile.Checker.SegmentBoxes.apartAllB S T v = true) : disjB A B v = true :=
  disjB_of_forall fun _ ha _ hb =>
    Tile.Checker.SegmentBoxes.ne_shift_of_covers hA hB h ha hb

end Tile.Construction.Passes.Cbp.Level
namespace Tile.Construction.Passes.Cbp.Level.Boxes
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

private def BoundaryProfile (q : Pt) : Prop :=
  -1 ≤ q.1 ∧ q.1 ≤ 31 ∧
  (q.1 = -1 → 1 ≤ q.2.2 ∧ q.2.2 ≤ 2) ∧
  (q.1 = 31 → q.2.2 = 0 ∨ 6 ≤ q.2.2)

/-- Only source edges are tested. The last condition forbids a vertical
segment at x=31 from passing between the low and high strata. -/
private def EdgeProfile (a b : Pt) : Prop :=
  BoundaryProfile a ∧ BoundaryProfile b ∧
  (a.1 ≠ b.1 → a.2.2 = b.2.2) ∧
  (a.1 = 31 → b.1 = 31 →
    (a.2.2 = 0 ∧ b.2.2 = 0) ∨
      (6 ≤ a.2.2 ∧ 6 ≤ b.2.2))

/-- The boundary profile and edge compatibility along successive source corners. -/
private def CornersProfile : List Pt → Prop
  | [] => True
  | [a] => BoundaryProfile a
  | a :: b :: rest => EdgeProfile a b ∧ CornersProfile (b :: rest)

/-- Every coordinate in the closed box of a source edge has the boundary
profile. This is also the axisSegment induction step, since
SegmentBoxes.axisSegment_inBox places each interpolated cell in this box. -/
private theorem profile_of_segment_box {a b q : Pt}
    (hab : EdgeProfile a b)
    (hq : Tile.Checker.SegmentBoxes.inBoxB
      (Tile.Checker.SegmentBoxes.segBox a b) q = true) :
    BoundaryProfile q := by
  rcases hab with ⟨ha, hb, hfixed, hhigh⟩
  rcases (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).mp hq with
    ⟨⟨⟨⟨⟨hxlo, hxhi⟩, _⟩, _⟩, hzlo⟩, hzhi⟩
  change min a.1 b.1 ≤ q.1 at hxlo
  change q.1 ≤ max a.1 b.1 at hxhi
  change min a.2.2 b.2.2 ≤ q.2.2 at hzlo
  change q.2.2 ≤ max a.2.2 b.2.2 at hzhi
  have haxlo := ha.1
  have haxhi := ha.2.1
  have hbxlo := hb.1
  have hbxhi := hb.2.1
  have hmin : -1 ≤ min a.1 b.1 := le_min ha.1 hb.1
  have hmax : max a.1 b.1 ≤ 31 := max_le ha.2.1 hb.2.1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hxneg
    have hend : a.1 = -1 ∨ b.1 = -1 := by
      rcases le_total a.1 b.1 with habx | hbax
      · rw [min_eq_left habx] at hxlo
        exact Or.inl (by omega)
      · rw [min_eq_right hbax] at hxlo
        exact Or.inr (by omega)
    have hboth :
        (1 ≤ a.2.2 ∧ a.2.2 ≤ 2) ∧
        (1 ≤ b.2.2 ∧ b.2.2 ≤ 2) := by
      rcases hend with hleft | hright
      · have hz := ha.2.2.1 hleft
        by_cases heq : a.1 = b.1
        · exact ⟨hz, hb.2.2.1 (by omega)⟩
        · exact ⟨hz, by rw [← hfixed heq]; exact hz⟩
      · have hz := hb.2.2.1 hright
        by_cases heq : a.1 = b.1
        · exact ⟨ha.2.2.1 (by omega), hz⟩
        · exact ⟨by rw [hfixed heq]; exact hz, hz⟩
    have hzl : 1 ≤ min a.2.2 b.2.2 :=
      le_min hboth.1.1 hboth.2.1
    have hzu : max a.2.2 b.2.2 ≤ 2 :=
      max_le hboth.1.2 hboth.2.2
    omega
  · intro hxpos
    have hend : a.1 = 31 ∨ b.1 = 31 := by
      rcases le_total a.1 b.1 with habx | hbax
      · rw [max_eq_right habx] at hxhi
        exact Or.inr (by omega)
      · rw [max_eq_left hbax] at hxhi
        exact Or.inl (by omega)
    have hboth :
        (a.2.2 = 0 ∧ b.2.2 = 0) ∨
        (6 ≤ a.2.2 ∧ 6 ≤ b.2.2) := by
      rcases hend with hleft | hright
      · by_cases heq : a.1 = b.1
        · exact hhigh hleft (by omega)
        · have hz := hfixed heq
          rcases ha.2.2.2 hleft with hzero | hlarge
          · exact Or.inl ⟨hzero, by omega⟩
          · exact Or.inr ⟨hlarge, by omega⟩
      · by_cases heq : a.1 = b.1
        · exact hhigh (by omega) hright
        · have hz := hfixed heq
          rcases hb.2.2.2 hright with hzero | hlarge
          · exact Or.inl ⟨by omega, hzero⟩
          · exact Or.inr ⟨by omega, hlarge⟩
    rcases hboth with hzero | hlarge
    · left
      have hz : q.2.2 = 0 := by
        rcases hzero with ⟨hza, hzb⟩
        simp [hza, hzb] at hzlo hzhi
        omega
      exact hz
    · right
      have hzl : 6 ≤ min a.2.2 b.2.2 :=
        le_min hlarge.1 hlarge.2
      omega

/-- Every box along a compatible corner chain preserves the boundary profile. -/
private theorem profile_of_corner_boxes :
    ∀ xs : List Pt, CornersProfile xs →
      ∀ box ∈ Tile.Checker.SegmentBoxes.cornerBoxes xs,
        ∀ q, Tile.Checker.SegmentBoxes.inBoxB box q = true →
          BoundaryProfile q
  | [], _, box, hbox, _, _ => by
      simp [Tile.Checker.SegmentBoxes.cornerBoxes] at hbox
  | [a], ha, box, hbox, q, hq => by
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_singleton] at hbox
      subst box
      have haa : EdgeProfile a a := by
        refine ⟨ha, ha, ?_, ?_⟩
        · intro hne
          exact False.elim (hne rfl)
        · intro hx _
          rcases ha.2.2.2 hx with hz | hz
          · exact Or.inl ⟨hz, hz⟩
          · exact Or.inr ⟨hz, hz⟩
      exact profile_of_segment_box haa hq
  | a :: b :: rest, hs, box, hbox, q, hq => by
      rcases hs with ⟨hab, hrest⟩
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_cons] at hbox
      rcases hbox with rfl | htail
      · exact profile_of_segment_box hab hq
      · exact profile_of_corner_boxes (b :: rest) hrest box htail q hq

/-- Reader, store, and guide corners satisfy the boundary profile across their joins.
The read bit changes only the y coordinate. -/
private theorem station_corners_profile (odd b bp : Bool) :
    CornersProfile (stationCorners odd b bp) := by
  cases odd <;> cases bp <;>
    simp [CornersProfile, EdgeProfile, BoundaryProfile,
      stationCorners, readerCorners, storeCorners, guideCorners] <;> omega

/-- Installed station cells inherit the source-corner boundary profile. -/
private theorem station_boundary_profile (odd : Bool) (d : Bits)
    (q : Pt) (hq : q ∈ (cbpLevel odd).S d) :
    BoundaryProfile q := by
  obtain ⟨box, hbox, hqbox⟩ := cover_S odd d q hq
  exact profile_of_corner_boxes (stationCorners odd d.1 d.2.1)
    (station_corners_profile odd d.1 d.2.1) box hbox q hqbox

/-- Any vertical shift: the only possible x match for +32 would be
a.x=31 and b.x=-1, but their z strata cannot match. -/
theorem station_disjoint_positive (odd odd' : Bool) (d d' : Bits)
    (dy : Int) :
    Tile.Construction.Passes.Cbp.GridNodup.disjB ((cbpLevel odd).S d)
      ((cbpLevel odd').S d') (32, dy, 0) = true := by
  apply Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall
  intro a ha b hb he
  have hpa := station_boundary_profile odd d a ha
  have hpb := station_boundary_profile odd' d' b hb
  have haxlo := hpa.1
  have haxhi := hpa.2.1
  have hbxlo := hpb.1
  have hbxhi := hpb.2.1
  have hx : a.1 = b.1 + 32 := by
    have h := congrArg (fun q : Pt => q.1) he
    simpa using h
  have hz : a.2.2 = b.2.2 := by
    have h := congrArg (fun q : Pt => q.2.2) he
    simpa using h
  have ha31 : a.1 = 31 := by omega
  have hbneg : b.1 = -1 := by omega
  have hza := hpa.2.2.2 ha31
  have hzb := hpb.2.2.1 hbneg
  rcases hza with hzero | hlarge <;> omega

/-- Reverse horizontal shift, exchanging the same two boundary strata. -/
theorem station_disjoint_negative (odd odd' : Bool) (d d' : Bits)
    (dy : Int) :
    Tile.Construction.Passes.Cbp.GridNodup.disjB ((cbpLevel odd).S d)
      ((cbpLevel odd').S d') (-32, dy, 0) = true := by
  apply Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall
  intro a ha b hb he
  have hpa := station_boundary_profile odd d a ha
  have hpb := station_boundary_profile odd' d' b hb
  have haxlo := hpa.1
  have haxhi := hpa.2.1
  have hbxlo := hpb.1
  have hbxhi := hpb.2.1
  have hx : a.1 = b.1 - 32 := by
    have h := congrArg (fun q : Pt => q.1) he
    simpa [sub_eq_add_neg] using h
  have hz : a.2.2 = b.2.2 := by
    have h := congrArg (fun q : Pt => q.2.2) he
    simpa using h
  have haneg : a.1 = -1 := by omega
  have hb31 : b.1 = 31 := by omega
  have hza := hpa.2.2.1 haneg
  have hzb := hpb.2.2.2 hb31
  rcases hzb with hzero | hlarge <;> omega

end Tile.Construction.Passes.Cbp.Level.Boxes
namespace Tile.Construction.Passes.Cbp.Level
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- Select a CBP component's structural corner cover. -/
macro "cbp_box_cover" : tactic => `(tactic| first
  | with_reducible exact Boxes.cover_S _ _
  | with_reducible exact Boxes.cover_Fst _
  | with_reducible exact Boxes.cover_NL _
  | with_reducible exact Boxes.cover_Lst _)

/-- Close one part of a CBP level or pair check by straight-run boxes (`Tile.Checker.SegmentBoxes`).
Each conjunct is matched by shape at reducible transparency (a `disjB` goal never unifies with
another check by unfolding both), then compared on corner boxes; component nodup and bounds use the
structural polyline lemmas. No cell list is decided by this tactic. -/
macro "cbp_close" : tactic => `(tactic| (
  simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
      pairRight,
    pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
        Bool.or_eq_true,
    decide_eq_true_eq, cbpLevel_dom, cbpDom]
  repeat' apply And.intro
  all_goals first
    | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
    | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
    | with_reducible exact (Boxes.disjB_of_covers (by cbp_box_cover)
        (by cbp_box_cover) (by decide +kernel))
    | with_reducible exact Boxes.nodup_S _ _
    | with_reducible exact Boxes.nodup_Fst _
    | with_reducible exact Boxes.nodup_NL _
    | with_reducible exact Boxes.nodup_Lst _
    | with_reducible exact Boxes.boxB_S _ _
    | with_reducible exact Boxes.boxB_Fst _
    | with_reducible exact Boxes.boxB_NL _
    | with_reducible exact Boxes.boxB_Lst _
    | (left; decide +kernel)
    | (right; exact (Boxes.disjB_of_covers (by cbp_box_cover)
        (by cbp_box_cover) (by decide +kernel)))))

theorem cbpGeom_ok_false : (cbpGeom false).ok = true := by
  refine LevelData.ok_of_parts (by cbp_close) fun d hd => ?_
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by cbp_close, by cbp_close⟩

theorem cbpGeom_ok_true : (cbpGeom true).ok = true := by
  refine LevelData.ok_of_parts (by cbp_close) fun d hd => ?_
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by cbp_close, by cbp_close⟩

theorem cbpLevel_ok_false : (cbpLevel false).ok = true := by
  rw [← cbpGeom_eq]
  exact cbpGeom_ok_false

theorem cbpLevel_ok_true : (cbpLevel true).ok = true := by
  rw [← cbpGeom_eq]
  exact cbpGeom_ok_true

theorem cbpLevel_ok (odd : Bool) : (cbpLevel odd).OK := by
  cases odd
  · exact LevelData.ok_sound cbpLevel_ok_false
  · exact LevelData.ok_sound cbpLevel_ok_true

/-- The column coupling of two consecutive CBP rows: written bit below = read bit above. -/
def writeRead (d d' : Bits) : Bool := d.2.1 == d'.1

/-! The pair checks in parts, one declaration each (a whole pair in one declaration exceeded the
default heartbeats, uis2-62). -/

theorem cbp_same_false_0 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (false, false, 0) =
    true := by cbp_close

theorem cbp_same_false_1 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (false, true, 0) =
    true := by cbp_close

theorem cbp_same_false_2 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (true, false, 0) =
    true := by cbp_close

theorem cbp_same_false_3 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (true, true, 0) =
    true := by cbp_close

theorem cbp_rest_false : pairSameRest (cbpGeom false) (cbpGeom true) 0 = true := by cbp_close

theorem cbp_right_false : pairRight (cbpGeom false) (cbpGeom true) 0 = true := by cbp_close

theorem cbp_left_false : pairLeft (cbpGeom false) (cbpGeom true) 0 = true := by cbp_close

theorem cbp_geom_ok_false : pairOK (cbpGeom false) (cbpGeom true) 0 writeRead = true := by
  refine pairOK_of_parts (fun d hd => ?_) cbp_rest_false cbp_right_false cbp_left_false
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact cbp_same_false_0
  · exact cbp_same_false_1
  · exact cbp_same_false_2
  · exact cbp_same_false_3

theorem cbp_same_true_0 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (false, false, 0) =
    true := by cbp_close

theorem cbp_same_true_1 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (false, true, 0) =
    true := by cbp_close

theorem cbp_same_true_2 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (true, false, 0) =
    true := by cbp_close

theorem cbp_same_true_3 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (true, true, 0) =
    true := by cbp_close

theorem cbp_rest_true : pairSameRest (cbpGeom true) (cbpGeom false) 0 = true := by cbp_close

theorem cbp_right_true : pairRight (cbpGeom true) (cbpGeom false) 0 = true := by cbp_close

theorem cbp_left_true : pairLeft (cbpGeom true) (cbpGeom false) 0 = true := by cbp_close

theorem cbp_geom_ok_true : pairOK (cbpGeom true) (cbpGeom false) 0 writeRead = true := by
  refine pairOK_of_parts (fun d hd => ?_) cbp_rest_true cbp_right_true cbp_left_true
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact cbp_same_true_0
  · exact cbp_same_true_1
  · exact cbp_same_true_2
  · exact cbp_same_true_3

theorem cbp_cbp_ok_false : pairOK (cbpLevel false) (cbpLevel true) 0 writeRead = true := by
  rw [← cbpGeom_eq, ← cbpGeom_eq]
  exact cbp_geom_ok_false

theorem cbp_cbp_ok_true : pairOK (cbpLevel true) (cbpLevel false) 0 writeRead = true := by
  rw [← cbpGeom_eq, ← cbpGeom_eq]
  exact cbp_geom_ok_true

theorem cbp_cbp_ok (odd : Bool) : pairOK (cbpLevel odd) (cbpLevel (!odd)) 0 writeRead = true := by
  cases odd
  · exact cbp_cbp_ok_false
  · exact cbp_cbp_ok_true

end Tile.Construction.Passes.Cbp.Level

#print axioms Tile.Construction.Passes.Cbp.Level.slotPts_side
#print axioms Tile.Construction.Passes.Cbp.Level.cbpLevel_ok
#print axioms Tile.Construction.Passes.Cbp.Level.cbp_cbp_ok
