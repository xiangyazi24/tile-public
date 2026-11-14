/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Assembly

@[expose] public section


/-!
# What the seed occupies, and what it deliberately leaves vacant

The launch layer selects continuations by **occupancy**, so the two halves of
that statement have to be proved separately and neither may be hidden inside the
other.

* **Occupancy, section 3.** The seed really does fill the outward door and one
  micro-`z` reader door of every ordinary hub, and both micro-`z` doors of the
  sentinel hub. These are the intentional blockers.
* **Vacancy, section 4.** The seed fills *nothing else* that row zero or the
  end-of-word route will need: every hub, every free reader door, the sentinel's
  outward door, every cell of every row-zero column, every cell of the row-zero
  end-of-word route, and everything strictly inward of the hub plane.

The vacancy statements are not weakened to accommodate the blockers: a blocked
door is simply not among the cells claimed vacant, and the blockers are listed
by name.

**Certified reimplementation, not a transcription.** No seed table appears in
Meunier et al. §4.2.3; this is a reconstruction that stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory
open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry (columnBase sweepPlane signOf)

/-! ## 1. The named cells of row zero -/

/-- **The hub of logical bit `i` in row zero**, and, at `i = width`, the
end-of-word hub. -/
def hubCell (L : Layout.Data) (i : ℕ) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase i) 0 0)

/-- **The outward end-of-word door of hub `i`**: the cell the previous row's
guard occupies at an ordinary bit, and which stays vacant at end of word. -/
def doorCell (L : Layout.Data) (i : ℕ) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase i) 1 0)

/-- **The blocked reader door of hub `i`**: the micro-`z` cell the seed's bump
occupies, on the side the digit names. -/
def bumpCell (L : Layout.Data) (i : ℕ) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase i) 0 (signOf (bit L i)))

/-- **The free reader door of hub `i`**: the micro-`z` cell on the side opposite
the digit, which the seed leaves vacant and which the row's branch cell will
take. -/
def freeDoorCell (L : Layout.Data) (i : ℕ) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase i) 0 (-signOf (bit L i)))

/-- **A sentinel blocker cell**: one of the two micro-`z` doors of the
end-of-word hub, both of which the seed fills. -/
def sentinelCell (L : Layout.Data) (s : Bool) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (pt (columnBase L.width) 0 (signOf s))

/-! ### The named cells are the accepted coordinates -/

/-- The row-zero hub of logical bit `i` is the accepted arm cell of that column,
hence phase `0` of every row-zero column. -/
theorem hubCell_eq_columnCell (L : Layout.Data) (i : ℕ) (bI bO : Bool) :
    hubCell L i = Frame.frameEmbed L (Incidence.columnCell i 0 bI bO 0) := by
  rw [Incidence.columnCell_zero, hubCell, Geometry.armCell]
  norm_num [sweepPlane]

/-- The blocked reader door is the accepted read bump of that column: the seed
writes exactly what row zero reads. -/
theorem bumpCell_eq_readBump (L : Layout.Data) (i : ℕ) :
    bumpCell L i = Frame.frameEmbed L (Geometry.readBumpCell i 0 (bit L i)) := by
  rw [bumpCell, Geometry.readBumpCell]
  norm_num [sweepPlane]

/-- The free reader door is the accepted probe branch of that column. -/
theorem freeDoorCell_eq_probe (L : Layout.Data) (i : ℕ) :
    freeDoorCell L i = Frame.frameEmbed L (Geometry.probeCell i 0 (bit L i)) := by
  rw [freeDoorCell, Geometry.probeCell]
  norm_num [sweepPlane]

/-- The outward door of hub `i` is one outward step from that hub, so the three
control neighbours of a hub really are the two micro cells and this one. -/
theorem doorCell_eq_translate (L : Layout.Data) (i : ℕ) :
    doorCell L i = Tile.Geometry.Position.translate outw.step (hubCell L i) := by
  rw [doorCell, hubCell, ← Frame.frameEmbed_translate]
  congr 1
  funext m
  fin_cases m <;>
    simp [outw_step, pt, Tile.Geometry.Position.translate_apply]

/-- The blocked reader door is one step from the hub, on the side the digit
names. -/
theorem bumpCell_eq_translate (L : Layout.Data) (i : ℕ) :
    bumpCell L i =
      Tile.Geometry.Position.translate (bumpSide (bit L i)).step (hubCell L i) := by
  rw [bumpCell, hubCell, ← Frame.frameEmbed_translate]
  congr 1
  funext m
  fin_cases m <;>
    simp [bumpSide_step, pt, Tile.Geometry.Position.translate_apply]

/-- The free reader door is one step from the hub, on the side opposite the
digit. -/
theorem freeDoorCell_eq_translate (L : Layout.Data) (i : ℕ) :
    freeDoorCell L i =
      Tile.Geometry.Position.translate (micro (bit L i)).step (hubCell L i) := by
  rw [freeDoorCell, hubCell, ← Frame.frameEmbed_translate]
  congr 1
  cases bit L i <;>
    (funext m
     fin_cases m <;>
       simp [micro, up, dn, pt, Geometry.signOf, Tile.Geometry.Direction.step,
         Tile.Geometry.AxisSign.coefficient,
         Tile.Geometry.Position.translate_apply])

/-- Hub zero is one east step from the seed's start tile, which is what makes the
start tile's single outward-facing seam point at it. -/
theorem hubCell_zero_eq_translate (L : Layout.Data) :
    hubCell L 0 = Tile.Geometry.Position.translate east.step (sitePos L .start) := by
  rw [hubCell, sitePos, localPos, ← Frame.frameEmbed_translate]
  congr 1
  funext m
  fin_cases m <;>
    simp [east_step, pt, columnBase, Tile.Geometry.Position.translate_apply]

/-! ## 2. Which sites sit at which named cell -/

/-- The backbone cell at lane `4 i` is the guard occupying the outward door of
hub `i`. -/
theorem sitePos_lane_eq_doorCell (L : Layout.Data) (i : ℕ) :
    sitePos L (.lane (4 * i)) = doorCell L i := by
  have hc : ((4 * i : ℕ) : ℤ) = columnBase i := by
    simp only [columnBase]
    push_cast
    ring
  rw [sitePos, localPos, doorCell, hc]

/-- The bump of logical bit `i` sits at the blocked reader door of hub `i`. -/
theorem sitePos_bump_eq_bumpCell (L : Layout.Data) (i : ℕ) :
    sitePos L (.bump i) = bumpCell L i := rfl

/-- A sentinel blocker sits at one micro-`z` door of the end-of-word hub. -/
theorem sitePos_blocker_eq_sentinelCell (L : Layout.Data) (s : Bool) :
    sitePos L (.blocker s) = sentinelCell L s := rfl

/-! ## 3. Intentional occupancy: the blockers, by name

These are the cells the launch layer deliberately fills. They are stated here,
separately, so that the vacancy theorems of section 4 are not quietly weakened to
accommodate them. -/

/-- **The outward door of every ordinary hub is occupied**, by the guard on the
backbone. -/
theorem occupied_doorCell (L : Layout.Data) {i : ℕ} (hi : i < L.width) :
    rawSeed L (doorCell L i) = some (roleTile (.seedGuard (bit L i))) := by
  have hv : (Site.lane (4 * i)).Valid L := by
    have := hi
    simp only [Site.Valid]
    omega
  have h4 : 4 * i / 4 = i := by omega
  have hm : (4 * i) % 4 = 0 := by omega
  rw [← sitePos_lane_eq_doorCell, rawSeed_sitePos hv, role_lane_guard L hm, h4]

/-- **One micro-`z` reader door of every ordinary hub is occupied**, by the bump
that names the digit. -/
theorem occupied_bumpCell (L : Layout.Data) {i : ℕ} (hi : i < L.width) :
    rawSeed L (bumpCell L i) = some (roleTile (.seedBump (bit L i))) :=
  rawSeed_sitePos (s := .bump i) hi

/-- **Both micro-`z` reader doors of the end-of-word hub are occupied**, by the
two sentinel blockers. This is the occupancy that distinguishes the sentinel
column from an ordinary bit. -/
theorem occupied_sentinelCell (L : Layout.Data) (s : Bool) :
    rawSeed L (sentinelCell L s) = some (roleTile (.seedBlocker s)) :=
  rawSeed_sitePos (s := .blocker s) trivial

/-! ## 4. Vacancy

Every criterion below is an instance of one fact: a cell is vacant unless it is
the local cell of a site of this layout. -/

/-- **The vacancy criterion.** -/
theorem vacant_frameEmbed {L : Layout.Data} {q : Tile.Geometry.Position 3}
    (h : ∀ s : Site, s.Valid L → localPos L s ≠ q) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L q) := by
  refine rawSeed_vacant ?_
  intro s hs hsq
  exact h s hs (Frame.frameEmbed_injective L hsq)

/-- **The seed occupies two planes only**: the hub plane and the plane one step
outward of it. -/
theorem localPos_plane (L : Layout.Data) (s : Site) :
    localPos L s 1 = 0 ∨ localPos L s 1 = 1 := by
  cases s <;> simp [localPos]

/-- **Everything strictly inward of the hub plane is vacant.** This single
criterion discharges every later row, the marker rail, the stem, the tip and the
centre at once. -/
theorem vacant_of_inwardDepth_pos {L : Layout.Data}
    {p : Tile.Geometry.Position 3} (h : 1 ≤ Layout.inwardDepth L.anchor p) :
    Configuration.Vacant (rawSeed L) p := by
  refine rawSeed_vacant ?_
  rintro s hs rfl
  rw [sitePos, Frame.inwardDepth_frameEmbed] at h
  rcases localPos_plane L s with h1 | h1 <;> rw [h1] at h <;> omega

/-- **Nothing in the hub plane at micro-height zero, east of the start tile, is
a seed cell.** The seed's only cells in that plane are the start tile, one lane
west of hub zero, and the bumps and blockers, which sit at nonzero
micro-height. -/
theorem vacant_hubPlane_zero (L : Layout.Data) {q : Tile.Geometry.Position 3}
    (h1 : q 1 = 0) (h2 : q 2 = 0) (h0 : 0 ≤ q 0) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L q) := by
  refine vacant_frameEmbed ?_
  intro s hs hq
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  have e2 := congrFun hq 2
  cases s with
  | start => simp only [localPos, Layout.pt_zero] at e0; omega
  | capWest => simp only [localPos, Layout.pt_one] at e1; omega
  | lane j => simp only [localPos, Layout.pt_one] at e1; omega
  | connector i => simp only [localPos, Layout.pt_one] at e1; omega
  | bump i =>
      simp only [localPos, Layout.pt_two] at e2
      exact Geometry.signOf_ne_zero (bit L i) (by omega)
  | turn s => simp only [localPos, Layout.pt_one] at e1; omega
  | elbow s => simp only [localPos, Layout.pt_one] at e1; omega
  | blocker s =>
      simp only [localPos, Layout.pt_two] at e2
      exact Geometry.signOf_ne_zero s (by omega)

/-- **The free branch height of a column is not a seed cell.** Inside the
four-lane window of column `i`, the only seed cell in the hub plane at nonzero
micro-height is that column's own bump, and the bump sits on the *other* side.
This is where the digit is used: a bump and the free branch of the same digit are
on opposite sides, so they can never be the same cell. -/
theorem vacant_free_branch (L : Layout.Data) {i : ℕ} (hi : i < L.width)
    {q : Tile.Geometry.Position 3} (h1 : q 1 = 0)
    (h2 : q 2 = -signOf (bit L i))
    (hx0 : columnBase i ≤ q 0) (hx1 : q 0 ≤ columnBase i + 3) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L q) := by
  simp only [columnBase] at hx0 hx1
  refine vacant_frameEmbed ?_
  intro s hs hq
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  have e2 := congrFun hq 2
  cases s with
  | start => simp only [localPos, Layout.pt_zero] at e0; omega
  | capWest => simp only [localPos, Layout.pt_one] at e1; omega
  | lane j => simp only [localPos, Layout.pt_one] at e1; omega
  | connector i' => simp only [localPos, Layout.pt_one] at e1; omega
  | bump i' =>
      simp only [Site.Valid] at hs
      simp only [localPos, Layout.pt_zero, Layout.pt_two, columnBase] at e0 e2
      have hii : i' = i := by omega
      subst hii
      exact Geometry.signOf_ne_zero (bit L i') (by omega)
  | turn s => simp only [localPos, Layout.pt_one] at e1; omega
  | elbow s => simp only [localPos, Layout.pt_one] at e1; omega
  | blocker s =>
      simp only [localPos, Layout.pt_zero, columnBase] at e0
      omega

/-- **Nothing at micro-height zero one plane outward of the hubs, at or east of
the sentinel lane, is a seed cell.** The backbone stops one lane short of the
sentinel, which is exactly what leaves the sentinel's outward door open. -/
theorem vacant_outward_plane (L : Layout.Data) {q : Tile.Geometry.Position 3}
    (h1 : q 1 = 1) (h2 : q 2 = 0) (h0 : columnBase L.width ≤ q 0) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L q) := by
  have hw := L.one_le_width
  simp only [columnBase] at h0
  refine vacant_frameEmbed ?_
  intro s hs hq
  have e0 := congrFun hq 0
  have e1 := congrFun hq 1
  have e2 := congrFun hq 2
  cases s with
  | start => simp only [localPos, Layout.pt_one] at e1; omega
  | capWest => simp only [localPos, Layout.pt_zero] at e0; omega
  | lane j =>
      simp only [Site.Valid] at hs
      simp only [localPos, Layout.pt_zero] at e0
      omega
  | connector i =>
      simp only [localPos, Layout.pt_two] at e2
      exact Geometry.signOf_ne_zero (bit L i) (by omega)
  | bump i => simp only [localPos, Layout.pt_one] at e1; omega
  | turn s =>
      simp only [localPos, Layout.pt_two] at e2
      exact Geometry.signOf_ne_zero s (by omega)
  | elbow s =>
      simp only [localPos, Layout.pt_two] at e2
      exact Geometry.signOf_ne_zero s (by omega)
  | blocker s => simp only [localPos, Layout.pt_one] at e1; omega

/-- **Every hub of row zero is vacant**, the end-of-word hub at `i = width`
included: the seed fills a hub's doors, never a hub. -/
theorem vacant_hubCell (L : Layout.Data) (i : ℕ) :
    Configuration.Vacant (rawSeed L) (hubCell L i) := by
  refine vacant_hubPlane_zero L rfl rfl ?_
  simp only [Layout.pt_zero, columnBase]
  omega

/-- **The free reader door of every ordinary hub is vacant.** The seed fills the
door the digit names and leaves the other one open, so exactly one micro-`z`
continuation survives. -/
theorem vacant_freeDoorCell (L : Layout.Data) {i : ℕ} (hi : i < L.width) :
    Configuration.Vacant (rawSeed L) (freeDoorCell L i) := by
  refine vacant_free_branch L hi rfl rfl ?_ ?_ <;>
    simp only [Layout.pt_zero] <;> omega

/-- **The outward door of the sentinel hub is vacant.** The two sentinel arms are
routed around it on purpose, and that vacancy is what selects the end-of-word
continuation. -/
theorem vacant_sentinel_doorCell (L : Layout.Data) :
    Configuration.Vacant (rawSeed L) (doorCell L L.width) :=
  vacant_outward_plane L rfl rfl (by simp only [Layout.pt_zero]; omega)

/-! ## 5. Vacancy of the whole row-zero plan

Two window arguments, no case analysis over the twenty-six phases: a column of
row zero lives in the planes `-2 … 0` and, in the hub plane, only at the arm
height or the free branch height of the digit it reads. -/

/-- **Every cell of every row-zero column is vacant in the seed.** The column
reads the digit the seed wrote, which is the hypothesis under which the free
branch of that column cannot collide with the seed's own bump. -/
theorem vacant_columnCell (L : Layout.Data) {i : ℕ} (hi : i < L.width)
    (bO : Bool) (k : Fin 26) :
    Configuration.Vacant (rawSeed L)
      (Frame.frameEmbed L (Incidence.columnCell i 0 (bit L i) bO k)) := by
  have hmem := Incidence.columnCell_mem i 0 (bit L i) bO k
  have hy := Geometry.columnPath_y_bounds i 0 (bit L i) bO hmem
  have hx := Geometry.columnPath_x_bounds i 0 (bit L i) bO hmem
  simp only [sweepPlane, Nat.cast_zero, mul_zero, zero_sub] at hy
  by_cases hplane : Incidence.columnCell i 0 (bit L i) bO k 1 = 0
  · have hz : Incidence.columnCell i 0 (bit L i) bO k 2 ∈
        Geometry.readerBand (signOf (bit L i)) :=
      Geometry.columnPath_reader_band i 0 (bit L i) bO hmem (by
        simp only [sweepPlane]; push_cast; omega)
    simp only [Geometry.readerBand, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · refine vacant_hubPlane_zero L hplane hz ?_
      have := hx.1
      simp only [columnBase] at this
      omega
    · exact vacant_free_branch L hi hplane hz hx.1 hx.2
  · refine vacant_of_inwardDepth_pos ?_
    rw [Frame.inwardDepth_frameEmbed]
    omega

/-! ## 6. Vacancy of the row-zero end-of-word plan -/

/-- **The plane window of a head offset.** Only two of the four planes the
end-of-word head visits are at or outward of the hub plane, and in both of them
the head sits at micro-height zero — outward of the hubs it never goes west of
the sentinel lane, and in the hub plane never west of the last ordinary exit. -/
theorem eowHeadOffsets_window {t : ℤ × ℤ × ℤ}
    (h : t ∈ EowRoute.eowHeadOffsets) :
    t.2.1 ≤ -1 ∨ (t.2.1 = 0 ∧ -1 ≤ t.1 ∧ t.2.2 = 0) ∨
      (t.2.1 = 1 ∧ 0 ≤ t.1 ∧ t.2.2 = 0) := by
  obtain ⟨a, b, c⟩ := t
  simp only [EowRoute.eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  show b ≤ -1 ∨ (b = 0 ∧ -1 ≤ a ∧ c = 0) ∨ (b = 1 ∧ 0 ≤ a ∧ c = 0)
  omega

/-- **The arrival block never leaves its own plane.** -/
theorem eowTailOffsets_window {t : ℤ × ℤ × ℤ}
    (h : t ∈ EowRoute.eowTailOffsets) : t.2.1 = -2 := by
  obtain ⟨a, b, c⟩ := t
  simp only [EowRoute.eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  show b = -2
  omega

/-- **Every cell of the row-zero end-of-word route is vacant in the seed.** The
route's only cells at or outward of the hub plane sit at micro-height zero at or
east of the last ordinary exit, so none of them is a seed cell — in particular
the sentinel hub and its outward door are free for the route to claim. -/
theorem vacant_eowRoute (L : Layout.Data) {p : Tile.Geometry.Position 3}
    (hp : p ∈ EowRoute.eowRoute L.width 0) :
    Configuration.Vacant (rawSeed L) (Frame.frameEmbed L p) := by
  have hw := L.one_le_width
  rw [EowRoute.eowRoute, List.mem_append, List.mem_append] at hp
  rcases hp with (hhead | hrail) | htail
  · obtain ⟨k, rfl⟩ := (EowContact.mem_eowHead_iff L.width 0 _).mp hhead
    have hmem : EowContact.headOffset k ∈ EowRoute.eowHeadOffsets := by
      rw [EowContact.headOffset_eq_getElem]
      exact List.getElem_mem _
    have hwin := eowHeadOffsets_window hmem
    rw [EowContact.headCell, Incidence.placeOffset]
    rcases hwin with hb | ⟨hb, ha, hc⟩ | ⟨hb, ha, hc⟩
    · refine vacant_of_inwardDepth_pos ?_
      rw [Frame.inwardDepth_frameEmbed]
      simp only [Layout.pt_one, sweepPlane]
      omega
    · refine vacant_hubPlane_zero L ?_ ?_ ?_
      · simp only [Layout.pt_one, sweepPlane]; omega
      · simp only [Layout.pt_two]; omega
      · simp only [Layout.pt_zero, columnBase]; omega
    · refine vacant_outward_plane L ?_ ?_ ?_
      · simp only [Layout.pt_one, sweepPlane]; omega
      · simp only [Layout.pt_two]; omega
      · simp only [Layout.pt_zero, columnBase]; omega
  · refine vacant_of_inwardDepth_pos ?_
    rw [Frame.inwardDepth_frameEmbed, (EowRoute.rail_plane _ _ _ hrail).1]
    simp only [sweepPlane]
    omega
  · obtain ⟨k, rfl⟩ := (EowContact.mem_eowTailBlock_iff 0 _).mp htail
    have hmem : EowContact.tailOffset k ∈ EowRoute.eowTailOffsets := by
      rw [EowContact.tailOffset_eq_getElem]
      exact List.getElem_mem _
    have hb := eowTailOffsets_window hmem
    refine vacant_of_inwardDepth_pos ?_
    rw [EowContact.tailCell, Incidence.placeOffset, Frame.inwardDepth_frameEmbed]
    simp only [Layout.pt_one, sweepPlane]
    omega

end Seed
end CounterProbe
end Gadgets
end Tile
