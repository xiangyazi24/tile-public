/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Layout
public import Tile.Geometry.Grid

@[expose] public section


/-!
# Generated coordinates of one counter column, and the micro-z band rule

This module fixes the lattice coordinates of the parametric counter probe. It
defines no tile and no glue, and proves no dynamic fact: everything here is
`Position 3` arithmetic.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3
(paper p. 29) delegates the counter to references [17,18] and supplies no
coordinate table, so these coordinates are reconstructed and certified rather
than transcribed. No paper erratum is claimed.

## The geometry, stated once

All decrement sweeps run in `+x` and scan logical bit `0` (the least
significant bit) first. Between two decrement sweeps sits a **non-arithmetic
return rail** that restores the direction and carries no state; that is why a
sweep never mirrors the arithmetic scan, and why one logical counter row
consumes two inward planes.

* logical bit `i` has **arm lane** `columnBase i = 4 * i`;
* decrement sweep `r` occupies **plane** `sweepPlane r = -2 * r` in `y`;
* the plane below it, `sweepPlane r - 1`, is the sweep's **rail plane**: the
  only place where a sweep's `z` may cross between the zero level and the
  nonzero sign band. (A sweep *does* change `z` inside the shared plane — see
  the band rule below — but never across `z = 0` there.) The end-of-row return
  rail is *intended* to run there too, but this module generates **no**
  return-rail, EOW, LSB-turn, marker, zero-anchor or stem coordinates; only the
  reader/writer column is generated here;
* the plane below that, `sweepPlane r - 2 = sweepPlane (r+1)`, is the sweep's
  **bump plane**, which is the *next* sweep's arm plane.

A written bit is recorded as the **bit bump**, a single occupied cell one `z`
step from the future arm, on the side given by the bit. It is observed by
occupancy only. The bit bump is **not** the paper's probe-marker rail; those
are separate structures with separate names, and the marker rail is generated
elsewhere.

## Three doors at a hub, and why the guard exists

A bump alone does not tell a later hub whether it sits at an ordinary bit or at
the end of the word. The hub at `(x, y, 0)` therefore has **three** control
doors: its two `±z` bit doors and one **EOW door** on its outward `+y` face.

* at an ordinary bit, one `z` door is blocked by the bump and the EOW door is
  blocked by the **guard**, so the opposite `z` door is the unique probe;
* at end of word both `z` doors are blocked by the copied delimiter and the EOW
  door is left vacant.

Either way exactly **two** neighbours are occupied, never three: an ordinary
hub has a bump and a guard, an EOW hub has two delimiter blockers and a vacant
guard cell. No third blocker exists.

So every ordinary written bit needs a guard as well as a bump, and the guard
must be placed **serially inside the writer route** — an asynchronous leaf
beside the bump would race the column continuation at temperature one. That is
what the four cells at phases 14–17 do: they rise from the bump into the rail
plane, place the guard at `(x, y - 1, 0)` on the hub's outward side, and rejoin
the outward leg. The guard's face toward the hub is blank; occupancy is the
only channel.

Adopting the guard detour raised the column from twenty-two phases to
twenty-six. No `Fin 22` interface is retained anywhere, and every length and
ledger statement below is stated at twenty-six.

## The micro-z band rule

Two consecutive sweeps share the plane `sweepPlane (r+1)`: sweep `r` writes its
bumps there, and sweep `r+1` reads and works there. The rule that keeps them
apart is a **sign band**, and it is what makes disjointness independent of the
data:

> in a shared plane the **writing** sweep occupies only `{σ, 2σ, 3σ}`, where
> `σ = ±1` is the sign of the bit it wrote, and the **reading** sweep occupies
> only `{0, -σ}`.

Since `{σ, 2σ, 3σ} ∩ {0, -σ} = ∅` for `σ = ±1`, no choice of bits can make the
two sweeps collide *in that plane, in the same column*.
`writerBand_disjoint_readerBand` is that statement, and
`columnPath_writer_band` / `columnPath_reader_band` are the two halves that
place each sweep's cells inside its band. Global equality and L1-incidence
classification across arbitrary columns and rows is section 6.

Two route decisions are forced by the rule and are worth naming, because a
route that violates either reintroduces a data-dependent collision:

1. inside the shared plane a sweep changes `z` freely, but **only within the
   nonzero band** `{σ, 2σ, 3σ}` — phases `11 → 12 → 13` run `3σ → 2σ → σ` and
   phase `18 → 19` runs `σ → 2σ`, all at `y - 2`. What the sweep never does
   there is cross to `z = 0` or to `-σ`; the **rail plane** is the only place
   that connects the band to the zero level. That is what keeps the writing
   sweep out of the reading sweep's `{0, -σ}` band, and it is exactly what
   `columnPath_writer_band` proves — so the corrected invariant is a theorem
   here, not a design comment;
2. the excursion travels **inward at `3σ`** and **outward at `2σ`**, dropping to
   the bump at `σ` through `2σ`, so the two legs are separated by `z` rather
   than by lane, and no cell of the sweep sits at `z = 0` anywhere in the
   shared plane — in particular not at an arm lane.

With those, the reader/writer column occupies four `x` lanes. **The pitch is
not frozen**: the seed comb, EOW copy, return rail, LSB turn, marker rail, zero
anchor and stem have not yet been embedded in this coordinate system, and a
minimum pitch can only be proved once they have been.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Geometry

open Tile.Gadgets.CounterProbe.Layout (pt)

/-! ## 1. One-step adjacency between written points -/

/-- A single `x` step, in either direction, is a grid edge. -/
theorem adjacent_x {a b c a' : ℤ} (h : a' = a + 1 ∨ a' = a - 1) :
    Tile.Geometry.Adjacent (pt a b c) (pt a' b c) := by
  rcases h with rfl | rfl
  · refine ⟨⟨0, .positive⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega
  · refine ⟨⟨0, .negative⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega

/-- A single `y` step, in either direction, is a grid edge. -/
theorem adjacent_y {a b c b' : ℤ} (h : b' = b + 1 ∨ b' = b - 1) :
    Tile.Geometry.Adjacent (pt a b c) (pt a b' c) := by
  rcases h with rfl | rfl
  · refine ⟨⟨1, .positive⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega
  · refine ⟨⟨1, .negative⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega

/-- A single `z` step, in either direction, is a grid edge. -/
theorem adjacent_z {a b c c' : ℤ} (h : c' = c + 1 ∨ c' = c - 1) :
    Tile.Geometry.Adjacent (pt a b c) (pt a b c') := by
  rcases h with rfl | rfl
  · refine ⟨⟨2, .positive⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega
  · refine ⟨⟨2, .negative⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [pt, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]
    all_goals omega

/-! ## 2. Lanes, planes, and the sign of a written bit -/

/-- The arm lane of logical bit `i`. The reader/writer column uses four lanes:
`4i` and `4i+1` carry the read and the rejoin, `4i+2` the descent and `4i+3`
the ascent. This spacing is provisional — it is not proved minimal, and the
seed, EOW, return and marker collars are not yet embedded in this system. -/
def columnBase (i : ℕ) : ℤ := 4 * (i : ℤ)

/-- The `y` plane of decrement sweep `r`. One logical counter row consumes two
planes: the sweep plane and the return-rail plane below it. -/
def sweepPlane (r : ℕ) : ℤ := -2 * (r : ℤ)

/-- The sweep plane of `r + 1` is two inward steps below that of `r`. -/
theorem sweepPlane_succ (r : ℕ) : sweepPlane (r + 1) = sweepPlane r - 2 := by
  simp only [sweepPlane]
  push_cast
  ring

/-- Distinct columns have distinct arm lanes, four apart. -/
theorem columnBase_injective {i j : ℕ} (h : columnBase i = columnBase j) :
    i = j := by
  simp only [columnBase] at h
  omega

/-- The micro-z sign carried by a written bit: `+1` for a one, `-1` for a
zero. This is the only place a Boolean digit becomes a lattice offset. -/
def signOf (b : Bool) : ℤ := if b then 1 else -1

/-- A written one sits one micro-layer above the arm that reads it. -/
@[simp] theorem signOf_true : signOf true = 1 := rfl
/-- A written zero sits one micro-layer below the arm that reads it. -/
@[simp] theorem signOf_false : signOf false = -1 := rfl

/-- A bit sign is a unit. -/
theorem signOf_sq (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> decide

/-- A bit sign is never zero, so a bump is never at the height of an arm. -/
theorem signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by
  cases b <;> decide

/-! ## 3. The two micro-z bands of a shared plane -/

/-- The band a **writing** sweep is allowed to occupy in the plane below it:
the positive multiples `{σ, 2σ, 3σ}` of its own written sign. -/
def writerBand (σ : ℤ) : Set ℤ := {σ, 2 * σ, 3 * σ}

/-- The band a **reading** sweep is allowed to occupy in its own plane at the
lanes of a bump: the arm height `0` and the free branch `-σ`. -/
def readerBand (σ : ℤ) : Set ℤ := {0, -σ}

/-- **The band rule.** For a unit sign the writer band and the reader band are
disjoint, so two consecutive sweeps sharing a plane cannot collide whatever the
bits are. This is the structural fact that replaces a data-dependent
case analysis over row contents. -/
theorem writerBand_disjoint_readerBand (b : Bool) :
    ∀ z, z ∈ writerBand (signOf b) → z ∉ readerBand (signOf b) := by
  intro z hz hz'
  cases b <;>
    · simp only [signOf_true, signOf_false, writerBand, readerBand,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
      omega

/-! ## 4. The generated cells of one column

`sIn` is the sign of the bump this column reads, which lies in the sweep's own
plane; `sOut` is the sign of the bump this column writes, which lies two planes
inward. Both are Booleans here — the bits themselves — and become lattice
offsets only through `signOf`. -/

variable (i r : ℕ) (bIn bOut : Bool)

/-- The arm cell: the reader tip of logical bit `i`, at micro-height `0`. -/
def armCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r) 0

/-- The bump this column reads: the bit written by the previous sweep, one `z`
step from the arm on the side given by that bit. -/
def readBumpCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r) (signOf bIn)

/-- The free branch cell the probe occupies, opposite the bump it read. Its
occupancy is what records the bit that was read. -/
def probeCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r) (-signOf bIn)

/-- The bump this column writes, in the next sweep's arm plane. It is observed
by occupancy only and is a separate structure from the probe-marker rail. -/
def writeBumpCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r - 2) (signOf bOut)

/-- The future arm that will read this column's written bump: the cell the
bump must stay adjacent to, and which must remain vacant until that sweep
arrives. -/
def nextArmCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r - 2) 0

/-- **The written bump is one `z` step from the arm that will read it.** This
is the adjacency the two-branch read depends on. -/
theorem adjacent_nextArm_writeBump :
    Tile.Geometry.Adjacent (nextArmCell i r) (writeBumpCell i r bOut) := by
  refine adjacent_z ?_
  cases bOut
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

/-- **The probe branch is one `z` step from the arm, on the opposite side from
the bump.** Together with `adjacent_nextArm_writeBump` this is the whole
geometric content of the two-branch read: one arm, two `z` neighbours, exactly
one of them already occupied. -/
theorem adjacent_arm_probe :
    Tile.Geometry.Adjacent (armCell i r) (probeCell i r bIn) := by
  refine adjacent_z ?_
  cases bIn
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- The arm is also adjacent to the bump it reads. -/
theorem adjacent_arm_readBump :
    Tile.Geometry.Adjacent (armCell i r) (readBumpCell i r bIn) := by
  refine adjacent_z ?_
  cases bIn
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

/-- **The read is a genuine two-way branch**: the bump and the probe cell are
different cells, so the arm really has one occupied and one free `z`
neighbour. -/
theorem readBump_ne_probe : readBumpCell i r bIn ≠ probeCell i r bIn := by
  intro h
  have := congrFun h 2
  simp only [readBumpCell, probeCell, Layout.pt_two] at this
  cases bIn <;> simp only [signOf_true, signOf_false] at this <;> omega

/-- **The arm is neither of its two branch cells.** -/
theorem armCell_ne_branches :
    armCell i r ≠ readBumpCell i r bIn ∧ armCell i r ≠ probeCell i r bIn := by
  constructor <;> intro h <;> have := congrFun h 2 <;>
    simp only [armCell, readBumpCell, probeCell, Layout.pt_two] at this <;>
    cases bIn <;> simp only [signOf_true, signOf_false] at this <;> omega

/-- **The EOW-door guard** of logical bit `i` in sweep `r`: the cell on the
outward `+y` side of the hub that will read this column's bit. Its presence is
what tells that later hub it is at an ordinary bit rather than at end of word;
at end of word this cell is left vacant.

It is placed serially inside the writer route, at phase `15`, not as an
asynchronous leaf. -/
def guardCell : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r - 1) 0

/-- **The guard is one outward step from the hub it guards.** With
`adjacent_nextArm_writeBump` this gives the hub its three control doors: two
`±z` bit doors and the `+y` EOW door.

Three doors does **not** mean three occupied neighbours. An ordinary hub has
exactly two occupants — one `z` bump and the `+y` guard — leaving the opposite
`z` door as the unique probe. An EOW hub has exactly two as well — both `z`
doors blocked by the copied delimiter — and its guard cell is **vacant**, which
is what selects the end-of-word continuation. There is no third blocker, and
`Gnext` is never occupied. -/
theorem adjacent_nextArm_guard :
    Tile.Geometry.Adjacent (nextArmCell i r) (guardCell i r) := by
  refine adjacent_y (Or.inl ?_)
  omega

/-- The guard is not the hub: the EOW door is a genuine third cell. -/
theorem guardCell_ne_nextArm : guardCell i r ≠ nextArmCell i r := by
  intro h
  have := congrFun h 1
  simp only [guardCell, nextArmCell, Layout.pt_one] at this
  omega

/-- The guard is not the bit bump: the EOW door and the bit doors are distinct
cells, so one occupancy cannot stand in for the other. -/
theorem guardCell_ne_writeBump : guardCell i r ≠ writeBumpCell i r bOut := by
  intro h
  have h1 := congrFun h 1
  simp only [guardCell, writeBumpCell, Layout.pt_one] at h1
  omega

/-- **The written bump is never at the height of the arm that reads it**, so a
bump can only ever block that arm's branch, never occupy the arm itself. -/
theorem writeBump_ne_nextArm : writeBumpCell i r bOut ≠ nextArmCell i r := by
  intro h
  have := congrFun h 2
  simp only [writeBumpCell, nextArmCell, Layout.pt_two] at this
  exact signOf_ne_zero bOut this

/-! ## 5. The ordered cells of one column

The list is the canonical order in which this column's cells are placed. Its
shape is uniform in `i`, `r` and both bits; only the micro-heights move, and
they move inside the bands of section 3. -/

/-- The ordered lattice cells of one decrement column: read, rejoin, descend
through the rail plane, travel inward at `3σ`, drop to the bump at `σ`, leave
at `σ`, travel outward at `2σ`, and ascend through the rail plane back to the
sweep plane. -/
def columnPath : List (Tile.Geometry.Position 3) :=
  let x := columnBase i
  let y := sweepPlane r
  let sI := signOf bIn
  let s := signOf bOut
  [ pt x y 0,                    -- arm
    pt x y (-sI),                -- probe: the free branch
    pt (x + 1) y (-sI),          -- lane
    pt (x + 1) y 0,              -- rejoin (branch-specific tile)
    pt (x + 2) y 0,              -- descent start
    pt (x + 2) (y - 1) 0,        -- rail plane: the only z = 0 <-> band cross
    pt (x + 2) (y - 1) s,
    pt (x + 2) (y - 1) (2 * s),
    pt (x + 2) (y - 1) (3 * s),
    pt (x + 2) (y - 2) (3 * s),  -- inward leg at 3σ
    pt (x + 1) (y - 2) (3 * s),
    pt x (y - 2) (3 * s),
    pt x (y - 2) (2 * s),        -- drop
    pt x (y - 2) s,              -- 13: THE WRITTEN BIT BUMP
    pt x (y - 1) s,              -- 14: rise into the rail plane
    pt x (y - 1) 0,              -- 15: THE EOW-DOOR GUARD
    pt (x + 1) (y - 1) 0,        -- 16: leave the guard
    pt (x + 1) (y - 1) s,        -- 17
    pt (x + 1) (y - 2) s,        -- 18: rejoin the outward leg
    pt (x + 1) (y - 2) (2 * s),
    pt (x + 2) (y - 2) (2 * s),  -- outward leg at 2σ
    pt (x + 3) (y - 2) (2 * s),
    pt (x + 3) (y - 1) (2 * s),  -- rail plane again
    pt (x + 3) (y - 1) s,
    pt (x + 3) (y - 1) 0,
    pt (x + 3) y 0 ]             -- back in the sweep plane

/-- A column contributes exactly twenty-six cells, whatever the bits are. This
constant cell count per logical bit is the arithmetic-independent input to the
physical `O(width)` row-width statement, which is proved once a generated row
exists. The count rose from twenty-two when the EOW-door guard detour was
adopted; no `Fin 22` interface survives. -/
@[simp] theorem length_columnPath : (columnPath i r bIn bOut).length = 26 := by
  simp [columnPath]

/-- **Consecutive cells of a column are grid-adjacent.** The route is a genuine
one-tile-wide path: every step is a single signed unit step, including the two
crossings of the rail plane. -/
theorem columnPath_isChain :
    List.IsChain Tile.Geometry.Adjacent (columnPath i r bIn bOut) := by
  cases bIn <;> cases bOut <;>
    simp only [columnPath, signOf_true, signOf_false]
  all_goals repeat' apply List.IsChain.cons_cons
  all_goals first
    | exact List.IsChain.singleton _
    | exact adjacent_x (by omega)
    | exact adjacent_y (by omega)
    | exact adjacent_z (by omega)

/-- **The reading half of the band rule.** Every cell this column occupies in
its own sweep plane sits at the arm height `0` or at the free branch height
`-σ` of the bump it read. It never enters the band of the sweep above it. -/
theorem columnPath_reader_band {p : Tile.Geometry.Position 3}
    (hmem : p ∈ columnPath i r bIn bOut) (hplane : p 1 = sweepPlane r) :
    p 2 ∈ readerBand (signOf bIn) := by
  cases bIn <;> cases bOut <;>
    simp only [columnPath, signOf_true, signOf_false, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
  all_goals rcases hmem with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Layout.pt_one, Layout.pt_two] at hplane ⊢
  all_goals simp only [readerBand, signOf_true, signOf_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, neg_neg, true_or, or_true]
  all_goals omega

/-- **The writing half of the band rule.** Every cell this column occupies in
the plane below — the plane the *next* sweep will read and work in — sits in
the band `{σ, 2σ, 3σ}` of the bit this column wrote. Combined with
`columnPath_reader_band` for the next sweep and
`writerBand_disjoint_readerBand`, this is what makes the two sweeps disjoint
whatever the bits are. -/
theorem columnPath_writer_band {p : Tile.Geometry.Position 3}
    (hmem : p ∈ columnPath i r bIn bOut) (hplane : p 1 = sweepPlane r - 2) :
    p 2 ∈ writerBand (signOf bOut) := by
  cases bIn <;> cases bOut <;>
    simp only [columnPath, signOf_true, signOf_false, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
  all_goals rcases hmem with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Layout.pt_one, Layout.pt_two] at hplane ⊢
  all_goals simp only [writerBand, signOf_true, signOf_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, neg_neg, true_or, or_true]
  all_goals omega

/-- **The two sweeps sharing a plane cannot collide.** Instantiating the band
rule: a cell of sweep `r`'s column and a cell of sweep `r+1`'s column that both
lie in the shared plane are different cells, whatever the bits are. -/
theorem columnPath_shared_plane_disjoint {p q : Tile.Geometry.Position 3}
    {bMid bNext : Bool}
    (hp : p ∈ columnPath i r bIn bMid) (hpPlane : p 1 = sweepPlane r - 2)
    (hq : q ∈ columnPath i (r + 1) bMid bNext)
    (hqPlane : q 1 = sweepPlane (r + 1)) : p ≠ q := by
  intro heq
  have hpz : p 2 ∈ writerBand (signOf bMid) := columnPath_writer_band _ _ _ _ hp hpPlane
  have hqz : q 2 ∈ readerBand (signOf bMid) := columnPath_reader_band _ _ _ _ hq hqPlane
  rw [heq] at hpz
  exact writerBand_disjoint_readerBand bMid (q 2) hpz hqz

/-- The written bump is the fourteenth cell of the column, so the plan's bump
positions can be read off the path without a separate table. -/
theorem columnPath_bump :
    (columnPath i r bIn bOut)[13]'(by simp) = writeBumpCell i r bOut := by
  cases bIn <;> cases bOut <;> rfl

/-- The arm is the first cell of the column. -/
theorem columnPath_head :
    (columnPath i r bIn bOut)[0]'(by simp) = armCell i r := by
  cases bIn <;> cases bOut <;> rfl

/-- The guard sits at phase `15` of the column, immediately after the bump at
phase `13` and the rail-plane rise at phase `14`. -/
theorem columnPath_guard :
    (columnPath i r bIn bOut)[15]'(by simp) = guardCell i r := by
  cases bIn <;> cases bOut <;> rfl

/-- The probe branch is the second cell of the column. -/
theorem columnPath_probe :
    (columnPath i r bIn bOut)[1]'(by simp) = probeCell i r bIn := by
  cases bIn <;> cases bOut <;> rfl


/-! ## 6. Global classification: separated columns and separated rows

Sections 4 and 5 are **local**: they describe one column and, in
`columnPath_shared_plane_disjoint`, one column of two consecutive rows. This
section begins the global obligation by bounding the whole column inside a
`4 x 3` window of lanes and planes, from which columns and rows that are far
enough apart are disjoint *and* non-adjacent with no case analysis at all.

What is **not** yet here, and is the remaining §C work: the adjacent-column and
consecutive-row incidence cases, the generated row and plan with global `Nodup`
and a length bound, and the EOW, return, LSB-turn, marker, zero-anchor and stem
coordinate families. The controller's finite incidence ledger is the regression
target for the first of those. For the adopted twenty-six-phase column this
development reproduces it independently:

* within a column, nonconsecutive `L1` contacts are exactly
  `0-3, 0-15, 3-16, 4-25, 5-16, 5-24, 6-17, 6-23, 7-20, 7-22, 9-20, 10-19,
  12-19, 13-18, 14-17`, plus `1-14` and `2-17` exactly when the input sign
  differs from the output sign;
* across adjacent columns, `25-0` is the intended handoff, `24-15` is
  unconditional, and `21-12`, `23-14` occur exactly when the output signs
  agree;
* across consecutive rows, under the semantic handoff
  `nextInput = previousOutput`, the always-present contacts are
  `5-4, 13-0, 15-0, 16-3, 18-3, 24-25`, with `9-8, 13-14, 18-17, 20-7, 21-22`
  exactly when the next row's output sign equals the shared input sign;
* diagonal column displacement `±1` gives neither equality nor `L1` contact.

The two semantic contacts the construction needs are `13-0` (the bump blocks
one `z` door) and `15-0` (the guard blocks the EOW door), both unconditional.
Their face rule is **asymmetric**: only the pre-existing bump/guard face toward
the later hub is blank and sterile, while that hub's selector door — each `±z`
probe door and the `+y` EOW door — carries a positive output, since that glue
is what grows the continuation through whichever door is vacant. A blocked
target is removed by *occupancy*, not by a mismatch on both sides. The former
direct edge `13-18` is a different case: it is now nonconsecutive and must be
nonbinding, otherwise the guard detour could be skipped at temperature one.

Dropping the row-word handoff produces genuine coordinate collisions at phase
pairs `13-1` and `18-2`, so the global equality proof must consume that handoff
rather than quantify over independent signs. This ledger is script evidence
here, not yet a theorem.
-/

/-- Two written points are equal exactly when all three coordinates agree. -/
theorem pt_eq_iff {a b c a' b' c' : ℤ} :
    pt a b c = pt a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A signed unit step moves any single coordinate by at most one. -/
theorem step_bounds (e : Tile.Geometry.Direction 3) (k : Fin 3) :
    -1 ≤ e.step k ∧ e.step k ≤ 1 := by
  rcases e with ⟨axis, sign⟩
  by_cases h : k = axis
  · subst h
    cases sign <;>
      simp [Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient]
  · simp [Tile.Geometry.Direction.step, h]

/-- **A coordinate gap of two rules out adjacency.** The reusable
non-incidence criterion: no grid edge can bridge two cells that already differ
by two in a single coordinate. -/
theorem not_adjacent_of_gap {p q : Tile.Geometry.Position 3} (k : Fin 3)
    (h : 2 ≤ p k - q k ∨ 2 ≤ q k - p k) :
    ¬ Tile.Geometry.Adjacent p q := by
  rintro ⟨e, rfl⟩
  have hb := step_bounds e k
  simp only [Tile.Geometry.Position.translate_apply] at h
  omega

/-- **Every cell of a column lies in its own four-lane window.** -/
theorem columnPath_x_bounds {p : Tile.Geometry.Position 3}
    (hmem : p ∈ columnPath i r bIn bOut) :
    columnBase i ≤ p 0 ∧ p 0 ≤ columnBase i + 3 := by
  cases bIn <;> cases bOut <;>
    simp only [columnPath, signOf_true, signOf_false, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
  all_goals rcases hmem with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Layout.pt_zero]
  all_goals omega

/-- **Every cell of a column lies in its own three-plane window**: the sweep
plane, the rail plane below it, and the bump plane below that. -/
theorem columnPath_y_bounds {p : Tile.Geometry.Position 3}
    (hmem : p ∈ columnPath i r bIn bOut) :
    sweepPlane r - 2 ≤ p 1 ∧ p 1 ≤ sweepPlane r := by
  cases bIn <;> cases bOut <;>
    simp only [columnPath, signOf_true, signOf_false, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
  all_goals rcases hmem with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Layout.pt_one]
  all_goals omega

/-- **Columns two or more apart are disjoint.** No case analysis over bits:
the two four-lane windows are separated in `x`. -/
theorem columnPath_disjoint_of_column_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : i + 2 ≤ j) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ columnPath i r bI bO) (hq : q ∈ columnPath j s bI' bO') :
    p ≠ q := by
  have h1 := columnPath_x_bounds i r bI bO hp
  have h2 := columnPath_x_bounds j s bI' bO' hq
  simp only [columnBase] at h1 h2
  intro heq
  rw [heq] at h1
  omega

/-- **Columns two or more apart are not even adjacent**, so no tile face of one
ever points into the other. -/
theorem columnPath_not_adjacent_of_column_gap {i j r s : ℕ}
    {bI bO bI' bO' : Bool} (hgap : i + 2 ≤ j)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ columnPath i r bI bO) (hq : q ∈ columnPath j s bI' bO') :
    ¬ Tile.Geometry.Adjacent p q := by
  have h1 := columnPath_x_bounds i r bI bO hp
  have h2 := columnPath_x_bounds j s bI' bO' hq
  simp only [columnBase] at h1 h2
  refine not_adjacent_of_gap 0 (Or.inr ?_)
  omega

/-- **Rows two or more apart are disjoint.** The three-plane windows are
separated in `y`; consecutive rows genuinely share one plane, and that shared
plane is exactly what the band rule of section 3 handles. -/
theorem columnPath_disjoint_of_row_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : r + 2 ≤ s) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ columnPath i r bI bO) (hq : q ∈ columnPath j s bI' bO') :
    p ≠ q := by
  have h1 := columnPath_y_bounds i r bI bO hp
  have h2 := columnPath_y_bounds j s bI' bO' hq
  simp only [sweepPlane] at h1 h2
  intro heq
  rw [heq] at h1
  omega

/-- **Rows two or more apart are not even adjacent.** -/
theorem columnPath_not_adjacent_of_row_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : r + 2 ≤ s) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ columnPath i r bI bO) (hq : q ∈ columnPath j s bI' bO') :
    ¬ Tile.Geometry.Adjacent p q := by
  have h1 := columnPath_y_bounds i r bI bO hp
  have h2 := columnPath_y_bounds j s bI' bO' hq
  simp only [sweepPlane] at h1 h2
  refine not_adjacent_of_gap 1 (Or.inl ?_)
  omega

end Geometry
end CounterProbe
end Gadgets
end Tile
