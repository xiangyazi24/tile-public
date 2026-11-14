/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Word

@[expose] public section


/-!
# The sites of the launch layer: coordinates, roles, and the parent tree

This module fixes the finite set of cells the counter probe's seed occupies, in
the local counter frame, together with the role each of them carries. It defines
no assembly and proves no dynamic fact: everything here is `Position 3`
arithmetic and constant wiring-table lookup.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 and
its delegated references supply no seed table and no coordinates, so the launch
layer is reconstructed and certified here. No paper erratum is claimed.

## The picture

Row zero's hubs sit at `(4 i, 0, 0)` for `i < width`, and the end-of-word hub at
`(4 width, 0, 0)`. Each hub has three control neighbours: the two micro-`z` cells
beside it and the outward cell above it. The seed is exactly what a *virtual row
minus one* would have written into those neighbours:

```text
             y = 1   • — • — • — • — • — • — • — • — •  backbone (capped)
                     |       (guards at x = 4i)      ⋮
             y = 1   ·       ○ connector at z = ±1   ○ ○  sentinel turns
             y = 0   ·       ● bump at z = ±1        ● ●  sentinel blockers
```

* the **backbone** runs at `y = 1, z = 0` from `x = -1` to `x = 4 width - 1`;
  its cell at `x = 4 i` is the **guard** of hub `i`, so every ordinary hub finds
  its outward door occupied;
* a **connector** leaves each guard on the micro side the digit names, and drops
  a **bump** into exactly one of that hub's two reader doors — so exactly one
  reader door stays vacant, and which one is the digit;
* at the sentinel lane `4 width` **both** reader doors are filled, by two
  blockers reached through turns and elbows that deliberately go *around* the
  cell `(4 width, 1, 0)`; that cell — the sentinel hub's end-of-word door —
  stays vacant, and its vacancy is what selects the end-of-word continuation;
* the **start tile** at `(-1, 0, 0)` is the only cell of the seed with a
  positive face pointing into vacuum, and that face carries the fixed initial
  borrow into hub zero.

## Why a parent tree

Every seed cell except the start tile has exactly one declared seam toward one
other seed cell, its **parent**, and the seed's positive faces are exactly the
parent seams read from either end. Three obligations then collapse into one
structure:

* **connectivity** — iterate `parentOf` to reach the start tile;
* **stability** — a cut with both shores occupied must separate some cell from
  its parent, and that seam is a positive bond of weight one;
* **launch discipline** — every positive face of the seed points at another
  *occupied* seed cell, with the single advertised exception. That is
  `port_positive_occupied`, and it is what makes the initial candidate set
  exactly one pair rather than merely nonempty.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.Gadgets.CounterProbe.Inventory
open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry (columnBase sweepPlane signOf)

/-! ## 1. The site index -/

/-- **A site of the launch layer**: a name for one cell the seed occupies.
Indices are logical (a lane number, a bit position, a micro side), never
coordinates, and the constructor set is fixed once and for all. -/
inductive Site where
  /-- The start tile, one lane west of hub zero, in the hub plane. -/
  | start
  /-- The western cap of the backbone. -/
  | capWest
  /-- Backbone cell at local lane `j`, for `j < 4 * width`. -/
  | lane (j : ℕ)
  /-- The connector carrying the digit of logical bit `i` off the backbone. -/
  | connector (i : ℕ)
  /-- The bump occupying one reader door of hub `i`. -/
  | bump (i : ℕ)
  /-- One of the two sentinel turns, on micro side `s`. -/
  | turn (s : Bool)
  /-- One of the two sentinel elbows, on micro side `s`. -/
  | elbow (s : Bool)
  /-- One of the two sentinel blockers, on micro side `s`. -/
  | blocker (s : Bool)
  deriving DecidableEq

namespace Site

/-- **Which sites a layout actually has.** The backbone has `4 * width` lanes
and there is one connector and one bump per logical bit; the start tile, the
western cap and the four sentinel cells exist for every layout. -/
def Valid (L : Layout.Data) : Site → Prop
  | .start => True
  | .capWest => True
  | .lane j => j < 4 * L.width
  | .connector i => i < L.width
  | .bump i => i < L.width
  | .turn _ => True
  | .elbow _ => True
  | .blocker _ => True

end Site

/-- **The local coordinates of a site**, in the counter's own frame, before
`Frame.frameEmbed`. The backbone and the outward arms live in the plane `y = 1`;
the start tile, the bit bumps and the sentinel blockers live in the hub plane
`y = 0`, which is where row zero will read them. -/
def localPos (L : Layout.Data) : Site → Tile.Geometry.Position 3
  | .start => pt (-1) 0 0
  | .capWest => pt (-1) 1 0
  | .lane j => pt (j : ℤ) 1 0
  | .connector i => pt (columnBase i) 1 (signOf (bit L i))
  | .bump i => pt (columnBase i) 0 (signOf (bit L i))
  | .turn s => pt (columnBase L.width - 1) 1 (signOf s)
  | .elbow s => pt (columnBase L.width) 1 (signOf s)
  | .blocker s => pt (columnBase L.width) 0 (signOf s)

/-- **The role a site carries.** The only case analysis is on the backbone: its
cell at a multiple of four is the guard of the corresponding hub, its last cell
is the eastern cap, and every other cell is ordinary fill. -/
def role (L : Layout.Data) : Site → Role
  | .start => .seedStart
  | .capWest => .seedCapWest
  | .lane j =>
      if j % 4 = 0 then .seedGuard (bit L (j / 4))
      else if j + 1 = 4 * L.width then .seedCapEast else .seedFill
  | .connector i => .seedConnector (bit L i)
  | .bump i => .seedBump (bit L i)
  | .turn s => .seedTurn s
  | .elbow s => .seedElbow s
  | .blocker s => .seedBlocker s

/-! ## 2. The parent tree -/

/-- **The parent of a site**: the one neighbour toward which it carries its
declared seam. The start tile is the root and is its own junk value; every
statement about the tree assumes `s ≠ .start`. -/
def parentOf (L : Layout.Data) : Site → Site
  | .start => .start
  | .capWest => .start
  | .lane 0 => .capWest
  | .lane (j + 1) => .lane j
  | .connector i => .lane (4 * i)
  | .bump i => .connector i
  | .turn _ => .lane (4 * L.width - 1)
  | .elbow s => .turn s
  | .blocker s => .elbow s

/-- **The face along which a site meets its parent.** -/
def parentDir (L : Layout.Data) : Site → Tile.Geometry.Direction 3
  | .start => east
  | .capWest => inw
  | .lane _ => west
  | .connector i => (bumpSide (bit L i)).opposite
  | .bump _ => outw
  | .turn s => (bumpSide s).opposite
  | .elbow _ => west
  | .blocker _ => outw

/-- **The glue on the seam between a site and its parent.** -/
def edgeGlue (L : Layout.Data) : Site → Glue
  | .start => .seedStem
  | .capWest => .seedStem
  | .lane _ => .seedLane
  | .connector i => .seedRise (bit L i)
  | .bump i => .seedBumpSeam (bit L i)
  | .turn s => .seedTurnSeam s
  | .elbow s => .seedElbowSeam s
  | .blocker s => .seedDropSeam s

/-- **The tree rank of a site**: any measure that strictly decreases along
`parentOf`, so that the tree can be climbed by well-founded recursion. -/
def rank (L : Layout.Data) : Site → ℕ
  | .start => 0
  | .capWest => 1
  | .lane j => 2 + j
  | .connector i => 3 + 4 * i
  | .bump i => 4 + 4 * i
  | .turn _ => 4 * L.width + 2
  | .elbow _ => 4 * L.width + 3
  | .blocker _ => 4 * L.width + 4

/-! ## 3. Coordinates are injective on the sites of a layout

The four coordinate groups below are what makes the injectivity proof short: a
site's plane and micro-height already say which of the four families it belongs
to, so only same-family pairs need a lane comparison. -/

/-- Distinct digits give distinct micro signs, so a micro-`z` coordinate
determines the digit that produced it. -/
theorem signOf_inj {a b : Bool} (h : signOf a = signOf b) : a = b := by
  cases a <;> cases b <;> simp_all [Geometry.signOf]

/-- **The coordinate group of a site**: the start tile, the backbone plane, the
outward arms, and the reader-door blockers. Four numbers, used only to shorten
the injectivity proof below. -/
def group : Site → ℕ
  | .start => 0
  | .capWest => 1
  | .lane _ => 1
  | .connector _ => 2
  | .turn _ => 2
  | .elbow _ => 2
  | .bump _ => 3
  | .blocker _ => 3

/-- **The coordinate group read off a position**: the plane and the micro-height
alone decide it. -/
def groupOfPos (p : Tile.Geometry.Position 3) : ℕ :=
  if p 1 = 0 then (if p 2 = 0 then 0 else 3) else (if p 2 = 0 then 1 else 2)

/-- **The group is a coordinate invariant**: reading a site's plane and
micro-height recovers the family it belongs to. Micro-heights of the arms and
blockers are nonzero because a digit's sign is never zero. -/
theorem groupOfPos_localPos (L : Layout.Data) (s : Site) :
    groupOfPos (localPos L s) = group s := by
  cases s with
  | start => simp [groupOfPos, localPos, group]
  | capWest => simp [groupOfPos, localPos, group]
  | lane j => simp [groupOfPos, localPos, group]
  | connector i => simp [groupOfPos, localPos, group, Geometry.signOf_ne_zero]
  | bump i => simp [groupOfPos, localPos, group, Geometry.signOf_ne_zero]
  | turn s => simp [groupOfPos, localPos, group, Geometry.signOf_ne_zero]
  | elbow s => simp [groupOfPos, localPos, group, Geometry.signOf_ne_zero]
  | blocker s => simp [groupOfPos, localPos, group, Geometry.signOf_ne_zero]

/-- **Distinct sites of one layout occupy distinct cells.** The exact support
partition of the next module rests on this: every seed cell has exactly one
name, so the six families of the launch layer are pairwise disjoint.

Cross-family pairs are separated by the coordinate group, same-family pairs by
the lane coordinate, and the two sentinel sides by the micro sign. -/
theorem localPos_inj {L : Layout.Data} {s t : Site} (hs : s.Valid L)
    (ht : t.Valid L) (h : localPos L s = localPos L t) : s = t := by
  have hw := L.one_le_width
  have hg : group s = group t := by
    rw [← groupOfPos_localPos L s, ← groupOfPos_localPos L t, h]
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  cases s <;> cases t <;>
    simp only [group] at hg <;>
    simp only [Site.Valid] at hs ht <;>
    simp only [localPos, Layout.pt_zero, Layout.pt_two, columnBase] at h0 h2 <;>
    first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
      | (congr 1; exact signOf_inj h2)

/-! ## 4. The tree really is a tree of adjacent, bonded cells -/

/-- The parent of a site of a layout is again a site of that layout. -/
theorem parentOf_valid {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) : (parentOf L s).Valid L := by
  have hw := L.one_le_width
  cases s with
  | start => exact absurd rfl hne
  | capWest => trivial
  | lane j =>
      cases j with
      | zero => trivial
      | succ n => simp only [Site.Valid] at hs; simp only [parentOf, Site.Valid]; omega
  | connector i =>
      simp only [Site.Valid] at hs; simp only [parentOf, Site.Valid]; omega
  | bump i =>
      simp only [Site.Valid] at hs; simp only [parentOf, Site.Valid]; omega
  | turn s => simp only [parentOf, Site.Valid]; omega
  | elbow s => trivial
  | blocker s => trivial

/-- The rank strictly decreases along the parent map, so the tree can be climbed
by strong induction. -/
theorem rank_parentOf_lt {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) : rank L (parentOf L s) < rank L s := by
  have hw := L.one_le_width
  cases s with
  | start => exact absurd rfl hne
  | capWest => simp only [parentOf, rank]; omega
  | lane j =>
      cases j with
      | zero => simp only [parentOf, rank]; omega
      | succ n => simp only [parentOf, rank]; omega
  | connector i => simp only [parentOf, rank]; omega
  | bump i => simp only [parentOf, rank]; omega
  | turn s =>
      simp only [Site.Valid] at hs
      simp only [parentOf, rank]
      omega
  | elbow s => simp only [parentOf, rank]; omega
  | blocker s => simp only [parentOf, rank]; omega

/-- **A site is one step from its parent**, along exactly the face that carries
their common seam. This is the geometric half of the tree structure. -/
theorem localPos_parentOf {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) :
    Tile.Geometry.Position.translate (parentDir L s).step (localPos L s) =
      localPos L (parentOf L s) := by
  have hw := L.one_le_width
  have hcast : ((4 * L.width - 1 : ℕ) : ℤ) = 4 * (L.width : ℤ) - 1 := by omega
  cases s with
  | start => exact absurd rfl hne
  | capWest =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, inw_step, pt,
          Tile.Geometry.Position.translate_apply]
  | lane j =>
      cases j with
      | zero =>
          funext m
          fin_cases m <;>
            simp [localPos, parentOf, parentDir, west_step, pt,
              Tile.Geometry.Position.translate_apply]
      | succ n =>
          funext m
          fin_cases m <;>
            simp [localPos, parentOf, parentDir, west_step, pt,
              Tile.Geometry.Position.translate_apply]
  | connector i =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, Tile.Geometry.Direction.step_opposite,
          bumpSide_step, pt, columnBase, Tile.Geometry.Position.translate_apply]
  | bump i =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, outw_step, pt,
          Tile.Geometry.Position.translate_apply]
  | turn s =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, Tile.Geometry.Direction.step_opposite,
          bumpSide_step, pt, columnBase, hcast,
          Tile.Geometry.Position.translate_apply]
  | elbow s =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, west_step, pt, columnBase,
          Tile.Geometry.Position.translate_apply]
      ring
  | blocker s =>
      funext m
      fin_cases m <;>
        simp [localPos, parentOf, parentDir, outw_step, pt, columnBase,
          Tile.Geometry.Position.translate_apply]

/-! ## 5. The backbone's three roles, read back

The only site whose role depends on an arithmetic condition is a backbone lane,
so these three lemmas are the whole case analysis the seam and launch proofs
need. -/

/-- A backbone lane at a multiple of four is the guard of the corresponding
hub. -/
theorem role_lane_guard (L : Layout.Data) {j : ℕ} (h : j % 4 = 0) :
    role L (.lane j) = .seedGuard (bit L (j / 4)) := by
  simp [role, h]

/-- The last backbone lane is the eastern cap. -/
theorem role_lane_capEast (L : Layout.Data) {j : ℕ} (h1 : j % 4 ≠ 0)
    (h2 : j + 1 = 4 * L.width) : role L (.lane j) = .seedCapEast := by
  simp [role, h1, h2]

/-- Every other backbone lane is ordinary fill. -/
theorem role_lane_fill (L : Layout.Data) {j : ℕ} (h1 : j % 4 ≠ 0)
    (h2 : j + 1 ≠ 4 * L.width) : role L (.lane j) = .seedFill := by
  simp [role, h1, h2]

/-- **Every backbone lane carries the lane seam west.** All three backbone roles
agree there, which is why the lane is one bonded chain whatever the width. -/
theorem port_lane_west (L : Layout.Data) (j : ℕ) :
    port (role L (.lane j)) west = some .seedLane := by
  rw [role]
  split_ifs <;> rfl

/-- **Every backbone lane but the last carries the lane seam east.** The eastern
cap is precisely the lane that does not, which is what caps the repeated seam. -/
theorem port_lane_east (L : Layout.Data) {j : ℕ} (h : j + 1 < 4 * L.width) :
    port (role L (.lane j)) east = some .seedLane := by
  rw [role]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

/-- The eastern cap is a lane at index `4 * width - 1`, and that lane is not a
guard. -/
theorem role_lane_last (L : Layout.Data) :
    role L (.lane (4 * L.width - 1)) = .seedCapEast := by
  have hw := L.one_le_width
  refine role_lane_capEast L ?_ (by omega)
  omega

/-! ## 6. Every parent seam is a matching pair of positive faces -/

/-- **The seam of a site toward its parent.** -/
theorem port_parentDir {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) :
    port (role L s) (parentDir L s) = some (edgeGlue L s) := by
  cases s with
  | start => exact absurd rfl hne
  | capWest => rfl
  | lane j => exact port_lane_west L j
  | connector i =>
      simp only [role, parentDir, edgeGlue]; cases bit L i <;> rfl
  | bump i => simp only [role, parentDir, edgeGlue]; cases bit L i <;> rfl
  | turn s => simp only [role, parentDir, edgeGlue]; cases s <;> rfl
  | elbow s => rfl
  | blocker s => rfl

/-- **The same seam, read from the parent.** Together with `port_parentDir` this
is what makes every tree edge a bond of weight one.

The backbone is the only place where the parent's role must be identified: the
parent of lane `j + 1` is lane `j`, which is never the eastern cap because that
cap has no lane east of it; the parent of a connector is the guard at the same
multiple of four; and the parent of a sentinel turn is the eastern cap. -/
theorem port_parentDir_parent {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) :
    port (role L (parentOf L s)) (parentDir L s).opposite =
      some (edgeGlue L s) := by
  have hw := L.one_le_width
  cases s with
  | start => exact absurd rfl hne
  | capWest => rfl
  | lane j =>
      simp only [Site.Valid] at hs
      cases j with
      | zero => rfl
      | succ n =>
          simp only [parentOf, parentDir, edgeGlue, west_opposite]
          exact port_lane_east L (by omega)
  | connector i =>
      simp only [Site.Valid] at hs
      have h4 : 4 * i / 4 = i := by omega
      have hm : (4 * i) % 4 = 0 := by omega
      simp only [parentOf, parentDir, edgeGlue,
        Tile.Geometry.Direction.opposite_opposite, role_lane_guard L hm, h4]
      cases bit L i <;> rfl
  | bump i => simp only [parentOf, parentDir, edgeGlue, role]; cases bit L i <;> rfl
  | turn s =>
      simp only [parentOf, parentDir, edgeGlue,
        Tile.Geometry.Direction.opposite_opposite, role_lane_last L]
      cases s <;> rfl
  | elbow s => simp only [parentOf, parentDir, edgeGlue, role]; cases s <;> rfl
  | blocker s => simp only [parentOf, parentDir, edgeGlue, role]; cases s <;> rfl

/-! ## 7. Launch discipline: the seed's only face into vacuum

This is the theorem that separates a sound launch layer from a merely nonempty
one. Every positive face of every seed cell points at another *occupied* seed
cell — with exactly one advertised exception, the start tile's east face, which
carries the fixed initial borrow into hub zero. -/

/-- The complete list of positive faces of a backbone guard. -/
theorem seedGuard_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedGuard b) d ≠ none) :
    d = west ∨ d = east ∨ d = bumpSide b := by
  revert d; cases b <;> decide

/-- The complete list of positive faces of the eastern cap. -/
theorem seedCapEast_faces (d : Tile.Geometry.Direction 3)
    (h : port .seedCapEast d ≠ none) : d = west ∨ d = up ∨ d = dn := by
  revert d; decide

/-- The complete list of positive faces of a backbone fill cell. -/
theorem seedFill_faces (d : Tile.Geometry.Direction 3)
    (h : port .seedFill d ≠ none) : d = west ∨ d = east := by
  revert d; decide

/-- The complete list of positive faces of the start tile. -/
theorem seedStart_faces (d : Tile.Geometry.Direction 3)
    (h : port .seedStart d ≠ none) : d = outw ∨ d = east := by
  revert d; decide

/-- The complete list of positive faces of the western cap. -/
theorem seedCapWest_faces (d : Tile.Geometry.Direction 3)
    (h : port .seedCapWest d ≠ none) : d = inw ∨ d = east := by
  revert d; decide

/-- The complete list of positive faces of a bit connector. -/
theorem seedConnector_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedConnector b) d ≠ none) :
    d = (bumpSide b).opposite ∨ d = inw := by
  revert d; cases b <;> decide

/-- A bit bump has one positive face, toward its connector. -/
theorem seedBump_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedBump b) d ≠ none) : d = outw := by
  revert d; cases b <;> decide

/-- The complete list of positive faces of a sentinel turn. -/
theorem seedTurn_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedTurn b) d ≠ none) :
    d = (bumpSide b).opposite ∨ d = east := by
  revert d; cases b <;> decide

/-- The complete list of positive faces of a sentinel elbow. -/
theorem seedElbow_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedElbow b) d ≠ none) : d = west ∨ d = inw := by
  revert d; cases b <;> decide

/-- A sentinel blocker has one positive face, toward its elbow. -/
theorem seedBlocker_faces (b : Bool) (d : Tile.Geometry.Direction 3)
    (h : port (.seedBlocker b) d ≠ none) : d = outw := by
  revert d; cases b <;> decide

/-- Stepping east from a backbone lane lands on the next backbone lane. -/
theorem step_east_lane (L : Layout.Data) (j : ℕ) :
    Tile.Geometry.Position.translate east.step (localPos L (.lane j)) =
      localPos L (.lane (j + 1)) := by
  funext m
  fin_cases m <;>
    simp [localPos, east_step, pt, Tile.Geometry.Position.translate_apply]
  ring

/-- Stepping west from backbone lane zero lands on the western cap. -/
theorem step_west_lane_zero (L : Layout.Data) :
    Tile.Geometry.Position.translate west.step (localPos L (.lane 0)) =
      localPos L .capWest := by
  funext m; fin_cases m <;>
    simp [localPos, west_step, pt, Tile.Geometry.Position.translate_apply]

/-- Stepping west from a later backbone lane lands on the previous one. -/
theorem step_west_lane_succ (L : Layout.Data) (n : ℕ) :
    Tile.Geometry.Position.translate west.step (localPos L (.lane (n + 1))) =
      localPos L (.lane n) := by
  funext m
  fin_cases m <;>
    simp [localPos, west_step, pt, Tile.Geometry.Position.translate_apply]

/-- Stepping off a guard on the side its digit names lands on that digit's
connector. -/
theorem step_guard_connector (L : Layout.Data) {j : ℕ} (h : j % 4 = 0) :
    Tile.Geometry.Position.translate (bumpSide (bit L (j / 4))).step
        (localPos L (.lane j)) =
      localPos L (.connector (j / 4)) := by
  have h4 : 4 * (j / 4) = j := by omega
  have hj : columnBase (j / 4) = (j : ℤ) := by
    simp only [columnBase]
    exact_mod_cast h4
  funext m
  fin_cases m <;>
    simp [localPos, bumpSide_step, pt, hj,
      Tile.Geometry.Position.translate_apply]

/-- Stepping up or down from the eastern cap lands on the corresponding sentinel
turn. -/
theorem step_capEast_turn (L : Layout.Data) (s : Bool) :
    Tile.Geometry.Position.translate (bumpSide s).step
        (localPos L (.lane (4 * L.width - 1))) =
      localPos L (.turn s) := by
  have hw := L.one_le_width
  funext m; fin_cases m <;>
    simp [localPos, bumpSide_step, pt, columnBase,
      Tile.Geometry.Position.translate_apply]
  omega

/-- **Launch discipline.** Every positive face of a seed cell points at a cell
that is again a seed cell — except the start tile's east face, which is the one
face of the whole launch layer that points into vacuum, and which carries the
fixed initial borrow into hub zero. -/
theorem port_positive_occupied {L : Layout.Data} {s : Site} (hs : s.Valid L)
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port (role L s) d = some g) (hne : ¬ (s = .start ∧ d = east)) :
    ∃ t : Site, t.Valid L ∧
      localPos L t = Tile.Geometry.Position.translate d.step (localPos L s) := by
  have hw := L.one_le_width
  have hpos : port (role L s) d ≠ none := by rw [h]; simp
  clear h
  cases s with
  | start =>
      rcases seedStart_faces d hpos with rfl | rfl
      · exact ⟨.capWest, trivial, by
          funext m; fin_cases m <;>
            simp [localPos, outw_step, pt,
              Tile.Geometry.Position.translate_apply]⟩
      · exact absurd ⟨rfl, rfl⟩ hne
  | capWest =>
      rcases seedCapWest_faces d hpos with rfl | rfl
      · exact ⟨.start, trivial, by
          funext m; fin_cases m <;>
            simp [localPos, inw_step, pt,
              Tile.Geometry.Position.translate_apply]⟩
      · refine ⟨.lane 0, by simp only [Site.Valid]; omega, ?_⟩
        funext m
        fin_cases m <;>
          simp [localPos, east_step, pt,
            Tile.Geometry.Position.translate_apply]
  | lane j =>
      simp only [Site.Valid] at hs
      by_cases hj : j % 4 = 0
      · rw [role_lane_guard L hj] at hpos
        rcases seedGuard_faces _ d hpos with rfl | rfl | rfl
        · cases j with
          | zero => exact ⟨.capWest, trivial, (step_west_lane_zero L).symm⟩
          | succ n =>
              exact ⟨.lane n, by simp only [Site.Valid]; omega,
                (step_west_lane_succ L n).symm⟩
        · exact ⟨.lane (j + 1), by simp only [Site.Valid]; omega,
            (step_east_lane L j).symm⟩
        · exact ⟨.connector (j / 4), by simp only [Site.Valid]; omega,
            (step_guard_connector L hj).symm⟩
      · by_cases hlast : j + 1 = 4 * L.width
        · rw [role_lane_capEast L hj hlast] at hpos
          rcases seedCapEast_faces d hpos with rfl | rfl | rfl
          · cases j with
            | zero => exact ⟨.capWest, trivial, (step_west_lane_zero L).symm⟩
            | succ n =>
                exact ⟨.lane n, by simp only [Site.Valid]; omega,
                  (step_west_lane_succ L n).symm⟩
          · refine ⟨.turn true, trivial, ?_⟩
            have hj' : j = 4 * L.width - 1 := by omega
            subst hj'
            exact (step_capEast_turn L true).symm
          · refine ⟨.turn false, trivial, ?_⟩
            have hj' : j = 4 * L.width - 1 := by omega
            subst hj'
            exact (step_capEast_turn L false).symm
        · rw [role_lane_fill L hj hlast] at hpos
          rcases seedFill_faces d hpos with rfl | rfl
          · cases j with
            | zero => exact ⟨.capWest, trivial, (step_west_lane_zero L).symm⟩
            | succ n =>
                exact ⟨.lane n, by simp only [Site.Valid]; omega,
                  (step_west_lane_succ L n).symm⟩
          · exact ⟨.lane (j + 1), by simp only [Site.Valid]; omega,
              (step_east_lane L j).symm⟩
  | connector i =>
      simp only [Site.Valid] at hs
      rcases seedConnector_faces _ d hpos with rfl | rfl
      · refine ⟨.lane (4 * i), by simp only [Site.Valid]; omega, ?_⟩
        have := localPos_parentOf (L := L) (s := .connector i) hs (by simp)
        rw [parentOf, parentDir] at this
        exact this.symm
      · refine ⟨.bump i, hs, ?_⟩
        funext m; fin_cases m <;>
          simp [localPos, inw_step, pt, columnBase,
            Tile.Geometry.Position.translate_apply]
  | bump i =>
      simp only [Site.Valid] at hs
      rcases seedBump_faces _ d hpos with rfl
      refine ⟨.connector i, hs, ?_⟩
      funext m; fin_cases m <;>
        simp [localPos, outw_step, pt, columnBase,
          Tile.Geometry.Position.translate_apply]
  | turn s =>
      rcases seedTurn_faces _ d hpos with rfl | rfl
      · refine ⟨.lane (4 * L.width - 1), by simp only [Site.Valid]; omega, ?_⟩
        have := localPos_parentOf (L := L) (s := .turn s) trivial (by simp)
        rw [parentOf, parentDir] at this
        exact this.symm
      · refine ⟨.elbow s, trivial, ?_⟩
        funext m
        fin_cases m <;>
          simp [localPos, east_step, pt, columnBase,
            Tile.Geometry.Position.translate_apply]
  | elbow s =>
      rcases seedElbow_faces _ d hpos with rfl | rfl
      · refine ⟨.turn s, trivial, ?_⟩
        funext m
        fin_cases m <;>
          simp [localPos, west_step, pt, columnBase,
            Tile.Geometry.Position.translate_apply]
        ring
      · refine ⟨.blocker s, trivial, ?_⟩
        funext m; fin_cases m <;>
          simp [localPos, inw_step, pt, columnBase,
            Tile.Geometry.Position.translate_apply]
  | blocker s =>
      rcases seedBlocker_faces _ d hpos with rfl
      refine ⟨.elbow s, trivial, ?_⟩
      funext m; fin_cases m <;>
        simp [localPos, outw_step, pt, columnBase,
          Tile.Geometry.Position.translate_apply]

/-- **The one face into vacuum, named.** The start tile's east face carries the
fixed initial borrow; nothing about the seed word or the width enters it. -/
theorem port_start_east (L : Layout.Data) :
    port (role L .start) east = some (.borrow true) := rfl

end Seed
end CounterProbe
end Gadgets
end Tile
