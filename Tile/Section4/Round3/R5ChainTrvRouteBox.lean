/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTRVRouteGenerated
public import Tile.Section4.Round3.R5ChainTravelBox
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverTRVRouteGenerated
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# The TRAVEL keyed return routes `TRVtdn{k}` lie in the R1 pass box

`R5ChainTravelBox` bounds the station cells of a TRAVEL pass and its route head
(`finalExit`, leg-frame `(32L - 1, 2, 0)`).  This module bounds the rest of the pass:
the keyed return route `TRVtdn{k}` (`k = 0, 1, 3`) that runs from `finalExit` back
west to the gate handing over to `TDN.s`.

**The route of `L` stations.**  `PassDriverTRVRouteGenerated` gives, per key and
parity, four pieces cut from `lift.trv_route4(pi, key, 32·3 - 1, 0, 0, 3, owner)`:
`prefix` (`continue_tail` + fork) and `segEast` (the `first = True` segment) rebased
by the last station's origin `32 (n - 1)`, `segWest` (an interior segment, slot `jj`)
rebased by `32 (jj - 1)`, and `head` (`head_path`, last tile the gate) unshifted.
The route of `L` stations is therefore, in the leg frame of
`R5ChainTravelBox.legLocal` (first-read station's LU at `(-1, 1, 1)`, stations east
at pitch `32`, route built by `trv_route4(pi, key, 32L - 1, 0, 0, L, owner)`),

  `prefix + 32(L-1)`, `segEast + 32(L-1)`, `segWest + 32(jj-1)` for
  `jj = L-1, …, 1`, `head`

in this order (`routeList`).  The generator checks the pieces against
`lift.trv_route4` for `n = 1, …, 4`; this assembly reproduces `trv_route4`'s cell
sequence exactly (ordered) for `n = 1, …, 9`, all keys and parities (Python check,
not a Lean fact: the route is a stock-tile path, with no Lean driver).

## Results

* `pieces_box`: the decided extents of the four pieces (every key and parity):
  `prefix` `[31,32]×[2,8]×[0,5]`, `segEast` `[-1,32]×[8,18]×[-1,9]`,
  `segWest` `[-1,31]×[8,19]×[-1,9]`, `head` `[-3,1]×[8,25]×[-1,11]`;
* `trv_route_tight`: every route cell lies in `[-3, 32L] × [2, 25] × [-1, 11]`;
* `trv_route_reached`: each of the six bounds is attained, so the box is exact;
* **`trv_route_stdBox`**: every route cell lies in `stdBox n` when the word has
  `Lz n` symbols (only `z` is slack: `[-1, 11]` in `[-8, 18]`; `y ≥ 2` in `y ≥ -1`);
* `route_head_eq_finalExit`: the route's first cell is the TRAVEL driver's
  `finalExit`, so stations and route meet at the handoff;
* **`travel_full_stdBox`**: the whole TRAVEL pass, stations (`travel_pass_stdBox`)
  together with the route of any key, lies in `stdBox n`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTrvRouteBox

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.TravelV2Gen Tile.Section4.Round3.PassDriverTravel
open Tile.Section4.Round3.R5ChainTravelBox

/-- A generated route entry `(x, y, z, stock row)`. -/
abbrev Entry := PassDriverTRVRouteGenerated.Entry

/-! ## 1. The pieces -/

/-- The chains whose TRAVEL leg ends in a `TRVtdn{k}` route. -/
inductive Key
  | k0
  | k1
  | k3
  deriving DecidableEq

/-- The four generated pieces of one keyed route. -/
structure Pieces where
  pre : List Entry
  segE : List Entry
  segW : List Entry
  head : List Entry

open PassDriverTRVRouteGenerated in
/-- The generated pieces of `TRVtdn{k}` at parity `p`. -/
def pieces : Key → Parity → Pieces
  | .k0, .even => ⟨k0EPrefix, k0ESegEast, k0ESegWest, k0EHead⟩
  | .k0, .odd => ⟨k0OPrefix, k0OSegEast, k0OSegWest, k0OHead⟩
  | .k1, .even => ⟨k1EPrefix, k1ESegEast, k1ESegWest, k1EHead⟩
  | .k1, .odd => ⟨k1OPrefix, k1OSegEast, k1OSegWest, k1OHead⟩
  | .k3, .even => ⟨k3EPrefix, k3ESegEast, k3ESegWest, k3EHead⟩
  | .k3, .odd => ⟨k3OPrefix, k3OSegEast, k3OSegWest, k3OHead⟩

/-- The cell of an entry shifted by `d` along `x`. -/
def cellOf (d : ℤ) (e : Entry) : ScaleR5.Pt := (e.1 + d, e.2.1, e.2.2.1)

/-- **The keyed route of `L` stations in the leg frame**, in route order:
`prefix`, `segEast` at the last station, `segWest` at slots `L-1, …, 1`, `head`. -/
def routeList (R : Pieces) (L : ℕ) : List ScaleR5.Pt :=
  R.pre.map (cellOf (32 * ((L : ℤ) - 1))) ++ R.segE.map (cellOf (32 * ((L : ℤ) - 1))) ++
    (List.range (L - 1)).reverse.flatMap (fun i : ℕ => R.segW.map (cellOf (32 * (i : ℤ)))) ++
    R.head.map (cellOf 0)

/-! ## 2. The piece extents (decided) -/

/-- Every entry of `l` lies in `[x0,x1] × [y0,y1] × [z0,z1]`. -/
def PieceBox (x0 x1 y0 y1 z0 z1 : ℤ) (l : List Entry) : Prop :=
  ∀ e ∈ l, x0 ≤ e.1 ∧ e.1 ≤ x1 ∧ y0 ≤ e.2.1 ∧ e.2.1 ≤ y1 ∧ z0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ z1

/-- The four piece extents, every key and parity. -/
def PiecesOK (R : Pieces) : Prop :=
  PieceBox 31 32 2 8 0 5 R.pre ∧ PieceBox (-1) 32 8 18 (-1) 9 R.segE ∧
    PieceBox (-1) 31 8 19 (-1) 9 R.segW ∧ PieceBox (-3) 1 8 25 (-1) 11 R.head

theorem pieces_box (k : Key) (p : Parity) : PiecesOK (pieces k p) := by
  cases k <;> cases p <;> (unfold PiecesOK PieceBox; decide +kernel)

/-- The six bounds are attained: `x = -3`, `y = 25`, `z = -1`, `z = 11` in the head,
`x = 32`, `y = 2` in the prefix. -/
def PiecesReach (R : Pieces) : Prop :=
  (∃ e ∈ R.head, e.1 = -3) ∧ (∃ e ∈ R.pre, e.1 = 32) ∧ (∃ e ∈ R.pre, e.2.1 = 2) ∧
    (∃ e ∈ R.head, e.2.1 = 25) ∧ (∃ e ∈ R.head, e.2.2.1 = -1) ∧
    (∃ e ∈ R.head, e.2.2.1 = 11)

theorem pieces_reach (k : Key) (p : Parity) : PiecesReach (pieces k p) := by
  cases k <;> cases p <;> (unfold PiecesReach; decide +kernel)

/-- The route's first entry is the handoff `(31, 2, 0)` of the last station. -/
theorem pieces_pre_head (k : Key) (p : Parity) :
    (pieces k p).pre.head?.map (cellOf 0) = some (31, 2, 0) := by
  cases k <;> cases p <;> decide +kernel

/-! ## 3. The route box -/

/-- The exact box of a route of `L` stations in the leg frame. -/
def RouteBox (L : ℤ) (c : ScaleR5.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * L ∧ 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -1 ≤ c.2.2 ∧ c.2.2 ≤ 11

/-- **Every cell of the `TRVtdn{k}` route of `L ≥ 1` stations lies in
`[-3, 32L] × [2, 25] × [-1, 11]`** in the leg frame. -/
theorem trv_route_tight (k : Key) (p : Parity) (L : ℕ) (hL : 1 ≤ L) :
    ∀ c ∈ routeList (pieces k p) L, RouteBox L c := by
  obtain ⟨hP, hE, hW, hH⟩ := pieces_box k p
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP e he
        simp only [RouteBox, cellOf]; omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE e he
        simp only [RouteBox, cellOf]; omega
    · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
      have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW e he
      simp only [RouteBox, cellOf]; omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hH e he
    simp only [RouteBox, cellOf]; omega

/-- **The route box is exact**: each of its six faces is reached by a route cell. -/
theorem trv_route_reached (k : Key) (p : Parity) (L : ℕ) :
    (∃ c ∈ routeList (pieces k p) L, c.1 = -3) ∧
      (∃ c ∈ routeList (pieces k p) L, c.1 = 32 * (L : ℤ)) ∧
      (∃ c ∈ routeList (pieces k p) L, c.2.1 = 2) ∧
      (∃ c ∈ routeList (pieces k p) L, c.2.1 = 25) ∧
      (∃ c ∈ routeList (pieces k p) L, c.2.2 = -1) ∧
      (∃ c ∈ routeList (pieces k p) L, c.2.2 = 11) := by
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩, ⟨e, he, he'⟩,
    ⟨f, hf, hf'⟩⟩ := pieces_reach k p
  have hdH : ∀ g ∈ (pieces k p).head, cellOf 0 g ∈ routeList (pieces k p) L := fun g hg =>
    List.mem_append_right _ (List.mem_map_of_mem hg)
  have hdP : ∀ g ∈ (pieces k p).pre,
      cellOf (32 * ((L : ℤ) - 1)) g ∈ routeList (pieces k p) L := fun g hg =>
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem hg)))
  refine ⟨⟨_, hdH a ha, ?_⟩, ⟨_, hdP b hb, ?_⟩, ⟨_, hdP c hc, ?_⟩, ⟨_, hdH d hd, ?_⟩,
    ⟨_, hdH e he, ?_⟩, ⟨_, hdH f hf, ?_⟩⟩ <;> simp only [cellOf] <;> omega

/-- **The `TRVtdn{k}` route of a word of `Lz n` symbols lies in the R1 pass box
`stdBox n`** of the leg frame. -/
theorem trv_route_stdBox (n : ℕ) (k : Key) (p : Parity) (w : List Bool)
    (hL : (w.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ c ∈ routeList (pieces k p) w.length, R5ChainFootprint.stdBox n c := by
  have h1 := (R5ChainFootprint.params n).2.2.2.2.2
  intro c hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := trv_route_tight k p w.length (by omega) c hc
  unfold R5ChainFootprint.stdBox
  omega

/-! ## 4. The seam and the whole pass -/

/-- The route's first cell, `(32L - 1, 2, 0)`. -/
theorem routeList_head (k : Key) (p : Parity) (L : ℕ) :
    (routeList (pieces k p) L).head? = some (32 * (L : ℤ) - 1, 2, 0) := by
  have h := pieces_pre_head k p
  cases hR : (pieces k p).pre with
  | nil => rw [hR] at h; simp at h
  | cons e rest =>
      rw [hR] at h
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, cellOf,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [routeList, hR, List.map_cons, List.cons_append, List.head?_cons,
        Option.some.injEq, cellOf, Prod.mk.injEq]
      refine ⟨?_, h2, h3⟩
      omega

/-- **The route starts at the TRAVEL driver's handoff**: its first cell is
`legLocal finalExit`, the last cell `R5ChainTravelBox` bounds. -/
theorem route_head_eq_finalExit (k : Key) (p : Parity) (s : Fin NS) (b : Bool)
    (w : List Bool) :
    (routeList (pieces k p) (b :: w).length).head? =
      some (legLocal (b :: w).length ((travelDriver p).finalExit s b w).1) := by
  rw [routeList_head, finalExit_legLocal]

/-- **The leg-frame footprint of a whole TRAVEL pass** with keyed route `TRVtdn{k}`:
its station placements and its route cells. -/
def travelFootprint (S : System 3 Label) (p : Parity) (s : Fin NS) (k : Key)
    (w : List Bool) : Set ScaleR5.Pt :=
  {c | (∃ pl ∈ (travelDriver p).passSchedule S s w, c = legLocal w.length pl.position) ∨
    c ∈ routeList (pieces k p) w.length}

/-- **The whole TRAVEL pass lies in `stdBox n`**: stations (`travel_pass_stdBox`) and
the keyed route of any key (`trv_route_stdBox`), for a word of `Lz n` symbols. -/
theorem travel_full_stdBox (n : ℕ) (S : System 3 Label) (p : Parity) (s : Fin NS)
    (k : Key) (w : List Bool) (hL : (w.length : ℤ) = RetentionR5Home.Lz n) :
    ∀ c ∈ travelFootprint S p s k w, R5ChainFootprint.stdBox n c := by
  rintro c (⟨pl, hpl, rfl⟩ | hc)
  · exact travel_pass_stdBox n S p s w hL pl hpl
  · exact trv_route_stdBox n k p w hL c hc

end Tile.Section4.Round3.R5ChainTrvRouteBox

#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.pieces_box
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.pieces_reach
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.trv_route_tight
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.trv_route_reached
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.trv_route_stdBox
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.routeList_head
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.route_head_eq_finalExit
#print axioms Tile.Section4.Round3.R5ChainTrvRouteBox.travel_full_stdBox
