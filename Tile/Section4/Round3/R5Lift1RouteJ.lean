/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib
public import Tile.Section4.Round3.R5Lift1RouteJBase
public import Tile.Section4.Round3.R5Lift1J
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Prelude
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import all Init.Data.Fin.Basic
import all Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.List.Attach
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.WF
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.SizeOf
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Init.Data.Fin.Fold
import all Init.Omega.Coeffs
import all Init.GetElem
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The LIFT_1 keyed return route, and one whole LIFT_1 run, in a joint system

`R5Lift1J` proves the LIFT_1 station pass and stops at its declared handoff,
the stand-in `t0Tile` of the keyed route's first tile.  This file supplies the
keyed return route of LIFT_1 (`LiftLft1R5Route.routePieceN p k n`, sheared by
`LiftLft1R5Shear.shearMoves`) and composes it with the station pass into one
LIFT_1 run ending at LIFT_2's first LU.

## Source data

The tiles are the structural family's (`LiftLft1R5Route`: tail, tail fork,
lower reset paths, west chain, middle fork, head), not a generated stock.
§1–3 mirror them with context-free labels `LR` (the key and parity are the
context) and mirror the +7 shear; §4–6 prove that `routePieceN` is the tail
block, `n` translated segments (lower path, west chain, middle fork) and the
head (`routePieceN_blocks`, via translation invariance of the serial pieces),
that the shear of the route is the concatenation of the sheared blocks (every
block starts and ends below the cut, `R5Lift1J.shearMoves_append`,
`shearMoves_tx`), and that the sheared source route is the local route spelled
(`shearedRoute_eq`).

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Five fixed blocks** (§7): the sheared tail (+ tail fork), the two sheared
   lower paths (first / middle), the west chain (+ middle fork), the sheared
   head (+ LIFT_2's LU stand-in).  `facesOK` (face grammar, distinct receiving
   labels) and `routeOK` (route steps against the blockers) are kernel-checked
   once on these blocks.
2. **Reference system** (§8): every block tile in every context `(p, k)`;
   `recvR_in`, `face_specR`, `recvR_next`: every producing face admits exactly
   the next tile.
3. **Induction over the segments** (§9–10): `block_good` (any shift), the
   generic `good_segG` and `good_routeM`.  The tail fork's upper face is blocked
   by the last station's guide cell `(31,8,6)`, a continuing middle fork's
   upper face by the guide cell of the station before it, the last middle
   fork's lower face by the head guard `(-1,8,4)` (as in `R5OutBtermLiftJ`).
4. **Geometry for every `n`** (§11): `cellsR_nodup`, `cellsR_off`, from bounded
   facts of the blocks and `x`-bands of the shifts `32 i`.
5. **J-form** (§12): `RouteLaw FR U` (receiver law of the renamed route tiles on
   their non-receiving faces; `routeLaw_ref` non-vacuity), `routeOK_routeJ`.
   `routeM_source` (§13): with the source spelling the route moves are
   `shearMoves (routePieceN p k n)` followed by LIFT_2's LU.
6. **One LIFT_1 run** (§14): `station_route_disjoint` (no station cell is a
   route cell; per-shape check against the literal `cLit ⊇ cRoute`) and
   **`lift1_runJ`**: the station pass (`R5Lift1J.lift1_pass_forced`) then the
   keyed route, both forced, ending with **LIFT_2's renamed LU** the only
   enabled move.  The station stand-in `t0Tile` is replaced by the route's
   first tile through the hypothesis `hseam` on the renamings.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)
open Tile.Section4.Round3.R5Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

/-! Sections 1–3, 7, 8 and the blocks of 6 are in `R5Lift1RouteJBase`. -/

/-! ## 4. Translation along `x` of the source route pieces -/

section Translate

open Tile.Section4.U4.FanStructuralGuide (toward axisSegment polyline)
open Tile.Section4.U4.DelayStructuralRouteGeometry (tailPoints lowerPoints lowerCorners)
open Tile.Section4.Round3.R5Lift1J (pos_apply0 pos_apply1 pos_apply2)

/-- Translate a point along `x`. -/
def sx (d : ℤ) (q : Pt) : Pt := (q.1 + d, q.2.1, q.2.2)

theorem toward_sx (d : ℤ) (a b : Pt) : toward (sx d a) (sx d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, sx, hp, hm]
  rfl

theorem axisSegment_sx (d : ℤ) (a b : Pt) :
    axisSegment (sx d a) (sx d b) = (axisSegment a b).map (sx d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have hx : b1 + d - (a1 + d) = b1 - a1 := by ring
  simp only [axisSegment, sx, hx]
  split_ifs <;> simp_all [List.map_map, Function.comp_def, sx,
    add_assoc, add_comm]

theorem polyline_sx (d : ℤ) : ∀ (L : List Pt), polyline (L.map (sx d)) = (polyline L).map (sx d)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := polyline_sx d (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [polyline, axisSegment_sx, ih, List.map_cons, List.map_append, List.map_drop]

/-- **Serial pieces are translation invariant**: translating the points along
`x` translates the moves and keeps every tile. -/
theorem serialPiece_sx (d : ℤ) (xs : List Pt) (pr : Pt) (inc : String) (edge : ℕ → String)
    (fp : Option (Direction 3 × String)) :
    Tile.Section4.U4.LiftLft1R5Route.serialPiece (xs.map (sx d)) (sx d pr) inc edge fp =
      (Tile.Section4.U4.LiftLft1R5Route.serialPiece xs pr inc edge fp).map (tx d) := by
  apply List.ext_getElem
  · simp [Tile.Section4.U4.LiftLft1R5Route.serialPiece]
  · intro i h1 h2
    simp only [Tile.Section4.U4.LiftLft1R5Route.serialPiece, List.getElem_map,
      List.getElem_finRange, tx, Tile.Section4.U4.LiftLft1R5Route.point, Fin.cast_mk]
    refine Prod.ext ?_ ?_
    · simp [sx]
    · funext e
      simp only [Tile.Section4.U4.LiftLft1R5Route.serialTile,
        Tile.Section4.U4.LiftLft1R5Route.point, Tile.Section4.U4.LiftLft1R5Route.prior,
        List.getElem_map, List.length_map]
      have hp : ∀ (h : i - 1 < xs.length), (if i = 0 then sx d pr else sx d xs[i - 1]) =
          sx d (if i = 0 then pr else xs[i - 1]) := by intro h; split_ifs <;> rfl
      split_ifs <;> simp_all [toward_sx]

theorem tailPoints_sx (x : ℤ) :
    tailPoints x 0 false = (tailPoints 31 0 false).map (sx (x - 31)) := by
  simp only [tailPoints, ← polyline_sx]
  congr 1
  simp [sx]
  ring

theorem lowerPoints_sx (x : ℤ) (first : Bool) :
    lowerPoints x 0 first = (lowerPoints 31 0 first).map (sx (x - 31)) := by
  simp only [lowerPoints, ← polyline_sx]
  congr 1
  cases first <;> simp [lowerCorners, sx] <;> ring_nf <;> trivial

theorem tailPiece_tx (p : Parity) (k : RouteKey) (x : ℤ) :
    Tile.Section4.U4.LiftLft1R5Route.tailPiece p k x =
      (Tile.Section4.U4.LiftLft1R5Route.tailPiece p k 31).map (tx (x - 31)) := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.tailPiece, tailPoints_sx x, ← serialPiece_sx]
  congr 2
  simp [sx]

theorem lowerPiece_tx (p : Parity) (k : RouteKey) (first : Bool) (x : ℤ) :
    Tile.Section4.U4.LiftLft1R5Route.lowerPiece p k first x =
      (Tile.Section4.U4.LiftLft1R5Route.lowerPiece p k first 31).map (tx (x - 31)) := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.lowerPiece, lowerPoints_sx x, ← serialPiece_sx]
  congr 2
  simp [sx]

theorem segmentPiece_tx (p : Parity) (k : RouteKey) (first : Bool) (j : ℕ) :
    Tile.Section4.U4.LiftLft1R5Route.segmentPiece p k first j =
      (Tile.Section4.U4.LiftLft1R5Route.segmentPiece p k first 1).map
        (tx (32 * (j : ℤ) - 32)) := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.segmentPiece, List.map_append, lowerPiece_tx p k first
    (32 * (j : ℤ) - 1), Tile.Section4.U4.LiftLft1R5Route.westPiece, List.map_map]
  rw [lowerPiece_tx p k first (32 * ((1 : ℕ) : ℤ) - 1), List.map_map]
  congr 1
  · congr 1
    · congr 1; funext m; simp [tx]; ring_nf
    · congr 1; funext i; simp [tx]; ring_nf
  · simp [tx]; ring_nf

end Translate

/-! ## 5. The sheared source route, block by block

`routePieceN p k n` is the tail block (shifted to the last station), the `n`
segments (lower path, west chain, middle fork; segment `i + 1` shifted by
`32 i`), and the head.  Every block starts and ends below the cut `y = 13`, so
the shear of the route is the concatenation of the sheared blocks. -/

section Blocks

open Tile.Section4.U4.LiftLft1R5Shear (shearGo shearMoves shifted crossesUp crossesDown)
open Tile.Section4.Round3.R5Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons
  lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

/-- A move list whose first and last cells lie below the cut. -/
def Low (X : List SMove) : Prop :=
  (∀ b B, X = b :: B → b.1 1 < 13) ∧ (∀ a A, X = a :: A → (lastOf a A).1 1 < 13)

theorem shear_app {X Y : List SMove} (hX : Low X) (hY : ∀ b B, Y = b :: B → b.1 1 < 13) :
    shearMoves (X ++ Y) = shearMoves X ++ shearMoves Y := by
  cases X with
  | nil => rfl
  | cons a A =>
    cases Y with
    | nil => rw [List.append_nil, show shearMoves ([] : List SMove) = [] from rfl, List.append_nil]
    | cons b B => exact shearMoves_append A B a b (hX.2 a A rfl) (hY b B rfl)

theorem Low_append {X Y : List SMove} (hX : Low X) (hY : Low Y) : Low (X ++ Y) := by
  refine ⟨fun b B h => ?_, fun a A h => ?_⟩
  · cases X with
    | nil => exact hY.1 b B h
    | cons x X' => cases h; exact hX.1 _ _ rfl
  · cases X with
    | nil => exact hY.2 a A h
    | cons x X' =>
      cases Y with
      | nil => simp only [List.append_nil] at h; exact hX.2 a A h
      | cons y Y' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [lastOf_append_cons]
        exact hY.2 y Y' rfl

theorem Low_tx {X : List SMove} (h : Low X) (d : ℤ) : Low (X.map (tx d)) := by
  refine ⟨fun b B hb => ?_, fun a A ha => ?_⟩
  · cases X with
    | nil => cases hb
    | cons x X' =>
      simp only [List.map_cons, List.cons.injEq] at hb
      rw [← hb.1]; simpa [tx] using h.1 x X' rfl
  · cases X with
    | nil => cases ha
    | cons x X' =>
      simp only [List.map_cons, List.cons.injEq] at ha
      rw [← ha.1, ← ha.2, lastOf_map_tx]
      simpa [tx] using h.2 x X' rfl

theorem Low_nil : Low [] := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem shear_flatMap (f : ℕ → List SMove) (hf : ∀ i, Low (f i)) :
    ∀ L : List ℕ, shearMoves (L.flatMap f) = L.flatMap (fun i => shearMoves (f i)) ∧
      Low (L.flatMap f)
  | [] => ⟨rfl, Low_nil⟩
  | i :: L => by
    obtain ⟨h1, h2⟩ := shear_flatMap f hf L
    simp only [List.flatMap_cons]
    exact ⟨by rw [shear_app (hf i) h2.1, h1], Low_append (hf i) h2⟩

theorem pos_self (q : Position 3) : pos (q 0) (q 1) (q 2) = q := by
  funext i; fin_cases i <;> rfl

theorem shearGo_id : ∀ (L : List SMove) (o sp : SMove), o.1 1 < 13 → (∀ m ∈ L, m.1 1 < 13) →
    shearGo o sp L = sp :: L
  | [], _, _, _, _ => rfl
  | cur :: rest, o, sp, ho, hL => by
    have hc := hL cur (by simp)
    have hu : crossesUp o cur = false := by simp [crossesUp]; omega
    have hd : crossesDown o cur = false := by simp [crossesDown]; omega
    have hs : shifted cur = cur := by
      simp only [shifted, if_neg (by omega : ¬ 13 ≤ cur.1 1), add_zero, pos_self]
    simp only [shearGo, hu, hd, hs, Bool.false_eq_true, if_false]
    rw [shearGo_id rest cur cur hc (fun m hm => hL m (by simp [hm]))]

/-- A list below the cut is not sheared. -/
theorem shear_id (X : List SMove) (h : ∀ m ∈ X, m.1 1 < 13) : shearMoves X = X := by
  cases X with
  | nil => rfl
  | cons a A =>
    have ha := h a (by simp)
    have hs : shifted a = a := by
      simp only [shifted, if_neg (by omega : ¬ 13 ≤ a.1 1), add_zero, pos_self]
    simp only [shearMoves, hs]
    exact shearGo_id A a a ha (fun m hm => h m (by simp [hm]))

variable (p : Parity) (k : RouteKey)

/-- The tail block (frame of a one-station pass). -/
def TB : List SMove :=
  Tile.Section4.U4.LiftLft1R5Route.tailPiece p k 31 ++
    [(pos 31 8 5, Tile.Section4.U4.LiftLft1R5Route.tailForkTile p k)]

/-- The lower reset path of the segment of frame `x = 31`. -/
def LoB (first : Bool) : List SMove := Tile.Section4.U4.LiftLft1R5Route.lowerPiece p k first 31

/-- The west chain and the middle fork of the segment of frame `x = 31`. -/
def WB : List SMove :=
  Tile.Section4.U4.LiftLft1R5Route.westPiece p k 31 ++
    [(pos (-1) 8 5, Tile.Section4.U4.LiftLft1R5Route.middleForkTile p k)]

/-- The head path. -/
def HB : List SMove := Tile.Section4.U4.LiftLft1R5Route.headPiece p k

theorem segment_one (first : Bool) :
    Tile.Section4.U4.LiftLft1R5Route.segmentPiece p k first 1 = LoB p k first ++ WB p k := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.segmentPiece, LoB, WB, List.append_assoc]
  norm_num

/-- **The source route, by blocks.** -/
theorem routePieceN_blocks (n : ℕ) (hn : 1 ≤ n) :
    Tile.Section4.U4.LiftLft1R5Route.routePieceN p k n =
      (TB p k).map (tx (32 * (n : ℤ) - 32)) ++
        (List.range n).reverse.flatMap (fun i =>
          (LoB p k (decide (i + 1 = n)) ++ WB p k).map (tx (32 * (i : ℤ)))) ++
        HB p k := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.routePieceN, TB, HB, List.map_append,
    tailPiece_tx p k (32 * (n : ℤ) - 1)]
  congr 2
  · congr 1
    · congr 1; funext m; simp [tx]; ring_nf
    · simp [tx]; ring_nf
  · congr 1
    funext i
    rw [segmentPiece_tx, segment_one, List.map_append]
    have h : (32 * ((i + 1 : ℕ) : ℤ) - 32) = 32 * (i : ℤ) := by push_cast; ring
    rw [h]

end Blocks

/-! ## 6. The sheared route with local labels -/

section LocalRoute

open Tile.Section4.U4.LiftLft1R5Shear (shearMoves)
open Tile.Section4.Round3.R5Lift1J (shearMoves_tx)

theorem shear_spellR (p : Parity) (k : RouteKey) (L : List MoveR) :
    shearMoves (L.map (relabelMove (spellR p k))) = (shearMovesR L).map (relabelMove (spellR p k)) :=
  shearMoves_relabelR (baseR p k) L

/-- Translation along `x` of a local move. -/
def txR (d : ℤ) (m : MoveR) : MoveR := (pos (m.1 0 + d) (m.1 1) (m.1 2), m.2)


/-- **The sheared LIFT_1 keyed route with local labels**, over `n` stations. -/
def routeR (n : ℕ) : List MoveR :=
  TR.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i => (LoR (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))) ++
    HR

theorem getLast?_lastOf (a : SMove) : ∀ A : List SMove, (a :: A).getLast? = some (lastOf a A)
  | [] => rfl
  | b :: A => by rw [show lastOf a (b :: A) = lastOf b A from rfl, ← getLast?_lastOf b A]; simp

/-- The first cell of a local block lies below the cut. -/
def headLowR (X : List MoveR) : Bool := X.head?.all fun m => decide (m.1 1 < 13)

/-- The first and last cells of a local block lie below the cut. -/
def lowR (X : List MoveR) : Bool :=
  headLowR X && (X.getLast?.all fun m => decide (m.1 1 < 13))

theorem head_of_headLowR (g : LR → String) (X : List MoveR) (h : headLowR X = true) :
    ∀ b B, X.map (relabelMove g) = b :: B → b.1 1 < 13 := by
  intro b B hb
  cases X with
  | nil => simp at hb
  | cons x X' =>
    simp only [List.map_cons, List.cons.injEq] at hb
    rw [← hb.1]
    simpa [relabelMove, headLowR] using h

theorem Low_of_lowR (g : LR → String) (X : List MoveR) (h : lowR X = true) :
    Low (X.map (relabelMove g)) := by
  simp only [lowR, Bool.and_eq_true] at h
  refine ⟨head_of_headLowR g X h.1, fun a A ha => ?_⟩
  have h1 := getLast?_lastOf a A
  rw [← ha, List.getLast?_map] at h1
  cases hx : X.getLast? with
  | none => rw [hx] at h1; simp at h1
  | some x =>
    rw [hx] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [← h1]
    have := h.2
    rw [hx] at this
    simpa [relabelMove] using this

theorem lowR_blocks : lowR (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)]) = true ∧
    lowR (lowerPieceR true 31) = true ∧ lowR (lowerPieceR false 31) = true ∧ lowR WR = true ∧
    headLowR headPieceR = true := by decide

theorem below_WR : ∀ m ∈ WR, m.1 1 < 13 := by
  intro m hm
  have : (WR.all fun m => decide (m.1 1 < 13)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp this) m hm)

/-- **The sheared source route is the local route, spelled.** -/
theorem shearedRoute_eq (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    shearMoves (Tile.Section4.U4.LiftLft1R5Route.routePieceN p k n) =
      (routeR n).map (relabelMove (spellR p k)) := by
  have hT : TB p k = (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)]).map
      (relabelMove (spellR p k)) := by
    simp [TB, tailPiece_eq, tailForkTile_eq, relabelMove]
  have hLo : ∀ f, LoB p k f = (lowerPieceR f 31).map (relabelMove (spellR p k)) := by
    intro f
    simp only [LoB, Tile.Section4.U4.LiftLft1R5Route.lowerPiece, lowerPieceR, ← serialPiece_eq]
    rfl
  have hW : WB p k = WR.map (relabelMove (spellR p k)) := by
    simp only [WB, WR, List.map_append, Tile.Section4.U4.LiftLft1R5Route.westPiece, westPieceR,
      List.map_map]
    congr 1
    · congr 1
      funext i
      simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
      funext e
      simp only [Tile.Section4.U4.LiftLft1R5Route.westTile, westTileR, relabel]
      split_ifs <;> rfl
    · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true]
      funext e
      simp only [Tile.Section4.U4.LiftLft1R5Route.middleForkTile, middleForkTileR, relabel]
      split_ifs <;> rfl
  have hH : HB p k = headPieceR.map (relabelMove (spellR p k)) := headPiece_eq p k
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowR_blocks
  have LT := Low_of_lowR (spellR p k) _ l1
  have LLo : ∀ f, Low (LoB p k f) := by
    intro f; rw [hLo]; cases f
    · exact Low_of_lowR _ _ l3
    · exact Low_of_lowR _ _ l2
  have LW : Low (WB p k) := by rw [hW]; exact Low_of_lowR _ _ l4
  have LH : ∀ b B, HB p k = b :: B → b.1 1 < 13 := by rw [hH]; exact head_of_headLowR _ _ l5
  have hseg := shear_flatMap (fun i => (LoB p k (decide (i + 1 = n)) ++ WB p k).map
    (tx (32 * (i : ℤ)))) (fun i => Low_tx (Low_append (LLo _) LW) _) (List.range n).reverse
  rw [routePieceN_blocks p k n hn, shear_app (Low_append (Low_tx (hT ▸ LT) _) hseg.2) LH,
    shear_app (Low_tx (hT ▸ LT) _) hseg.2.1, hseg.1]
  simp only [routeR, List.map_append, ← shearMoves_tx, List.map_flatMap]
  congr 1
  · congr 1
    · rw [shearMoves_tx, hT, shear_spellR]
      simp only [TR, List.map_map]
      rfl
    · congr 1
      funext i
      have hWlow : ∀ m ∈ WB p k, m.1 1 < 13 := by
        intro m hm
        rw [hW] at hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact below_WR x hx
      rw [← List.map_append, shearMoves_tx, shear_app (LLo _) LW.1, shear_id (WB p k) hWlow,
        hLo, shear_spellR, hW]
      simp only [LoR, List.map_append, List.map_map]
      rfl
  · rw [hH, shear_spellR]
    rfl

end LocalRoute

/-! ## 9. Blocks are good routes at any shift -/

section BlockGood

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- A move of a route entry at shift `s`, its tile renamed by `M`. -/
def mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (en : EntR) : PhysicalMove 3 L' :=
  (P (en.c + s), M en.t)

/-- **A checked block is a good route at every shift** in any system whose
receivers on the route entries are the next entries. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ allE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

end BlockGood

/-! ## 10. The whole route over `n` stations -/

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Section4.Round3.R5OutBtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

/-- The shift of station/segment `i` along `x`. -/
def sh32 (i : ℤ) : Pt := (32 * i, 0, 0)

/-- Segments `m - 1, …, 0` of a route over `n` stations (segment `n - 1` is the
first), for blocks `lo` (lower paths) and `w` (west chain and middle fork). -/
def segG (lo : Bool → List EntR) (w : List EntR) (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n m : ℕ) : List (PhysicalMove 3 L') :=
  (List.range m).reverse.flatMap fun i =>
    (lo (decide (i + 1 = n)) ++ w).map (mvS M (sh32 (i : ℤ)))

/-- The guide cell `(31,8,6)` of station `i`. -/
def guideC (i : ℕ) : Pt := (32 * (i : ℤ) + 31, 8, 6)

/-- The blockers of the route: the guide cells of the stations, and the head guard. -/
def blockersR (n : ℕ) : List Pt := (List.range n).map guideC ++ [(-1, 8, 4)]

def BR (n : ℕ) : Finset (Position 3) := ((blockersR n).map P).toFinset

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem eq_head_cons {L : List EntR} (h : L ≠ []) : L = headE L :: L.tail := by
  cases L with
  | nil => exact absurd rfl h
  | cons x L => rfl

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

/-! The assembly is proved for abstract blocks (no block is evaluated here). -/

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0)) (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0)) (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])
include hLo hWc hWl hH eLo eWl nW nH nLo

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- The head path and LIFT_2's LU, for the actual blocks. -/
def headM (M : PhysicalTile 3 LR → PhysicalTile 3 L') : List (PhysicalMove 3 L') :=
  (eH ++ [luE]).map (mvS M (sh32 0))

/-- **The keyed route over `n` stations, ending with LIFT_2's LU** (source
frame: station `i` at `x = 32 i`). -/
def routeM (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ headM M)

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The keyed route is a good route** of any system with the route receivers,
behind the last station's fork, against the guide cells and the head guard. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW sW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW sW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH sH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT sT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Assemble

/-- Every cell of the route blocks, in the frame of a station: the blocks
themselves and the segment blocks one pitch to either side. -/
def cRoute : List Pt :=
  (eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]).map EntR.c ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 - 32, en.c.2)) ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 + 32, en.c.2))
/-- The route-block cells of `cRoute`, as a literal (checked by `cRoute_sub`). -/
def cLitA : List Pt := [
  (31, 2, 0), (31, 2, 1), (31, 2, 2), (31, 2, 3), (31, 2, 4), (31, 2, 5), (32, 2, 5), (32, 3, 5),
  (32, 4, 5), (32, 5, 5), (32, 6, 5), (32, 7, 5), (30, 18, 15), (30, 18, 14), (30, 18, 13),
  (30, 18, 12), (30, 18, 11), (30, 18, 10), (30, 18, 9), (30, 18, 8), (31, 18, 8), (32, 18, 8),
  (32, 18, 7), (32, 18, 6), (31, 18, 6), (31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 5),
  (30, 9, 6), (30, 9, 7), (30, 9, 8), (30, 9, 9), (30, 10, 9), (30, 11, 9), (30, 12, 9),
  (30, 13, 9), (30, 13, 10), (30, 13, 11), (30, 13, 12), (30, 13, 13), (30, 13, 14),
  (30, 13, 15), (30, 13, 16), (30, 14, 16), (30, 15, 16), (30, 16, 16), (30, 17, 16),
  (30, 18, 16), (30, 19, 16), (30, 19, 15), (30, 19, 14), (30, 19, 13), (30, 19, 12),
  (30, 19, 11), (30, 19, 10), (30, 19, 9), (30, 19, 8), (30, 19, 7), (31, 19, 7), (31, 19, 6),
  (30, 19, 6), (30, 18, 6), (30, 17, 6), (30, 16, 6), (30, 15, 6), (30, 14, 6), (30, 13, 6),
  (30, 12, 6), (30, 12, 5), (30, 12, 4), (30, 12, 3), (30, 12, 2), (30, 12, 1), (30, 12, 0),
  (30, 12, -1), (30, 11, -1), (30, 10, -1), (30, 9, -1), (30, 8, -1), (30, 8, 0), (30, 8, 1),
  (30, 8, 2), (30, 8, 3), (30, 8, 4), (30, 8, 5), (29, 8, 5), (28, 8, 5), (27, 8, 5), (26, 8, 5),
  (25, 8, 5), (24, 8, 5), (23, 8, 5), (22, 8, 5), (21, 8, 5), (20, 8, 5), (19, 8, 5), (18, 8, 5),
  (17, 8, 5), (16, 8, 5), (15, 8, 5), (14, 8, 5), (13, 8, 5), (12, 8, 5), (11, 8, 5), (10, 8, 5),
  (9, 8, 5), (8, 8, 5), (7, 8, 5), (6, 8, 5), (5, 8, 5), (4, 8, 5), (3, 8, 5), (2, 8, 5),
  (1, 8, 5), (0, 8, 5), (-1, 8, 5), (-1, 8, 6), (-2, 8, 6), (-3, 8, 6), (-3, 8, 7), (-3, 8, 8),
  (-3, 8, 9), (-3, 8, 10), (-3, 8, 11), (-3, 9, 11), (-3, 10, 11), (-3, 11, 11), (-3, 12, 11),
  (-3, 13, 11), (-3, 13, 12), (-3, 13, 13), (-3, 13, 14), (-3, 13, 15), (-3, 13, 16),
  (-3, 13, 17), (-3, 13, 18), (-3, 14, 18), (-3, 15, 18), (-3, 16, 18), (-3, 17, 18),
  (-3, 18, 18), (-3, 19, 18), (-3, 20, 18), (-3, 21, 18), (-3, 22, 18), (-3, 23, 18),
  (-3, 24, 18), (-3, 24, 17), (-3, 24, 16), (-3, 24, 15), (-3, 24, 14), (-3, 24, 13),
  (-3, 24, 12), (-3, 24, 11), (-3, 25, 11), (-2, 25, 11), (-1, 25, 11), (0, 25, 11), (1, 25, 11),
  (1, 25, 10), (1, 25, 9), (1, 25, 8), (1, 25, 7), (1, 25, 6), (0, 25, 6), (-1, 25, 6),
  (-1, 24, 6), (-1, 23, 6), (-1, 22, 6), (-1, 21, 6), (-1, 20, 6), (-1, 18, 7), (-2, 18, 15),
  (-2, 18, 14), (-2, 18, 13), (-2, 18, 12), (-2, 18, 11), (-2, 18, 10), (-2, 18, 9), (-2, 18, 8),
  (-1, 18, 8), (0, 18, 8), (0, 18, 7), (0, 18, 6), (-1, 18, 6), (-1, 8, 4), (-1, 9, 4)]

def cLitB : List Pt := [
  (-2, 9, 4), (-2, 9, 5), (-2, 9, 6), (-2, 9, 7), (-2, 9, 8), (-2, 9, 9), (-2, 10, 9),
  (-2, 11, 9), (-2, 12, 9), (-2, 13, 9), (-2, 13, 10), (-2, 13, 11), (-2, 13, 12), (-2, 13, 13),
  (-2, 13, 14), (-2, 13, 15), (-2, 13, 16), (-2, 14, 16), (-2, 15, 16), (-2, 16, 16),
  (-2, 17, 16), (-2, 18, 16), (-2, 19, 16), (-2, 19, 15), (-2, 19, 14), (-2, 19, 13),
  (-2, 19, 12), (-2, 19, 11), (-2, 19, 10), (-2, 19, 9), (-2, 19, 8), (-2, 19, 7), (-1, 19, 7),
  (-1, 19, 6), (-2, 19, 6), (-2, 18, 6), (-2, 17, 6), (-2, 16, 6), (-2, 15, 6), (-2, 14, 6),
  (-2, 13, 6), (-2, 12, 6), (-2, 12, 5), (-2, 12, 4), (-2, 12, 3), (-2, 12, 2), (-2, 12, 1),
  (-2, 12, 0), (-2, 12, -1), (-2, 11, -1), (-2, 10, -1), (-2, 9, -1), (-2, 8, -1), (-2, 8, 0),
  (-2, 8, 1), (-2, 8, 2), (-2, 8, 3), (-2, 8, 4), (-2, 8, 5), (-3, 8, 5), (-4, 8, 5), (-5, 8, 5),
  (-6, 8, 5), (-7, 8, 5), (-8, 8, 5), (-9, 8, 5), (-10, 8, 5), (-11, 8, 5), (-12, 8, 5),
  (-13, 8, 5), (-14, 8, 5), (-15, 8, 5), (-16, 8, 5), (-17, 8, 5), (-18, 8, 5), (-19, 8, 5),
  (-20, 8, 5), (-21, 8, 5), (-22, 8, 5), (-23, 8, 5), (-24, 8, 5), (-25, 8, 5), (-26, 8, 5),
  (-27, 8, 5), (-28, 8, 5), (-29, 8, 5), (-30, 8, 5), (-31, 8, 5), (-32, 8, 5), (-33, 8, 5),
  (62, 18, 15), (62, 18, 14), (62, 18, 13), (62, 18, 12), (62, 18, 11), (62, 18, 10),
  (62, 18, 9), (62, 18, 8), (63, 18, 8), (64, 18, 8), (64, 18, 7), (64, 18, 6), (63, 18, 6),
  (63, 8, 4), (63, 9, 4), (62, 9, 4), (62, 9, 5), (62, 9, 6), (62, 9, 7), (62, 9, 8), (62, 9, 9),
  (62, 10, 9), (62, 11, 9), (62, 12, 9), (62, 13, 9), (62, 13, 10), (62, 13, 11), (62, 13, 12),
  (62, 13, 13), (62, 13, 14), (62, 13, 15), (62, 13, 16), (62, 14, 16), (62, 15, 16),
  (62, 16, 16), (62, 17, 16), (62, 18, 16), (62, 19, 16), (62, 19, 15), (62, 19, 14),
  (62, 19, 13), (62, 19, 12), (62, 19, 11), (62, 19, 10), (62, 19, 9), (62, 19, 8), (62, 19, 7),
  (63, 19, 7), (63, 19, 6), (62, 19, 6), (62, 18, 6), (62, 17, 6), (62, 16, 6), (62, 15, 6),
  (62, 14, 6), (62, 13, 6), (62, 12, 6), (62, 12, 5), (62, 12, 4), (62, 12, 3), (62, 12, 2),
  (62, 12, 1), (62, 12, 0), (62, 12, -1), (62, 11, -1), (62, 10, -1), (62, 9, -1), (62, 8, -1),
  (62, 8, 0), (62, 8, 1), (62, 8, 2), (62, 8, 3), (62, 8, 4), (62, 8, 5), (61, 8, 5), (60, 8, 5),
  (59, 8, 5), (58, 8, 5), (57, 8, 5), (56, 8, 5), (55, 8, 5), (54, 8, 5), (53, 8, 5), (52, 8, 5),
  (51, 8, 5), (50, 8, 5), (49, 8, 5), (48, 8, 5), (47, 8, 5), (46, 8, 5), (45, 8, 5), (44, 8, 5),
  (43, 8, 5), (42, 8, 5), (41, 8, 5), (40, 8, 5), (39, 8, 5), (38, 8, 5), (37, 8, 5), (36, 8, 5),
  (35, 8, 5), (34, 8, 5), (33, 8, 5), (32, 8, 5), (31, 8, 5)]

def cLit : List Pt := cLitA ++ cLitB

theorem cRoute_sub : (cRoute.all fun c => cLit.contains c) = true := by decide +kernel


/-! ## 11. Geometry of the route over `n` stations -/

section Geometry

open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective)

/-- Cells of the tail block, of segment blocks, of the head and LU. -/
def cT : List Pt := eT.map EntR.c
def cS (f : Bool) : List Pt := (eLo f ++ eW).map EntR.c
def cH : List Pt := (eH ++ [luE]).map EntR.c

/-- All cells of the route over `n` stations (source frame). -/
def cellsR (n : ℕ) : List Pt :=
  cT.map (· + sh32 ((n : ℤ) - 1)) ++
    ((List.range n).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ))) ++
      cH.map (· + sh32 0))

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel
theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel
theorem geo_nH : cH.Nodup := by decide +kernel
theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel
theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel
theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

/-- Bounded facts about the five fixed blocks. -/
structure Geo : Prop where
  nT : cT.Nodup
  nS : ∀ f, (cS f).Nodup
  nH : cH.Nodup
  T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6)
  S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6)
  H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧ c ≠ (-1, 8, 4)

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

/-- The predecessor of the route: the last station's fork cell. -/
def predR (n : ℕ) : Pt := (31, 1, 0) + sh32 ((n : ℤ) - 1)

/-- **The route cells are off the blockers and the predecessor.** -/
theorem cellsR_off (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ cellsR n, c ∉ blockersR n ∧ c ≠ predR n := by
  have G := geo
  intro r hr
  have hgu : ∀ (c0 : Pt) (s : ℤ) (i : ℕ), c0 + sh32 s = guideC i → c0.1 + 32 * s = 32 * i + 31 ∧
      c0.2 = (8, 6) := by
    intro c0 s i he
    have := shift_eq c0 (31, 8, 6) s i (by rw [he]; simp [guideC, sh32]; ring)
    exact ⟨by simpa [add_comm] using this.1, this.2⟩
  simp only [blockersR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    not_or, not_exists, not_and, predR]
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y2⟩, -, hne⟩ := G.T c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      have : c = (31, 8, 6) := Prod.ext (by push_cast at h1 ⊢; omega) h2
      exact hne this
    · have := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at *; omega
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨⟨x1, x2, xl, xh, y8⟩, hne⟩ := G.S _ c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      by_cases hij : (i : ℤ) = j
      · exact hne (Prod.ext (by omega) h2)
      · have : c.1 ≤ 0 := by omega
        rw [xl this] at h2; simp at h2
    · have hs := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hx : c.1 ≤ 0 := by simp at hs; omega
      have h2 := hs.2
      rw [xl hx] at h2; simp at h2
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y8⟩, -, hne⟩ := G.H c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, -⟩ := hgu c _ i he.symm
      have : (0 : ℤ) ≤ i := by positivity
      simp at h1; omega
    · exact hne (by simpa [sh32_zero] using he)
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega

end Geometry

/-! ## 12. The checked route, its law, and its J-form -/

section RouteJ

open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective routeOK_of_good)

variable {L' : Type} [DecidableEq L']

/-- The occupied cells the route reads: the guide cells, the head guard, and
the last station's fork. -/
def occR (n : ℕ) : Finset (Position 3) := BR n ∪ {P (predR n)}

/-- **A good keyed route is a checked route** (`RouteOK` for the canonical
index), in any system with the route receivers. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

/-- **The receiver law of the keyed route in a joint system `U`**: temperature
one, and every non-receiving face of every renamed route tile (every context
`(p, k)`) has, in `U`, exactly the renamed reference receivers. -/
structure RouteLaw (F : PhysicalTile 3 GR → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the route tiles. -/
  recv : ∀ (p : Parity) (k : RouteKey), ∀ en ∈ allE, ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tagR p k) en.t)) e =
      (incomingTiles routeSys (relabel (tagR p k) en.t) e).image F

/-- **Non-vacuity**: the route reference system obeys its own law. -/
theorem routeLaw_ref : RouteLaw id routeSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The checked keyed route in `U`**, over any number `n ≥ 1` of stations. -/
theorem routeOK_routeJ {F : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'}
    (hR : RouteLaw F U) (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK U (canonicalIndex U.tileSet) (occR n)
      (routeM (fun t => F (relabel (tagR p k) t)) n) :=
  routeOK_route U _
    (fun en hen n' hn' hne hlab => by
      rw [hR.recv p k en hen _ hne, recvR_next p k en n' hn' hlab, Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hR.recv p k en hen e he, recvR_blank _ _ (by simp [relabel, hb]), Finset.image_empty])
    n hn

/-- The route in the reference system itself. -/
theorem routeOK_routeRef (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK routeSys (canonicalIndex routeSys.tileSet) (occR n)
      (routeM (fun t => relabel (tagR p k) t) n) :=
  routeOK_routeJ routeLaw_ref p k n hn

end RouteJ

/-! ## 13. The renamed route is the source route

With the source spelling `spellGR`, the route moves are exactly the sheared
source route `shearMoves (routePieceN p k n)`, followed by LIFT_2's LU. -/

section Source

open Tile.Section4.Round3.R5OutBtermLiftJ (P)
open Tile.Section4.Round3.R5Lift1J (P3 P_P3 relabel_relabel)

/-- The source spelling of the global route labels. -/
def spellGR : GR → String
  | (p, k, l) => spellR p k l

theorem annotateR_mvS {L' : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L') (i : ℤ) :
    ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map (mvS M (sh32 i)) =
      (L.map (txR (32 * i))).map fun m => (m.1, M m.2)
  | _, [] => rfl
  | pr, m :: L => by
    simp only [annotateR, List.map_cons, annotateR_mvS M i _ L, List.cons.injEq, and_true]
    simp only [mvS, txR, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> simp [P, P3, sh32, pos]

theorem mem_eT_head : (headE eT).c = (31, 2, 0) := by decide

/-- **The route moves with the source spelling are the sheared source route**,
then LIFT_2's LU stand-in (spelled: the launch on `zm`). -/
theorem routeM_source (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routeM (fun t => relabel spellGR (relabel (tagR p k) t)) n =
      Tile.Section4.U4.LiftLft1R5Shear.shearMoves
          (Tile.Section4.U4.LiftLft1R5Route.routePieceN p k n) ++
        [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
  have hrel : (fun t => relabel spellGR (relabel (tagR p k) t)) = relabel (spellR p k) := by
    funext t; rw [relabel_relabel]; rfl
  rw [hrel, shearedRoute_eq p k n hn]
  simp only [routeM, headM, segG, routeR, List.map_append, List.map_flatMap, eT, eLo, eW, eH,
    annotateR_mvS, List.map_map]
  simp only [List.append_assoc]
  -- The head block and the LU stand-in are matched explicitly; left to `congr`, their equality
  -- is found by unfolding the concrete head route.
  have h0 : (fun m : MoveR => (m.1, relabel (spellR p k) m.2)) ∘ txR (32 * 0) =
      relabelMove (spellR p k) := by
    funext m
    obtain ⟨q, t⟩ := m
    simp only [Function.comp_apply, txR, relabelMove, mul_zero, add_zero, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> rfl
  have h3 : List.map (mvS (relabel (spellR p k)) (sh32 0)) [luE] =
      [(P (-1, 18, 8), relabel (spellR p k) luTileR)] := by
    simp [mvS, sh32, luE]
  rw [h0, h3]
  congr 1
  · congr 1; funext m; simp [relabelMove, txR]; ring_nf

end Source

/-! ## 14. One LIFT_1 run: the station pass, then the keyed route to LIFT_2's LU

The station pass (`R5Lift1J.lift1_pass_forced`) ends with the keyed route's
first tile the only enabled move (its stand-in `t0Tile` renamed by `F`, here
required to be the route's renamed first tile: `hseam`).  From there the
keyed route is forced as well: its blockers are the stations' guide cells and
the last fork (placed by the pass) and the head guard (occupied from the
start), its cells are vacant from the start and never placed by the pass
(`station_route_disjoint`), and it ends with LIFT_2's LU the only enabled
move. -/

section Run

open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective)
open Tile.Section4.Round3.R5Lift1J (ents Ent liftDriver LiftLaw t0Tile exitTile exitCell
  allShapes GLab tag lift1_pass_forced P_add)
open Tile.Section4.Round3.PassDriver (Driver)

/-- Station cells avoid the route cells (`cLit`), and each station has its
guide cell `(31,8,6)`. -/
def offLit (p : Parity) (b w : Bool) : Bool :=
  ((ents p b w).all fun en => !(cLit.contains en.c)) && (ents p b w).any fun en => en.c == (31, 8, 6)

theorem off_e_ff : offLit .even false false = true := by decide +kernel
theorem off_e_ft : offLit .even false true = true := by decide +kernel
theorem off_e_tf : offLit .even true false = true := by decide +kernel
theorem off_e_tt : offLit .even true true = true := by decide +kernel
theorem off_o_ff : offLit .odd false false = true := by decide +kernel
theorem off_o_ft : offLit .odd false true = true := by decide +kernel
theorem off_o_tf : offLit .odd true false = true := by decide +kernel
theorem off_o_tt : offLit .odd true true = true := by decide +kernel

theorem offLit_all (p : Parity) (b w : Bool) : offLit p b w = true := by
  cases p <;> cases b <;> cases w
  · exact off_e_ff
  · exact off_e_ft
  · exact off_e_tf
  · exact off_e_tt
  · exact off_o_ff
  · exact off_o_ft
  · exact off_o_tf
  · exact off_o_tt

theorem off_facts (p : Parity) (b w : Bool) :
    (∀ en ∈ ents p b w, en.c ∉ cRoute) ∧ ∃ en ∈ ents p b w, en.c = (31, 8, 6) := by
  have h := offLit_all p b w
  simp only [offLit, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  refine ⟨fun en hen hr => ?_, h.2⟩
  have h1 := h.1 en hen
  have h2 := (List.all_eq_true.mp cRoute_sub) en.c hr
  rw [h1] at h2
  exact absurd h2 (by simp)

theorem memA {en : EntR} (h : en ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]) :
    en.c ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem memB {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 - 32, en.c.2) ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩))

theorem memC {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 + 32, en.c.2) ∈ cRoute :=
  List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩)

theorem sub_cRoute :
    (∀ c ∈ cT, c ∈ cRoute) ∧ (∀ f, ∀ c ∈ cS f, c ∈ cRoute ∧ (c.1 - 32, c.2) ∈ cRoute ∧
      (c.1 + 32, c.2) ∈ cRoute) ∧ (∀ c ∈ cH, c ∈ cRoute) := by
  refine ⟨fun c hc => ?_, fun f c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    exact memA (by simp [hen])
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    have h' : en ∈ eLo true ++ eLo false ++ eW := by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]
    exact ⟨memA (by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]), memB h', memC h'⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hen with h | h
    · exact memA (by simp [h])
    · exact memA (by simp at h; simp [h])

/-- **Station cells never meet route cells**: a cell of station `i < n`
(source frame `x + 32 i`) is never a cell of the keyed route over `n`
stations. -/
theorem station_route_disjoint (p : Parity) (b w : Bool) (en : Ent) (hen : en ∈ ents p b w)
    (n i : ℕ) (hi : i < n) (r : Pt) (hr : r ∈ cellsR n) : en.c + sh32 (i : ℤ) ≠ r := by
  have G := geo
  obtain ⟨sT, sS, sH⟩ := sub_cRoute
  have hoff := (off_facts p b w).1 en hen
  obtain ⟨⟨x1, x2⟩, -, -⟩ := (allShapes p b w).slab en hen
  have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  intro he
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.T c hc
    have : en.c = c := Prod.ext (by omega) h2
    exact hoff (this ▸ sT c hc)
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -⟩ := G.S _ c hc
    obtain ⟨m0, mm, mp⟩ := sS _ c hc
    have hj0 : (0 : ℤ) ≤ j := by positivity
    rcases lt_trichotomy (i : ℤ) j with hij | hij | hij
    · have : en.c = (c.1 + 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mp)
    · have : en.c = c := Prod.ext (by omega) h2
      exact hoff (this ▸ m0)
    · have : en.c = (c.1 - 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mm)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.H c hc
    have : en.c = c := Prod.ext (by simp at h1; omega) h2
    exact hoff (this ▸ sH c hc)

variable {L' : Type} [DecidableEq L']

theorem stations_suffix {D : Driver 3 L'} :
    ∀ (w : List Bool) (s : D.State) (b : Bool) (k : ℕ), k ≤ w.length →
      ∃ t ∈ D.stations s (b :: w), t.2.2.length = k
  | [], s, b, k, hk => ⟨(s, b, []), by simp, by simp at hk ⊢; omega⟩
  | b' :: w, s, b, k, hk => by
    by_cases h : k = w.length + 1
    · exact ⟨(s, b, b' :: w), by simp, by simp [h]⟩
    · obtain ⟨t, ht, hl⟩ := stations_suffix w (D.step s b) b' k (by simp at hk; omega)
      exact ⟨t, by rw [Driver.stations_cons]; exact List.mem_cons_of_mem _ ht, hl⟩

/-- The station offset of a pass over `n` stations at offset `u`. -/
def passV (u : Position 3) (n : ℕ) : Position 3 := Position.translate u (P (32 * ((n : ℤ) - 1), 0, 0))

theorem pos_station (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity) (u : Position 3)
    (n k : ℕ) (hk : k < n) (c : Pt) :
    Position.translate ((liftDriver F p (passV u n)).origin k)
        (Position.translate (passV u n) (P c)) =
      Position.translate u (P (c + sh32 ((n - 1 - k : ℕ) : ℤ))) := by
  funext a
  have ho := Tile.Section4.Round3.PassDriver.Driver.origin_apply (liftDriver F p (passV u n)) k a
  have hs : (liftDriver F p (passV u n)).shift = P (-32, 0, 0) := rfl
  rw [Position.translate_apply, ho, hs, passV, Position.translate_apply, Position.translate_apply,
    Position.translate_apply]
  fin_cases a <;> simp [P, sh32] <;> push_cast [Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show k ≤ n - 1 by omega)] <;> ring

/-- The route without its exit, and its exit (LIFT_2's LU). -/
def routeBody (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ eH.map (mvS M (sh32 0)))

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

theorem eT_cons : eT = headE eT :: eT.tail := eq_head_cons eT_ne

/-- **One LIFT_1 run in a joint system**: from the pass cut of the station
pass (driver `liftDriver F p (passV u n)`, `n` stations, offset `u`), with the
last station's successor state final with key `k`, the stand-in of the route
renamed to the route's renamed first tile, the head guard occupied and the
route cells vacant, the system first runs the station pass (forced, placing
exactly its pass schedule) and then the keyed route (forced, placing exactly
the renamed route), ending with **LIFT_2's renamed LU** the only enabled move. -/
theorem lift1_runJ {F : PhysicalTile 3 GLab → PhysicalTile 3 L'}
    {FR : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'} (hL : LiftLaw F U)
    (hR : RouteLaw FR U) (p : Parity) (k : RouteKey) (u : Position 3) (s : State) (b : Bool)
    (w : List Bool) (st : U.State)
    (hkey : Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey
      (step ((liftDriver F p (passV u (w.length + 1))).lastStation s b w).1
        ((liftDriver F p (passV u (w.length + 1))).lastStation s b w).2) = some k)
    (hseam : F (t0Tile p (step ((liftDriver F p (passV u (w.length + 1))).lastStation s b w).1
        ((liftDriver F p (passV u (w.length + 1))).lastStation s b w).2)) =
      FR (relabel (tagR p k) (headE eT).t))
    (hcut : (liftDriver F p (passV u (w.length + 1))).PassCut U st s b w)
    (hguard : ¬ Configuration.Vacant st.1 (Position.translate u (P (-1, 8, 4))))
    (hvac : ∀ c ∈ cellsR (w.length + 1),
      Configuration.Vacant st.1 (Position.translate u (P c))) :
    ∃ (L1 : ℕ) (F1 : ForcedPrefix U L1),
      F1.state 0 = st ∧
      List.ofFn (fun i : Fin L1 =>
        ({ position := F1.pos i, tile := F1.tile i } : U.Placement)) =
        (liftDriver F p (passV u (w.length + 1))).passSchedule U s (b :: w) ∧
      ∃ (L2 : ℕ) (F2 : ForcedPrefix U L2),
        F2.state 0 = F1.state (Fin.last L1) ∧
        List.ofFn (fun i : Fin L2 =>
          ({ position := F2.pos i, tile := F2.tile i } : U.Placement)) =
          ((routeBody (fun t => FR (relabel (tagR p k) t)) (w.length + 1)).map
            (translateMove u)).map (Move.toPlacement U) ∧
        ∃ fr : EnabledFrontier U (F2.state (Fin.last L2)),
          fr.moves = {(Position.translate u (P (-1, 18, 8)),
            FR (relabel (tagR p k) luTileR))} := by
  set n := w.length + 1 with hn
  set M : PhysicalTile 3 LR → PhysicalTile 3 L' := fun t => FR (relabel (tagR p k) t) with hM
  have hn1 : 1 ≤ n := by omega
  have hlive : (liftDriver F p (passV u n)).live ((liftDriver F p (passV u n)).lastStation s b w).1 ((liftDriver F p (passV u n)).lastStation s b w).2 = true := by
    show (Tile.Section4.U4.LiftLft1R5Shear.finalRouteKey _).isSome = true
    rw [hkey]; rfl
  obtain ⟨L1, F1, h0, hpl, fr, hfr⟩ := lift1_pass_forced hL p (passV u n) w s b st hlive hcut
  refine ⟨L1, F1, h0, hpl, ?_⟩
  -- the pass schedule's cells, in the route frame
  have hsched : ∀ pl ∈ (liftDriver F p (passV u n)).passSchedule U s (b :: w), ∃ (i : ℕ) (p' : Parity) (b' w' : Bool),
      i < n ∧ ∃ en ∈ ents p' b' w', pl.position = Position.translate u (P (en.c + sh32 (i : ℤ))) := by
    intro pl hpl'
    obtain ⟨t, ht, q, hq, rfl⟩ := ((liftDriver F p (passV u n)).mem_passSchedule U s (b :: w) pl).mp hpl'
    have hlen := (liftDriver F p (passV u n)).stations_length_lt s (b :: w) t ht
    simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    refine ⟨n - 1 - t.2.2.length, p, t.2.1, written t.1 t.2.1, by omega, en, hen, ?_⟩
    simp only [Move.toPlacement, translateMove]
    exact pos_station F p u n _ (by simpa [hn] using hlen) en.c
  have hplaced : ∀ (i : ℕ), i < n → ∀ c : Pt,
      (∀ p' b' w', ∃ en ∈ ents p' b' w', en.c = c) →
      ¬ Configuration.Vacant (F1.state (Fin.last L1)).1
        (Position.translate u (P (c + sh32 (i : ℤ)))) := by
    intro i hi c hc
    obtain ⟨t, ht, hl⟩ := stations_suffix (D := liftDriver F p (passV u n)) w s b (n - 1 - i) (by omega)
    obtain ⟨en, hen, hec⟩ := hc p t.2.1 (written t.1 t.2.1)
    have hmem : Move.toPlacement U (translateMove ((liftDriver F p (passV u n)).origin t.2.2.length)
        (translateMove (passV u n) (P en.c, F (relabel (tag p t.1 t.2.1) en.t)))) ∈
        (liftDriver F p (passV u n)).passSchedule U s (b :: w) := by
      refine ((liftDriver F p (passV u n)).mem_passSchedule U s (b :: w) _).mpr ⟨t, ht, _, ?_, rfl⟩
      simp only [liftDriver, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨en, hen, rfl⟩
    have := F1.endpoint_occupied_of_mem _ hpl _ hmem
    simp only [Move.toPlacement, translateMove] at this
    rw [pos_station F p u n _ (by omega), hl, hec] at this
    rwa [show n - 1 - (n - 1 - i) = i by omega] at this
  -- the route, translated
  have hroute := RouteOK.translate _ _ (routeOK_routeJ hR p k n hn1) u
  rw [routeM_split, List.map_append, List.map_singleton] at hroute
  have hfst : (((routeBody M n).map (translateMove u) ++ [translateMove u (mvS M (sh32 0) luE)]).map
      Prod.fst) = (cellsR n).map fun c => Position.translate u (P c) := by
    have := congrArg (List.map (Position.translate u)) (routeM_fst M n)
    rw [routeM_split] at this
    simpa [List.map_map, Function.comp_def, translateMove] using this
  have hocc : ∀ q ∈ (occR n).image (Position.translate u),
      ¬ Configuration.Vacant (F1.state (Fin.last L1)).1 q := by
    intro q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨c, hc1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      have hc' : c ∈ (List.range n).map guideC ++ [((-1, 8, 4) : Pt)] := hc1
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
        have hi := List.mem_range.mp hi
        have := hplaced i hi (31, 8, 6) (fun p' b' w' => (off_facts p' b' w').2)
        rwa [show ((31, 8, 6) : Pt) + sh32 (i : ℤ) = guideC i by
          simp [guideC, sh32]; ring] at this
      · rw [List.mem_singleton.mp hc']
        exact F1.endpoint_occupied_of_initial _ (h0 ▸ hguard)
    · rw [Finset.mem_singleton] at hc
      subst hc
      have := hplaced (n - 1) (by omega) (31, 1, 0) (fun p' b' w' => by
        obtain ⟨en, hl, hc⟩ := (allShapes p' b' w').last
        exact ⟨en, List.mem_of_getLast? hl, hc⟩)
      rwa [show ((31, 1, 0) : Pt) + sh32 ((n - 1 : ℕ) : ℤ) = predR n by
        simp [predR, Nat.cast_sub hn1]] at this
  have hvac' : ∀ m ∈ (routeBody M n).map (translateMove u) ++
      [translateMove u (mvS M (sh32 0) luE)],
      Configuration.Vacant (F1.state (Fin.last L1)).1 m.1 := by
    intro m hm
    have hm' : m.1 ∈ ((routeBody M n).map (translateMove u) ++
        [translateMove u (mvS M (sh32 0) luE)]).map Prod.fst := List.mem_map_of_mem hm
    rw [hfst] at hm'
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp hm'
    rw [← hre]
    refine F1.endpoint_vacant_of_not_mem _ hpl _ (h0 ▸ hvac r hr) ?_
    intro pl hpl'
    obtain ⟨i, p', b', w', hi, en, hen, hpos⟩ := hsched pl hpl'
    rw [hpos]
    intro he
    exact station_route_disjoint p' b' w' en hen n i hi r hr
      (P_injective ((Position.translate_injective u) he)).symm
  have hfront : ∀ first rest, (routeBody M n).map (translateMove u) ++
      [translateMove u (mvS M (sh32 0) luE)] = first :: rest → fr.moves = {first} := by
    intro first rest heq
    rw [hfr]
    congr 1
    have hfirst : first = translateMove u (mvS M (sh32 ((n : ℤ) - 1)) (headE eT)) := by
      rw [routeBody, eT_cons] at heq
      simp only [List.map_cons, List.cons_append, List.map_append] at heq
      exact (List.cons.inj heq).1.symm
    rw [hfirst]
    have hpos : Position.translate (passV u n) (P (31, 2, 0)) =
        Position.translate u (P ((31, 2, 0) + sh32 ((n : ℤ) - 1))) := by
      rw [passV, show ∀ a b c : Position 3, Position.translate (Position.translate a b) c =
        Position.translate a (Position.translate b c) from
          fun a b c => by simp [Position.translate, add_assoc], P_add]
      congr 2
      simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨by ring, by simp, by simp⟩
    show translateMove (passV u n) (P (exitCell true),
        F (exitTile p ((liftDriver F p (passV u n)).lastStation s b w).1
          ((liftDriver F p (passV u n)).lastStation s b w).2 true)) = _
    simp only [translateMove, mvS, exitCell, exitTile, if_true, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hpos, mem_eT_head]
    · rw [hseam]

  obtain ⟨F2, h20, hpl2, fr2, hfr2⟩ := route_forcedPrefix_handoff U (canonicalIndex U.tileSet)
    (canonicalIndex_checkB U.tileSet) hR.temp (translateMove u (mvS M (sh32 0) luE))
    ((routeBody M n).map (translateMove u)) (F1.state (Fin.last L1)) fr
    ((occR n).image (Position.translate u))
    (by rw [hfst]; exact (cellsR_nodup n hn1).map ((Position.translate_injective u).comp P_injective))
    ⟨hocc, hvac'⟩ hfront hroute
  refine ⟨_, F2, h20, hpl2, fr2, ?_⟩
  rw [hfr2]
  simp only [translateMove, mvS, luE, sh32_zero, add_zero, hM]

end Run

#print axioms shearedRoute_eq
#print axioms facesOK_true
#print axioms routeOK_true
#print axioms good_routeM
#print axioms cellsR_nodup
#print axioms routeOK_routeRef
#print axioms routeLaw_ref
#print axioms routeOK_routeJ
#print axioms routeM_source
#print axioms station_route_disjoint
#print axioms lift1_runJ

end Tile.Section4.Round3.R5Lift1RouteJ
