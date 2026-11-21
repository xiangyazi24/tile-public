/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Route

@[expose] public section


/-!
Horizontal translation preserves the DELAY serial-path tile type.  The
route source varies the placement column by pitch 32 but reuses the same
keyed glue at each semantic path index.  These lemmas are independent of
the number of repeated return segments.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def shiftX (d : Int) (q : Pt) : Pt := (q.1 + d, q.2)

theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (shiftX d a) (shiftX d b) =
      (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment, shiftX, hx]
  split_ifs <;> simp_all [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]

theorem polyline_shiftX (d : Int) (xs : List Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.polyline (xs.map (shiftX d)) =
      (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, Tile.Construction.Passes.Fan.StructuralGuide.polyline,
        axisSegment_shiftX, List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners (x + d) 0 first =
      (lowerCorners x 0 first).map (shiftX d) := by
  cases first <;>
    simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints (x + d) 0 first =
      (lowerPoints x 0 first).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem headCorners_shiftX (x d : Int) :
    headCorners (x + d) 0 = (headCorners x 0).map (shiftX d) := by
  simp [headCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem headPoints_shiftX (x d : Int) :
    headPoints (x + d) 0 = (headPoints x 0).map (shiftX d) := by
  unfold headPoints
  rw [headCorners_shiftX, polyline_shiftX]

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints x 0 first).length = (lowerPoints 31 0 first).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

theorem headPoints_length (x : Int) :
    (headPoints x 0).length = (headPoints (-1) 0).length := by
  have h := congrArg List.length (headPoints_shiftX (-1) (x + 1))
  simpa using h

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem headTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (headPoints x 0).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile μ p k
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (-1) 0
      ⟨i.val, by simpa only [headPoints_length x] using i.isLt⟩ := by
  have hp := headPoints_shiftX (-1) (x + 1)
  have hx : (-1 : Int) + (x + 1) = x := by omega
  simp only [hx] at hp
  change serialTile (headPoints x 0) (x,8,5)
    (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
    (some (zp, Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k)) i = _
  have h := serialTile_shiftX (x + 1) (headPoints (-1) 0) (-1,8,5)
    (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
    (some (zp, Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k))
    ⟨i.val, by simpa only [headPoints_length x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

/-!
Every DELAY return-route placement at any pass length uses a tile generated
by its semantic role family.  The proof splits the actual prefix, repeated
lower/west/middle segments, and head, then transports each serial tile from
its translated column to the canonical source role.  Sampling n=1,2 in the
external six-face regression is not used in this theorem.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.West (continuing)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralRouteTranslate

theorem role_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (r : Role (keyOf s)) :
    roleTile μ p (keyOf s) r ∈ routeFamily.stock := by
  simpa only [routeFamily] using
    (Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),r⟩)

theorem prefixPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ prefixPiece μ p (keyOf s) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change prefixTile μ p (keyOf s) x 0 i ∈ routeFamily.stock
  rw [prefixTile_eq]
  exact role_mem μ p s hlive (.prefix _)

theorem lower_serial_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ p (keyOf s) first 31 0 i ∈ routeFamily.stock := by
  cases first with
  | false => simpa only [roleTile] using
      role_mem μ p s hlive (.lowerMiddle hcont i)
  | true => simpa only [roleTile] using
      role_mem μ p s hlive (.lowerFirst hcont i)

theorem lowerPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ lowerPiece μ p (keyOf s) first x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change lowerTile μ p (keyOf s) first x 0 i ∈ routeFamily.stock
  rw [lowerTile_eq]
  exact lower_serial_mem μ p s hlive hcont first _

theorem westPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ westPiece μ p (keyOf s) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  exact role_mem μ p s hlive (.west hcont i)

theorem headPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) x 0) :
    a.2 ∈ routeFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) x 0 i ∈ _
  rw [headTile_eq]
  exact role_mem μ p s hlive (.head hcont _)

theorem segmentPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ segmentPiece μ p (keyOf s) first x 0) :
    a.2 ∈ routeFamily.stock := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hprefix | hlast
  rcases List.mem_append.mp hprefix with hlower | hwest
  · exact lowerPiece_mem μ p s hlive hcont first x a hlower
  · exact westPiece_mem μ p s hlive hcont x a hwest
  · simp only [List.mem_singleton] at hlast
    subst a
    exact role_mem μ p s hlive (.middleFork hcont)

theorem continuingPiece_mem (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true)
    (hcont : continuing (keyOf s) = true) (ox : Int) (n : Nat)
    (a : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ continuingPiece μ p (keyOf s) ox 0 n) :
    a.2 ∈ routeFamily.stock := by
  unfold continuingPiece at ha
  rcases List.mem_append.mp ha with hprefix | hhead
  rcases List.mem_append.mp hprefix with hfirst | hsegments
  rcases List.mem_append.mp hfirst with htail | hfork
  · exact prefixPiece_mem μ p s hlive _ a htail
  · simp only [List.mem_singleton] at hfork
    subst a
    exact role_mem μ p s hlive (.tailFork hcont)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hsegments
    exact segmentPiece_mem μ p s hlive hcont
      (decide (i + 1 = n)) _ a hi
  · exact headPiece_mem μ p s hlive hcont _ a hhead

#check continuingPiece_mem
#print axioms continuingPiece_mem

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

/-!
The source reset fork hands its live key to the first keyed return tile.
Both labels are the same typed `resetStart`; the prefix begins exactly one
step north of the decision fork for idle and deposit keys alike.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.Core

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

theorem polyline_head (a : Pt) (xs : List Pt) :
    (Tile.Construction.Passes.Fan.StructuralGuide.polyline (a :: xs)).head? = some a := by
  cases xs <;> rfl

theorem cleanCorners_head (a : Pt) (xs : List Pt) :
    (cleanCorners (a :: xs)).head? = some a := rfl

theorem tailPoints_head (x y : Int) (fromZ1 : Bool) :
    (tailPoints x y fromZ1).head? =
      some (x,y+2,if fromZ1 then 1 else 0) := by
  exact polyline_head _ _

theorem excursionCorners_cons (x y : Int) (phase : Nat)
    (bit first final : Bool) :
    ∃ rest, excursionCorners x y (depositOffset phase) bit first final =
      (x,y+2,0) :: rest := by
  cases bit <;> cases first <;> cases final <;>
    exact ⟨_, rfl⟩

theorem excursionPoints_head (x y : Int) (phase : Nat)
    (bit first final : Bool) :
    (excursionPoints x y phase bit first final).head? = some (x,y+2,0) := by
  obtain ⟨rest, hr⟩ := excursionCorners_cons x y phase bit first final
  simp only [excursionPoints, hr, cleanCorners]
  exact polyline_head _ _

theorem prefixPoints_head (x y : Int) (k : DKey)
    (hlive : k.live = true) :
    (prefixPoints x y k).head? = some (x,y+2,0) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_head x y false
  | deposit phase bit first final =>
      cases final with
      | true => simpa [prefixPoints] using
          excursionPoints_head x y phase bit first true
      | false =>
          have h := excursionPoints_head x y phase bit first false
          cases he : excursionPoints x y phase bit first false with
          | nil => simp [he] at h
          | cons q rest =>
              have hq : q = (x,y+2,0) := by simpa [he] using h
              subst q
              simp [prefixPoints, he]
  | dormant => simp [DKey.live] at hlive

theorem prefixPoints_pos (x y : Int) (k : DKey)
    (hlive : k.live = true) : 0 < (prefixPoints x y k).length := by
  have h := prefixPoints_head x y k hlive
  cases he : prefixPoints x y k with
  | nil => simp [he] at h
  | cons q rest => simp [he]

def firstIndex (x y : Int) (k : DKey) (hlive : k.live = true) :
    Fin (prefixPoints x y k).length :=
  ⟨0, prefixPoints_pos x y k hlive⟩

theorem getElem_zero_of_head (xs : List Pt) (a : Pt)
    (h : xs.head? = some a) (hp : 0 < xs.length) :
    xs[0]'hp = a := by
  cases xs with
  | nil => simp at hp
  | cons q rest => simpa using h

theorem first_prefix_receives (μ : Mode) (p : Parity) (k : DKey)
    (hlive : k.live = true) (x y : Int) :
    prefixTile μ p k x y (firstIndex x y k hlive) ym =
      some (.resetStart μ p (.live k)) := by
  have hh := prefixPoints_head x y k hlive
  unfold prefixTile serialTile prior point firstIndex
  simp only [Fin.val_zero, Nat.zero_eq, ↓reduceIte]
  have hfirst : (prefixPoints x y k)[0]'(prefixPoints_pos x y k hlive) =
      (x,y+2,0) := by
    exact getElem_zero_of_head _ _ hh _
  have hback :
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (x,y+2,0) (x,y+1,0) = ym := by
    have hxPlus : x ≠ x + 1 := by omega
    have hxMinus : x ≠ x - 1 := by omega
    have hyPlus : y + 1 ≠ y + 2 + 1 := by omega
    have hyMinus : y + 1 = y + 2 - 1 := by omega
    have hyPlus' : y + 2 - 1 ≠ y + 2 + 1 := by omega
    simp [Tile.Construction.Passes.Fan.StructuralGuide.toward, hxPlus, hxMinus,
      hyPlus, hyMinus, hyPlus']
  rw [hfirst, hback]
  simp

theorem resetToken_live (s : DState) (hlive : (keyOf s).live = true) :
    resetToken s = .live (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [DKey.live, hk] at hlive
  | idle phase => simp [resetToken, hk]
  | deposit phase bit first final => simp [resetToken, hk]

/-- The actual station decision fork and the first keyed route tile share
the same source reset wire.  The proof keeps the real final driver state;
it does not identify a dormant reset with a live route. -/
theorem station_fork_to_prefix (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) :
    forkTile μ p s b yp =
      prefixTile μ p (keyOf (delta s b).2) 31 0
        (firstIndex 31 0 (keyOf (delta s b).2) hlive) ym := by
  rw [first_prefix_receives]
  simp [forkTile, resetToken_live _ hlive, xp, xm, yp, zp]

#check station_fork_to_prefix
#print axioms station_fork_to_prefix

end Tile.Construction.Passes.Delay.StructuralRouteEntry

/-!
A serial route row cannot acquire a glue absent from its source incoming,
internal and final ports.  This structural face case split is the classifier
used to exclude unrelated DELAY roles from a receiver fibre.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.StructuralRoutePrefix

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Delay.StructuralSerialReceivers
