/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Subpath
import Mathlib.Tactic
import Tile.Geometry.Grid

/-!
# Finite polygonal curves in the real plane

First common real-plane layer for MRW20's finite binding-path embedding and
MW17 Definitions 2.8, 2.11, 2.12 / Observation 2.9.  There is deliberately no
Jordan or complement-component statement in this module.

`Plane` is `ℝ × ℝ`, rather than `EuclideanSpace ℝ (Fin 2)`.  Both types support
Mathlib's `Path` and affine-segment API, but the product carrier makes the
project's `Position 2 = Fin 2 → ℤ` coordinates and the later grid-incidence
arithmetic literal projections, with no basis/equivalence transport.

The list API represents a nonempty point list as `a :: rest`.  This avoids a
proof argument for `List.head`/`List.getLast`, treats a singleton by `Path.refl`,
and treats a two-point list by exactly one `Path.segment` (not a segment followed
by a constant half-path).

The present `polyPath` uses Mathlib's binary `Path.trans`.  Hence it has the
right orientation, endpoints, continuity, range, and injectivity under the
stated geometric intersection condition, but its time allocation is recursive
and dyadic, not MW17 Definition 2.8's equal `1 / k` allocation.  The paper's
affine formula is therefore proved below at the image/range level, piece by
piece.  An exact theorem at the paper's global time parameter requires a new
continuous reparameterisation (or a direct finite gluing proof); it is not
silently asserted here.
-/

namespace Tile
namespace Geometry
namespace RealPlane

open Set Function
open scoped unitInterval

abbrev Plane := ℝ × ℝ

/-- The scale-one real realization of a tile-lattice position. -/
def toReal (p : Position 2) : Plane := ((p 0 : ℝ), (p 1 : ℝ))

@[simp]
theorem toReal_first (p : Position 2) : (toReal p).1 = (p 0 : ℝ) := rfl

@[simp]
theorem toReal_second (p : Position 2) : (toReal p).2 = (p 1 : ℝ) := rfl

theorem toReal_injective : Function.Injective toReal := by
  intro p q h
  have hfirstReal := congrArg Prod.fst h
  have hsecondReal := congrArg Prod.snd h
  change (p 0 : ℝ) = (q 0 : ℝ) at hfirstReal
  change (p 1 : ℝ) = (q 1 : ℝ) at hsecondReal
  have hfirst : p 0 = q 0 := (Int.cast_inj (α := ℝ)).mp hfirstReal
  have hsecond : p 1 = q 1 := (Int.cast_inj (α := ℝ)).mp hsecondReal
  funext i
  refine Fin.cases hfirst ?_ i
  intro j
  refine Fin.cases hsecond ?_ j
  intro k
  exact Fin.elim0 k

/-- MW17 Definition 2.11: the affine segment from `a` to `b`, as a bundled path. -/
noncomputable def segmentPath (a b : Plane) : Path a b := Path.segment a b

@[simp]
theorem segmentPath_apply (a b : Plane) (t : unitInterval) :
    segmentPath a b t = AffineMap.lineMap a b (t : ℝ) := rfl

/-- The image of the segment path is the ordinary closed affine segment. -/
@[simp]
theorem range_segmentPath (a b : Plane) :
    Set.range (segmentPath a b) = segment ℝ a b := by
  simpa [segmentPath] using Path.range_segment a b

theorem segmentPath_injective {a b : Plane} (h : a ≠ b) :
    Function.Injective (segmentPath a b) := by
  simpa [segmentPath] using Path.segment_injective_of_ne h

/-! ## Nonempty lists, their last point, and point access -/

universe u v

/-- Last point of the nonempty list represented by `a :: rest`. -/
def lastPoint {α : Type u} (a : α) : List α → α
  | [] => a
  | b :: rest => lastPoint b rest

@[simp]
theorem lastPoint_nil {α : Type u} (a : α) : lastPoint a [] = a := rfl

@[simp]
theorem lastPoint_cons {α : Type u} (a b : α) (rest : List α) :
    lastPoint a (b :: rest) = lastPoint b rest := rfl

/-- Total access to `a :: rest`, constant at the final point after the end. -/
def vertexAt {α : Type u} (a : α) : List α → ℕ → α
  | [], _ => a
  | _ :: _, 0 => a
  | b :: rest, n + 1 => vertexAt b rest n

@[simp]
theorem vertexAt_zero {α : Type u} (a : α) (rest : List α) :
    vertexAt a rest 0 = a := by
  cases rest <;> rfl

@[simp]
theorem vertexAt_succ {α : Type u} (a b : α) (rest : List α) (n : ℕ) :
    vertexAt a (b :: rest) (n + 1) = vertexAt b rest n := rfl

@[simp]
theorem lastPoint_eq_vertexAt_length {α : Type u} (a : α) (rest : List α) :
    lastPoint a rest = vertexAt a rest rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
      simpa using ih (a := b)

@[simp]
theorem lastPoint_map {α : Type u} {β : Type v} (f : α → β) (a : α) (rest : List α) :
    lastPoint (f a) (rest.map f) = f (lastPoint a rest) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
      simpa using ih (a := b)

/-! ## A list of points as one path -/

/-- The geometric carrier of the nonempty point list `a :: rest`.
For a singleton this is `{a}`; otherwise it is the union of its consecutive
closed segments. -/
def polyCarrier (a : Plane) : List Plane → Set Plane
  | [] => {a}
  | [b] => segment ℝ a b
  | b :: c :: rest => segment ℝ a b ∪ polyCarrier b (c :: rest)

/-- A continuous path through the nonempty list `a :: rest`, in list order. -/
noncomputable def polyPath : (a : Plane) → (rest : List Plane) → Path a (lastPoint a rest)
  | a, [] => Path.refl a
  | a, [b] => segmentPath a b
  | a, b :: c :: rest => (segmentPath a b).trans (polyPath b (c :: rest))

@[simp]
theorem range_polyPath (a : Plane) :
    ∀ rest : List Plane, Set.range (polyPath a rest) = polyCarrier a rest
  | [] => by
      change Set.range (Path.refl a) = ({a} : Set Plane)
      exact Path.refl_range
  | [b] => by
      change Set.range (segmentPath a b) = segment ℝ a b
      exact range_segmentPath a b
  | b :: c :: rest => by
      change Set.range ((segmentPath a b).trans (polyPath b (c :: rest))) =
        segment ℝ a b ∪ polyCarrier b (c :: rest)
      rw [Path.trans_range, range_segmentPath, range_polyPath]

@[simp]
theorem polyPath_start (a : Plane) (rest : List Plane) :
    polyPath a rest 0 = a := (polyPath a rest).source

@[simp]
theorem polyPath_finish (a : Plane) (rest : List Plane) :
    polyPath a rest 1 = lastPoint a rest := (polyPath a rest).target

/-- The `i`-th consecutive closed segment of `a :: rest`. -/
def edgeSegment (a : Plane) (rest : List Plane) (i : ℕ) : Set Plane :=
  segment ℝ (vertexAt a rest i) (vertexAt a rest (i + 1))

/-- Every genuine edge segment is contained in the polygonal carrier. -/
theorem edgeSegment_subset_polyCarrier (a : Plane) :
    ∀ {rest : List Plane} {i : ℕ}, i < rest.length →
      edgeSegment a rest i ⊆ polyCarrier a rest
  | [], i, hi => by simp at hi
  | [b], i, hi => by
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst i
      simp [edgeSegment, vertexAt, polyCarrier]
  | b :: c :: rest, 0, _ => by
      intro x hx
      exact Or.inl (by simpa [edgeSegment, vertexAt] using hx)
  | b :: c :: rest, i + 1, hi => by
      have hi' : i < (c :: rest).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      intro x hx
      apply Or.inr
      apply edgeSegment_subset_polyCarrier b (rest := c :: rest) (i := i) hi'
      simpa [edgeSegment, vertexAt] using hx

/-- The affine expression printed by MRW20/MW17 on edge `i`, with local
parameter `u ∈ [0,1]`. -/
def printedPoint (a : Plane) (rest : List Plane) (i : ℕ) (u : ℝ) : Plane :=
  AffineMap.lineMap (vertexAt a rest i) (vertexAt a rest (i + 1)) u

/-- Every printed affine piece lies in the image of `polyPath`. -/
theorem printedPoint_mem_range (a : Plane) (rest : List Plane) {i : ℕ}
    (hi : i < rest.length) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    printedPoint a rest i u ∈ Set.range (polyPath a rest) := by
  rw [range_polyPath]
  apply edgeSegment_subset_polyCarrier a hi
  rw [edgeSegment, printedPoint, segment_eq_image_lineMap]
  exact ⟨u, hu, rfl⟩

/-- Floor-free form of the papers' formula on the interval
`i ≤ t < i+1`: the local coefficient is `t-i`.  This covers the half-open
clauses and leaves the final endpoint to `polyPath_finish`. -/
theorem printedFormulaPiece_mem_range (a : Plane) (rest : List Plane) {i : ℕ}
    (hi : i < rest.length) {t : ℝ}
    (hlo : (i : ℝ) ≤ t) (hhi : t < (i : ℝ) + 1) :
    AffineMap.lineMap (vertexAt a rest i) (vertexAt a rest (i + 1))
        (t - (i : ℝ)) ∈ Set.range (polyPath a rest) := by
  have hu : t - (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  simpa [printedPoint] using printedPoint_mem_range a rest hi hu

/-! ## Injectivity from exact segment-intersection data -/

private def leftParameter (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (s : ℝ), by
    constructor
    · linarith [s.2.1]
    · linarith⟩

private def rightParameter (s : unitInterval) (hs : ¬(s : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (s : ℝ) - 1, by
    constructor
    · have hs' : 1 / 2 < (s : ℝ) := lt_of_not_ge hs
      linarith
    · linarith [s.2.2]⟩

private theorem trans_apply_left
    {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c) (s : unitInterval)
    (hs : (s : ℝ) ≤ 1 / 2) :
    (γ.trans δ) s = γ (leftParameter s hs) := by
  rw [Path.trans_apply, dif_pos hs]
  apply congrArg γ
  apply Subtype.ext
  rfl

private theorem trans_apply_right
    {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c) (s : unitInterval)
    (hs : ¬(s : ℝ) ≤ 1 / 2) :
    (γ.trans δ) s = δ (rightParameter s hs) := by
  rw [Path.trans_apply, dif_neg hs]
  apply congrArg δ
  apply Subtype.ext
  rfl

/-- Concatenation of two injective paths is injective when their ranges meet
only at the matching endpoint. -/
theorem trans_injective_of_range_intersection
    {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c)
    (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (hinter : Set.range γ ∩ Set.range δ = ({b} : Set X)) :
    Function.Injective (γ.trans δ) := by
  intro s t hst
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [trans_apply_left γ δ s hs, trans_apply_left γ δ t ht] at hst
      have huv : leftParameter s hs = leftParameter t ht := hγ hst
      have hval := congrArg Subtype.val huv
      change 2 * (s : ℝ) = 2 * (t : ℝ) at hval
      apply Subtype.ext
      linarith
    · rw [trans_apply_left γ δ s hs, trans_apply_right γ δ t ht] at hst
      have hsingle : γ (leftParameter s hs) ∈ ({b} : Set X) := by
        rw [← hinter]
        exact ⟨⟨leftParameter s hs, rfl⟩, ⟨rightParameter t ht, hst.symm⟩⟩
      have hgb : γ (leftParameter s hs) = b := Set.mem_singleton_iff.mp hsingle
      have hdb : δ (rightParameter t ht) = b := hst.symm.trans hgb
      have hvt : rightParameter t ht = 0 := hδ (hdb.trans δ.source.symm)
      have hval := congrArg Subtype.val hvt
      change 2 * (t : ℝ) - 1 = 0 at hval
      exfalso
      apply ht
      linarith
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [trans_apply_right γ δ s hs, trans_apply_left γ δ t ht] at hst
      have hsingle : γ (leftParameter t ht) ∈ ({b} : Set X) := by
        rw [← hinter]
        exact ⟨⟨leftParameter t ht, rfl⟩, ⟨rightParameter s hs, hst⟩⟩
      have hgb : γ (leftParameter t ht) = b := Set.mem_singleton_iff.mp hsingle
      have hdb : δ (rightParameter s hs) = b := hst.trans hgb
      have hvs : rightParameter s hs = 0 := hδ (hdb.trans δ.source.symm)
      have hval := congrArg Subtype.val hvs
      change 2 * (s : ℝ) - 1 = 0 at hval
      exfalso
      apply hs
      linarith
    · rw [trans_apply_right γ δ s hs, trans_apply_right γ δ t ht] at hst
      have huv : rightParameter s hs = rightParameter t ht := hδ hst
      have hval := congrArg Subtype.val huv
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hval
      apply Subtype.ext
      linarith

/-- Recursive geometric condition saying that every first segment meets the
remaining polygonal path exactly at their common endpoint. -/
def SimplePolyline (a : Plane) : List Plane → Prop
  | [] => True
  | [b] => a ≠ b
  | b :: c :: rest =>
      a ≠ b ∧
      Set.range (segmentPath a b) ∩ Set.range (polyPath b (c :: rest)) = {b} ∧
      SimplePolyline b (c :: rest)

/-- A nontrivial polygonal path satisfying `SimplePolyline` is injective. -/
theorem polyPath_injective_of_simple (a : Plane) :
    ∀ rest : List Plane, rest ≠ [] → SimplePolyline a rest →
      Function.Injective (polyPath a rest)
  | [], hne, _ => False.elim (hne rfl)
  | [b], _, hsimple => by
      change a ≠ b at hsimple
      change Function.Injective (segmentPath a b)
      exact segmentPath_injective hsimple
  | b :: c :: rest, _, hsimple => by
      change
        a ≠ b ∧
          Set.range (segmentPath a b) ∩ Set.range (polyPath b (c :: rest)) =
            ({b} : Set Plane) ∧
          SimplePolyline b (c :: rest) at hsimple
      change Function.Injective ((segmentPath a b).trans (polyPath b (c :: rest)))
      exact
        trans_injective_of_range_intersection
          (segmentPath a b) (polyPath b (c :: rest))
          (segmentPath_injective hsimple.1)
          (polyPath_injective_of_simple b (c :: rest) (by simp) hsimple.2.2)
          hsimple.2.1

/-! ## MW17 Definition 2.8 / Observation 2.9 -/

/-- A finite family of curves with matching endpoints, concatenated as one
Mathlib path.  Matching is encoded by the dependent type of `pieces`. -/
noncomputable def concatenateCurves {n : ℕ} (point : Fin (n + 1) → Plane)
    (pieces : (i : Fin n) → Path (point i.castSucc) (point i.succ)) :
    Path (point 0) (point (Fin.last n)) :=
  Path.concat point pieces

/-- Observation 2.9: the endpoint-matched concatenation is continuous. -/
theorem concatenateCurves_continuous {n : ℕ} (point : Fin (n + 1) → Plane)
    (pieces : (i : Fin n) → Path (point i.castSucc) (point i.succ)) :
    Continuous (concatenateCurves point pieces) :=
  (concatenateCurves point pieces).continuous

/-- Concatenation of zero pieces is the constant path at the sole point. -/
@[simp]
theorem concatenateCurves_empty (point : Fin 1 → Plane)
    (pieces : (i : Fin 0) → Path (point i.castSucc) (point i.succ)) :
    concatenateCurves point pieces = Path.refl (point 0) := by
  simpa [concatenateCurves] using Path.concat_zero point pieces

/-- The segment-chain specialization of `concatenateCurves`. -/
noncomputable def indexedPolyPath {n : ℕ} (point : Fin (n + 1) → Plane) :
    Path (point 0) (point (Fin.last n)) :=
  concatenateCurves point fun i => segmentPath (point i.castSucc) (point i.succ)

/-! ## MW17 Definition 2.12 and the MRW20 finite binding-path embedding -/

/-- Canonical real embedding of the nonempty lattice list `a :: rest`. -/
noncomputable def canonicalEmbedding (a : Position 2) (rest : List (Position 2)) :
    Path (toReal a) (lastPoint (toReal a) (rest.map toReal)) :=
  polyPath (toReal a) (rest.map toReal)

@[simp]
theorem canonicalEmbedding_start (a : Position 2) (rest : List (Position 2)) :
    canonicalEmbedding a rest 0 = toReal a := by
  unfold canonicalEmbedding
  exact polyPath_start (toReal a) (rest.map toReal)

@[simp]
theorem canonicalEmbedding_finish (a : Position 2) (rest : List (Position 2)) :
    canonicalEmbedding a rest 1 = toReal (lastPoint a rest) := by
  unfold canonicalEmbedding
  rw [polyPath_finish, lastPoint_map]

@[simp]
theorem range_canonicalEmbedding (a : Position 2) (rest : List (Position 2)) :
    Set.range (canonicalEmbedding a rest) =
      polyCarrier (toReal a) (rest.map toReal) := by
  unfold canonicalEmbedding
  exact range_polyPath (toReal a) (rest.map toReal)

/-- Conditional endpoint of the injectivity layer: once the real segment
intersection condition is supplied, the lattice embedding is injective. -/
theorem canonicalEmbedding_injective_of_simple
    (a : Position 2) (rest : List (Position 2))
    (hne : rest ≠ [])
    (hsimple : SimplePolyline (toReal a) (rest.map toReal)) :
    Function.Injective (canonicalEmbedding a rest) := by
  simpa [canonicalEmbedding] using
    polyPath_injective_of_simple (toReal a) (rest.map toReal)
      (by simpa using hne) hsimple

/-- Data of the exact lattice hypothesis requested by the papers: at least one
edge, unit consecutive steps, and no repeated lattice vertex. -/
structure SimpleLatticePolyline where
  first : Position 2
  rest : List (Position 2)
  hasEdge : rest ≠ []
  chain : (first :: rest).IsChain Adjacent
  nodup : (first :: rest).Nodup

namespace SimpleLatticePolyline

noncomputable def embedding (P : SimpleLatticePolyline) :
    Path (toReal P.first) (lastPoint (toReal P.first) (P.rest.map toReal)) :=
  canonicalEmbedding P.first P.rest

/-- Vertex distinctness survives the lattice-to-real embedding. -/
theorem realPoints_nodup (P : SimpleLatticePolyline) :
    (toReal P.first :: P.rest.map toReal).Nodup := by
  simpa using P.nodup.map toReal_injective

/-- The final injection adapter, conditional on the missing unit-edge incidence theorem. -/
theorem embedding_injective_of_simple (P : SimpleLatticePolyline)
    (hsimple : SimplePolyline (toReal P.first) (P.rest.map toReal)) :
    Function.Injective P.embedding :=
  canonicalEmbedding_injective_of_simple P.first P.rest P.hasEdge hsimple

end SimpleLatticePolyline

/-!
Intentionally omitted from this repaired packet:

1. The requested unconditional theorem

   `SimpleLatticePolyline.embedding_injective`.

   Its exact missing input is a real-incidence lemma of the following form:

   *for two `Adjacent` lattice edges, an intersection of their real affine
   segments is either a common lattice endpoint or the two undirected edges are
   equal.*

   The current Tile/Mathlib tree has the discrete direction classification and
   the real affine-segment API, but no theorem connecting them.  Proving it
   requires canonicalising each `Direction 2` edge to horizontal/vertical form
   and discharging the parallel/perpendicular interval cases.  `chain` plus
   `nodup` then proves `SimplePolyline`, after which
   `embedding_injective_of_simple` closes the requested theorem.

2. A pointwise equality between `polyPath` at the paper's global rescaled time
   and `printedPoint` with `i = floor(t)`.  `Path.trans` and `Path.concat` use
   recursive half-interval allocation, whereas MW17 Definition 2.8 uses equal
   `1/k` intervals.  `printedFormulaPiece_mem_range` is the source-faithful
   image theorem, and `polyPath_finish` is the separate final-endpoint clause
   repairing MRW20-S36.  Exact clock equality needs a monotone surjective
   reparameterisation from equal subdivisions to the dyadic `Path.trans`
   schedule, or a direct finite `ContinuousOn` gluing construction.
-/

end RealPlane
end Geometry
end Tile
