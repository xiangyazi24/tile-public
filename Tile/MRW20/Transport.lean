/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Definitions
import Tile.ATAM.Transport2D

/-!
# SL4 for the MRW20 objects: fragility, pumpability, extent, and the eastward WLOG

MRW20 PLAN §4 row **SL4**, consumers nodes 13, 37, 39, 42–44; ledger S11 (Lemma 4.5's
"WLOG both up" is a whole-system mirror).  The system-level transport is
`Tile.ATAM.Transport2D`; this module applies it to the predicates of `MRW20/Definitions`
(B4 `FragilePath`, `FragileRay`; B10 `PumpsAt`, `Pumpable`, `RayPumpable`) and proves the
normalization used by the proof of Theorem 1.1 (mrw. 2424–2453; P8-2 Steps 3–6).

* `fragilePath_transport_iff`, `fragileRay_transport_iff`, `pumpsAt_transport_iff`,
  `pumpable_transport_iff`, `rayPumpable_transport_iff`: each predicate holds for
  `(g • S, g • P)` iff it holds for `(S, P)`, for every lattice symmetry `g` (rotations,
  reflections, translations).
* `ExtentAtLeast`, `RayExtentAtLeast`: coordinate extent along an axis, in the witness form
  frozen by P8-2 Step 10 (two occurrences whose coordinates differ by at least `H`; S16);
  `extentAtLeast_transport_iff`: axis `i` of the source is axis `perm i` of the image, so
  a quarter turn exchanges horizontal width and vertical height
  (`extentAtLeast_rotation_one`).
* `pumpable_of_prefix`, `fragilePath_of_prefix`: the SL5 lift used by Step 9.
* `EastCanonical`, `exists_eastCanonical`, `wlog_eastCanonical`: first boundary hit of the
  square of radius `M` around `P₀`, prefix through it, translation of `P₀` to the origin,
  and one of the four rotations sending the side hit to the east.  The result is a seed-
  anchored path in an image system with the same temperature, `|T|` and `|σ|`, whose last
  node is the only node on the column `x = M` while every other node lies strictly inside
  the square, and whose seed lies in the square of radius `R`.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D
open ATAM.Transport2D.LatticeSymmetry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Fragility and pumpability are transported -/

/-- Finite production from the seed, read through the inverse state map. -/
theorem finiteProduces_seed_unstate_iff (g : LatticeSymmetry d) (S : System d Label)
    (β : (g.system S).State) :
    S.FiniteProduces S.seedState (g.unstate S β) ↔
      (g.system S).FiniteProduces (g.system S).seedState β := by
  have h := g.finiteProduces_iff S S.seedState (g.unstate S β)
  rw [state_seedState, state_unstate] at h
  exact h.symm

/-- **SL4 (B4).** Fragility of a finite path is exactly invariant. -/
theorem fragilePath_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    FragilePath (g.system S) (g.path P) ↔ FragilePath S P := by
  constructor
  · rintro ⟨β, hβ, hc⟩
    refine ⟨g.unstate S β, (finiteProduces_seed_unstate_iff g S β).mpr hβ, ?_⟩
    apply (g.conflict_iff (g.unstate S β).1 P.nodes).mp
    have hc' : Conflict β.1 (P.nodes.map g.node) := hc
    simpa using hc'
  · rintro ⟨β, hβ, hc⟩
    refine ⟨g.state S β, ?_, ?_⟩
    · rw [← state_seedState]
      exact (g.finiteProduces_iff S S.seedState β).mpr hβ
    · exact (g.conflict_iff β.1 P.nodes).mpr hc

/-- **SL4 (B4).** Fragility of a ray is exactly invariant. -/
theorem fragileRay_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (R : TypedRay d S.glue.interactionLaw) :
    FragileRay (g.system S) (g.ray R) ↔ FragileRay S R := by
  constructor
  · rintro ⟨β, n, hβ, hc⟩
    refine ⟨g.unstate S β, n, (finiteProduces_seed_unstate_iff g S β).mpr hβ, ?_⟩
    apply (g.conflict_iff (g.unstate S β).1 (R.prefixPath n).nodes).mp
    have e : ((g.ray R).prefixPath n).nodes = (R.prefixPath n).nodes.map g.node := by
      simp only [TypedRay.prefixPath_nodes, List.map_map]
      rfl
    have hc' : Conflict β.1 ((g.ray R).prefixPath n).nodes := hc
    rw [e] at hc'
    simpa using hc'
  · rintro ⟨β, n, hβ, hc⟩
    refine ⟨g.state S β, n, ?_, ?_⟩
    · rw [← state_seedState]
      exact (g.finiteProduces_iff S S.seedState β).mpr hβ
    · have e : ((g.ray R).prefixPath n).nodes = (R.prefixPath n).nodes.map g.node := by
        simp only [TypedRay.prefixPath_nodes, List.map_map]
        rfl
      show Conflict (g.assembly β.1) ((g.ray R).prefixPath n).nodes
      rw [e]
      exact (g.conflict_iff β.1 (R.prefixPath n).nodes).mpr hc

/-- **SL4 (B10).** Pumping at `(i, j)` is exactly invariant, with the same indices; the
pumping vector is transported by the linear part. -/
theorem pumpsAt_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    PumpsAt (g.system S) (g.path P) i j hij (by simpa using hj) ↔ PumpsAt S P i j hij hj := by
  constructor
  · rintro ⟨parent, Q, hQ, hanch⟩
    refine ⟨g.symm.node parent, g.symm.ray Q, ?_, ?_⟩
    · funext n
      have h := (congrFun hQ n).trans (congrFun (g.path_pumpWord P i j hij hj) n)
      show g.symm.node (Q.node n) = _
      rw [h]
      simp only [symm_node_node]
    · have h := (g.rayAnchored_unstate_iff S (g.system S).seedState parent Q).mpr hanch
      have e : g.unstate S (g.system S).seedState = S.seedState := g.unstate_state S S.seedState
      rw [e] at h
      exact h
  · rintro ⟨parent, Q, hQ, hanch⟩
    refine ⟨g.node parent, g.ray Q, ?_, (g.rayAnchored_iff S S.seedState parent Q).mpr hanch⟩
    funext n
    refine Eq.trans ?_ (congrFun (g.path_pumpWord P i j hij hj) n).symm
    show g.node (Q.node n) = g.node (P.pumpWord i j hij hj n)
    rw [hQ]

/-- **SL4 (B10).** Pumpability of a finite path is exactly invariant. -/
theorem pumpable_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    Pumpable (g.system S) (g.path P) ↔ Pumpable S P := by
  constructor
  · rintro ⟨i, j, hij, hj, h⟩
    have hj' : j < P.nodes.length := by simpa using hj
    exact ⟨i, j, hij, hj', (pumpsAt_transport_iff g S P i j hij hj').mp h⟩
  · rintro ⟨i, j, hij, hj, h⟩
    exact ⟨i, j, hij, by simpa using hj, (pumpsAt_transport_iff g S P i j hij hj).mpr h⟩

/-- **SL4 (B10).** Pumpability of a ray is exactly invariant. -/
theorem rayPumpable_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (R : TypedRay d S.glue.interactionLaw) :
    RayPumpable (g.system S) (g.ray R) ↔ RayPumpable S R := by
  constructor
  · rintro ⟨j, h⟩
    have h' : Pumpable (g.system S) (((g.ray R).prefixPath j :
        TypedPath d S.glue.interactionLaw)) :=
      h
    rw [ray_prefixPath] at h'
    exact ⟨j, (pumpable_transport_iff g S _).mp h'⟩
  · rintro ⟨j, h⟩
    refine ⟨j, ?_⟩
    have h' := (pumpable_transport_iff g S _).mpr h
    show Pumpable (g.system S) (((g.ray R).prefixPath j : TypedPath d S.glue.interactionLaw))
    rw [ray_prefixPath]
    exact h'

/-- **SL4.** The conclusion of Theorem 1.1 is exactly invariant. -/
theorem pumpableOrFragile_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    (Pumpable (g.system S) (g.path P) ∨ FragilePath (g.system S) (g.path P)) ↔
      (Pumpable S P ∨ FragilePath S P) := by
  rw [pumpable_transport_iff, fragilePath_transport_iff]

/-! ## 2. Prefix lift (SL5, P8-2 Step 9) -/

/-- The pump word of a prefix that contains index `j` is the pump word of the path. -/
theorem pumpWord_take {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath d law)
    (n : ℕ) (hn : 0 < n) (i j : ℕ) (hij : i < j) (hj : j < (P.take n hn).nodes.length) :
    (P.take n hn).pumpWord i j hij hj =
      P.pumpWord i j hij (lt_of_lt_of_le hj (by simp)) := by
  funext m
  unfold TypedPath.pumpWord TypedPath.pumpVector
  simp only [TypedPath.take_nodes, List.getElem_take]

theorem pumpable_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : Pumpable S (P.take n hn)) : Pumpable S P := by
  rcases h with ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩
  refine ⟨i, j, hij, lt_of_lt_of_le hj (by simp), parent, Q, ?_, hanch⟩
  rw [hQ, pumpWord_take]

theorem fragilePath_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : FragilePath S (P.take n hn)) : FragilePath S P := by
  rcases h with ⟨β, hβ, hc⟩
  exact (fragilePath_of_subword S (P.take_subset n hn) hβ hc).2

/-! ## 3. Coordinate extent (S16) and its transport -/

/-- Coordinate extent along axis `i` at least `H` (PLAN §1.2, S16; witness form of P8-2
Step 10): two occurrences whose `i`-coordinates differ by at least `H`.  For a finite word
this is `max − min ≥ H`; for a ray it needs no attained extremum. -/
def ExtentAtLeast {PortState : Type*} (w : TypedWord d PortState) (i : Fin d) (H : ℤ) :
    Prop :=
  ∃ a ∈ w, ∃ b ∈ w, H ≤ |b.1 i - a.1 i|

/-- Ray form of `ExtentAtLeast`: two indices. -/
def RayExtentAtLeast {PortState : Type*} {law : Model.InteractionLaw PortState} (R : TypedRay d law)
    (i : Fin d) (H : ℤ) : Prop :=
  ∃ u v : ℕ, H ≤ |(R.node v).1 i - (R.node u).1 i|

/-- The coordinate differences along the image axis `perm i` are the source differences
along `i`, up to sign. -/
theorem abs_pos_sub_pos (g : LatticeSymmetry d) (p q : Position d) (i : Fin d) :
    |g.pos q (g.perm i) - g.pos p (g.perm i)| = |q i - p i| := by
  simp only [pos_apply, Equiv.symm_apply_apply]
  rw [show (g.sign (g.perm i)).coefficient * q i + g.shift (g.perm i) -
      ((g.sign (g.perm i)).coefficient * p i + g.shift (g.perm i)) =
      (g.sign (g.perm i)).coefficient * (q i - p i) by ring, abs_mul, abs_coefficient, one_mul]

/-- **SL4 (extent).** Extent along `i` of a word equals extent along `perm i` of its
image. -/
theorem extentAtLeast_transport_iff {PortState : Type*} (g : LatticeSymmetry d)
    (w : TypedWord d PortState) (i : Fin d) (H : ℤ) :
    ExtentAtLeast (w.map g.node) (g.perm i) H ↔ ExtentAtLeast w i H := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    refine ⟨a', ha', b', hb', ?_⟩
    rw [← abs_pos_sub_pos g a'.1 b'.1 i]
    exact h
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨g.node a, List.mem_map.mpr ⟨a, ha, rfl⟩, g.node b, List.mem_map.mpr ⟨b, hb, rfl⟩,
      ?_⟩
    show H ≤ |g.pos b.1 (g.perm i) - g.pos a.1 (g.perm i)|
    rw [abs_pos_sub_pos]
    exact h

/-- **SL4 (extent).** The quarter turn sends horizontal width to vertical height and
vertical height to horizontal width. -/
theorem extentAtLeast_rotation_one {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath 2 law) (H : ℤ) :
    (ExtentAtLeast ((rotation 1).path P).nodes 1 H ↔ ExtentAtLeast P.nodes 0 H) ∧
      (ExtentAtLeast ((rotation 1).path P).nodes 0 H ↔ ExtentAtLeast P.nodes 1 H) := by
  constructor
  · exact extentAtLeast_transport_iff (rotation 1) P.nodes 0 H
  · exact extentAtLeast_transport_iff (rotation 1) P.nodes 1 H

theorem rayExtentAtLeast_transport_iff (g : LatticeSymmetry d)
    {PortState : Type*} {law : Model.InteractionLaw PortState} (R : TypedRay d law) (i : Fin d)
        (H : ℤ) :
    RayExtentAtLeast (g.ray R) (g.perm i) H ↔ RayExtentAtLeast R i H := by
  unfold RayExtentAtLeast
  simp only [ray_node, node_fst, abs_pos_sub_pos]

/-- A ray extent witness is already a witness in one finite prefix (P8-2 Step 10). -/
theorem RayExtentAtLeast.prefixPath {PortState : Type*} {law : Model.InteractionLaw PortState}
    {R : TypedRay d law} {i : Fin d} {H : ℤ} (h : RayExtentAtLeast R i H) :
    ∃ N, ExtentAtLeast (R.prefixPath N).nodes i H := by
  rcases h with ⟨u, v, h⟩
  refine ⟨max u v, R.node u, ?_, R.node v, ?_, h⟩ <;>
    simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  · exact ⟨u, by omega, rfl⟩
  · exact ⟨v, by omega, rfl⟩

/-- Extent at least `2M − 1` along some axis puts a node at distance at least `M` from the
first node along that axis (P8-2 Step 3: a path inside the closed square of radius
`M − 1` has extent at most `2M − 2`). -/
theorem exists_far_of_extentAtLeast {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath d law) (i : Fin d) (M H : ℤ) (hH : 2 * M - 1 ≤ H)
    (h : ExtentAtLeast P.nodes i H) : ∃ n ∈ P.nodes, ∃ j, M ≤ |n.1 j - P.head.1 j| := by
  rcases h with ⟨a, ha, b, hb, hab⟩
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h1 := hcon a ha i
  have h2 := hcon b hb i
  rw [abs_lt] at h1 h2
  rw [le_abs] at hab
  omega

/-! ## 4. The eastward normal form (proof of Theorem 1.1, mrw. 2424–2453) -/

/-- **SL4 (node 37 normal form).**  `P` is in eastward normal form at radius `M` with seed
radius `R`: `P₀` at the origin, the last node on the east column `x = M` and off the
corners, every other node strictly inside the square of radius `M`, and the seed inside the
square of radius `R` (P8-2 Steps 3, 5). -/
structure EastCanonical (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (M R : ℤ) : Prop where
  head_origin : P.head.1 = 0
  last_east : P.last.1 0 = M
  last_inner : |P.last.1 1| < M
  inner : ∀ n ∈ P.nodes, n ≠ P.last → ∀ i, |n.1 i| < M
  seed_box : ∀ q ∈ S.seed.support, ∀ i, |q i| ≤ R

/-- In normal form the last node is the unique easternmost node of `P`. -/
theorem EastCanonical.lt_last {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {M R : ℤ} (h : EastCanonical S P M R) {n : Node 2 (GluePort Label)} (hn : n ∈ P.nodes)
    (hne : n ≠ P.last) : n.1 0 < P.last.1 0 := by
  have := h.inner n hn hne 0
  rw [abs_lt] at this
  rw [h.last_east]
  omega

/-- In normal form the last node is at least `M − R` east of every seed tile (Theorem 4.6's
distance hypothesis with `M = K + R`). -/
theorem EastCanonical.seed_margin {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {M R : ℤ} (h : EastCanonical S P M R) {q : Position 2} (hq : q ∈ S.seed.support) :
    M - R ≤ P.last.1 0 - q 0 := by
  have := h.seed_box q hq 0
  rw [abs_le] at this
  rw [h.last_east]
  omega

/-- First index whose node is at Chebyshev distance at least `M` from `P₀`, with the
unit-step facts of P8-2 Step 3: the hit is on exactly one axis `a`, at distance exactly `M`
with sign `s`, every earlier node is strictly inside. -/
theorem exists_firstHit {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath 2 law) (M : ℤ) (hM : 0 < M)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|) :
    ∃ b, ∃ hb : b < P.nodes.length, ∃ a : Fin 2, ∃ s : AxisSign,
      s.coefficient * ((P.nodes[b]).1 a - P.head.1 a) = M ∧
      (∀ j, j ≠ a → |(P.nodes[b]).1 j - P.head.1 j| < M) ∧
      ∀ k (hk : k < b), ∀ j, |(P.nodes[k]'(hk.trans hb)).1 j - P.head.1 j| < M := by
  rcases TypedWord.exists_firstIndex P.nodes (fun p => ∃ i, M ≤ |p i - P.head.1 i|) hfar with
    ⟨b, hb, hbq, hbefore⟩
  have hinside : ∀ k (hk : k < b), ∀ j,
      |(P.nodes[k]'(hk.trans hb)).1 j - P.head.1 j| < M := by
    intro k hk j
    have := hbefore k hk
    simp only [not_exists, not_le] at this
    exact this j
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      exfalso
      rcases hbq with ⟨i, hi⟩
      rw [TypedPath.head_eq_getElem] at hi
      simp at hi
      omega
    · exact ⟨b - 1, by omega⟩
  rcases P.chain.getElem t hb with ⟨e, hpos, -⟩
  have hprev := hinside t (Nat.lt_succ_self t)
  have hcoord : ∀ j, (P.nodes[t]'(by omega)).1 j =
      e.step j + (P.nodes[t + 1]).1 j := fun j => by
    have := congrFun hpos j
    simp only [Position.translate_apply] at this
    exact this.symm
  have hoff : ∀ j, j ≠ e.axis → (P.nodes[t + 1]).1 j = (P.nodes[t]'(by omega)).1 j := by
    intro j hj
    rw [hcoord j]
    simp [Direction.step, hj]
  rcases hbq with ⟨i, hi⟩
  have hia : i = e.axis := by
    by_contra hne
    have := hprev i
    rw [← hoff i hne] at this
    omega
  have hsv : e.step i = 1 ∨ e.step i = -1 := by
    rw [hia, Direction.step_axis]
    cases e.sign <;> simp [AxisSign.coefficient]
  have hle : |(P.nodes[t + 1]).1 i - P.head.1 i| ≤ M := by
    have h1 := hprev i
    rw [hcoord i, abs_lt] at h1
    rw [abs_le]
    rcases hsv with hs | hs <;> rw [hs] at h1 <;> constructor <;> omega
  have heq : |(P.nodes[t + 1]).1 i - P.head.1 i| = M := le_antisymm hle hi
  have hother : ∀ j, j ≠ i → |(P.nodes[t + 1]).1 j - P.head.1 j| < M := by
    intro j hj
    rw [hoff j (by rw [← hia]; exact hj)]
    exact hprev j
  by_cases hs : 0 ≤ (P.nodes[t + 1]).1 i - P.head.1 i
  · refine ⟨t + 1, hb, i, .positive, ?_, hother, hinside⟩
    rw [abs_of_nonneg hs] at heq
    simp only [AxisSign.coefficient, one_mul]
    exact heq
  · refine ⟨t + 1, hb, i, .negative, ?_, hother, hinside⟩
    rw [abs_of_neg (lt_of_not_ge hs)] at heq
    simp only [AxisSign.coefficient]
    linarith

/-- **SL4 (node 37 normalization, existence form).**  Let `P` be anchored at the seed of
`S`, let the seed lie in the square of radius `R` around `P₀`, and let some node of `P` be
at distance at least `M > 0` from `P₀` along some axis.  Then for some prefix length `n`,
translation `v` and rotation `k`, the rotated translated prefix is anchored at the seed of
the rotated translated system and is in eastward normal form `EastCanonical … M R`
(mrw. 2429–2447: first exit, rotate, translate; P8-2 Steps 3–6). -/
theorem exists_eastCanonical (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (parent : Node 2 (GluePort Label)) (hanch : SeedAnchored S parent P) (M R : ℤ)
    (hM : 0 < M) (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|) :
    ∃ n, ∃ hn : 0 < n, n ≤ P.nodes.length ∧ ∃ v : Position 2, ∃ k : Fin 4,
      SeedAnchored ((rotation k).system ((LatticeSymmetry.translation v).system S))
        ((rotation k).node ((LatticeSymmetry.translation v).node parent))
        ((rotation k).path ((LatticeSymmetry.translation v).path (P.take n hn))) ∧
      EastCanonical ((rotation k).system ((LatticeSymmetry.translation v).system S))
        ((rotation k).path ((LatticeSymmetry.translation v).path (P.take n hn))) M R := by
  rcases exists_firstHit P M hM hfar with ⟨b, hb, a, s, hhit, hother, hinside⟩
  refine ⟨b + 1, Nat.succ_pos b, hb, -P.head.1, toEast a s, ?_, ?_⟩
  · apply ((rotation (toEast a s)).seedAnchored_iff _ _ _).mpr
    apply ((LatticeSymmetry.translation (-P.head.1)).seedAnchored_iff _ _ _).mpr
    exact hanch.take (b + 1) (Nat.succ_pos b)
  · set Q := P.take (b + 1) (Nat.succ_pos b) with hQ
    set p0 := P.head.1 with hp0
    set h := LatticeSymmetry.translation (-p0) with hh
    set g := rotation (toEast a s) with hg
    have hgshift : g.shift = 0 := d4_shift _
    have hpos : ∀ x : Position 2, h.pos x = fun j => x j - p0 j := by
      intro x
      rw [hh, translation_pos]
      funext j
      simp only [Position.translate_apply, Pi.neg_apply]
      ring
    have habs : ∀ (x : Position 2) (i : Fin 2), |g.pos (h.pos x) i| =
        |x (g.perm.symm i) - p0 (g.perm.symm i)| := by
      intro x i
      rw [g.abs_pos_apply hgshift, hpos]
    have hzero : ∀ x : Position 2, g.pos (h.pos x) 0 = s.coefficient * (x a - p0 a) := by
      intro x
      rw [hg, rotation_toEast_pos_zero, hpos]
    have hone : g.perm.symm 1 ≠ a := rotation_toEast_perm_symm_one a s
    have hlastQ : Q.last = P.nodes[b] := by
      have := TypedPath.take_last P (b + 1) (Nat.succ_pos b) hb
      simpa [hQ] using this
    have hlast : (g.path (h.path Q)).last = g.node (h.node (P.nodes[b])) := by
      rw [path_last, path_last, hlastQ]
    have hhead : (g.path (h.path Q)).head = g.node (h.node P.head) := by
      rw [path_head, path_head, hQ, TypedPath.take_head]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (g.path (h.path Q)).head.1 = 0
      rw [hhead]
      simp only [node_fst]
      have h0 : h.pos P.head.1 = 0 := by
        rw [hpos]
        funext j
        simp [hp0]
      rw [h0]
      exact g.pos_zero hgshift
    · show (g.path (h.path Q)).last.1 0 = M
      rw [hlast]
      simp only [node_fst]
      rw [hzero]
      exact hhit
    · show |(g.path (h.path Q)).last.1 1| < M
      rw [hlast]
      simp only [node_fst]
      rw [habs]
      exact hother _ hone
    · intro n hn hne i
      have hn' : n ∈ (g.path (h.path Q)).nodes := hn
      have hne' : n ≠ (g.path (h.path Q)).last := hne
      rw [hlast] at hne'
      rw [path_nodes, path_nodes, hQ, TypedPath.take_nodes] at hn'
      rcases List.mem_map.mp hn' with ⟨m₁, hm₁, rfl⟩
      rcases List.mem_map.mp hm₁ with ⟨m, hm, rfl⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk
      rw [List.getElem_take] at hne'
      simp only [List.getElem_take, node_fst]
      have hkb : k < b := by
        by_contra hge
        have hkeq : k = b := by omega
        subst hkeq
        exact hne' rfl
      rw [habs]
      exact hinside k hkb _
    · intro q hq i
      have hq' : q ∈ (g.assembly (h.assembly S.seed)).support := hq
      rw [g.support_assembly, h.support_assembly] at hq'
      rcases hq' with ⟨q₁, ⟨q₀, hq₀, rfl⟩, rfl⟩
      rw [habs]
      exact hseed q₀ hq₀ _

/-- **SL4 (node 37 WLOG).**  To prove a property `Φ` of seed-anchored paths that is
invariant under translations and the four rotations (`hsymm` direction: from the image back
to the source) and lifts from prefixes, it suffices to prove it for paths in eastward
normal form `EastCanonical S' P' M R` in systems `S'` with the temperature, `|T|` and `|σ|`
of `S`.  Hypotheses on `P`: anchored at the seed, seed within radius `R` of `P₀`, some node
at distance at least `M > 0` from `P₀` (from extent `≥ 2M − 1`: `exists_far_of_extentAtLeast`).
Only rotations are used (no reflection), as in the paper. -/
theorem wlog_eastCanonical
    (Φ : (S : System 2 Label) → TypedPath 2 S.glue.interactionLaw → Prop)
    (htrans : ∀ (v : Position 2) (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      Φ ((LatticeSymmetry.translation v).system S) ((LatticeSymmetry.translation v).path P) →
        Φ S P)
    (hrot : ∀ (k : Fin 4) (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      Φ ((rotation k).system S) ((rotation k).path P) → Φ S P)
    (hprefix : ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) (n : ℕ)
      (hn : 0 < n), Φ S (P.take n hn) → Φ S P)
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (parent : Node 2 (GluePort Label)) (hanch : SeedAnchored S parent P) (M R : ℤ)
    (hM : 0 < M) (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|)
    (hcanon : ∀ (S' : System 2 Label) (P' : TypedPath 2 S'.glue.interactionLaw)
      (parent' : Node 2 (GluePort Label)),
      S'.temperature = S.temperature → S'.tileSet.card = S.tileSet.card →
      S'.seed.support.ncard = S.seed.support.ncard →
      SeedAnchored S' parent' P' → EastCanonical S' P' M R → Φ S' P') :
    Φ S P := by
  rcases exists_eastCanonical S P parent hanch M R hM hseed hfar with
    ⟨n, hn, -, v, k, hanch', hcanon'⟩
  apply hprefix S P n hn
  apply htrans v
  apply hrot k
  refine hcanon ((rotation k).system ((LatticeSymmetry.translation v).system S)) _ _ rfl ?_ ?_
    hanch' hcanon'
  · rw [card_tileSet_system, card_tileSet_system]
  · rw [ncard_seed_system, ncard_seed_system]

/-- **SL4 (node 37, the instance used by Theorem 1.1).**  "Pumpable or fragile" satisfies
the hypotheses of `wlog_eastCanonical` other than `hcanon`: it suffices to prove it in
eastward normal form. -/
theorem pumpableOrFragile_of_eastCanonical (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) (parent : Node 2 (GluePort Label))
    (hanch : SeedAnchored S parent P) (M R : ℤ) (hM : 0 < M)
    (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|)
    (hcanon : ∀ (S' : System 2 Label) (P' : TypedPath 2 S'.glue.interactionLaw)
      (parent' : Node 2 (GluePort Label)),
      S'.temperature = S.temperature → S'.tileSet.card = S.tileSet.card →
      S'.seed.support.ncard = S.seed.support.ncard →
      SeedAnchored S' parent' P' → EastCanonical S' P' M R →
      Pumpable S' P' ∨ FragilePath S' P') :
    Pumpable S P ∨ FragilePath S P :=
  wlog_eastCanonical (fun S P => Pumpable S P ∨ FragilePath S P)
    (fun _ S P h => (pumpableOrFragile_transport_iff _ S P).mp h)
    (fun _ S P h => (pumpableOrFragile_transport_iff _ S P).mp h)
    (fun S P n hn h => h.elim (fun h => Or.inl (pumpable_of_prefix S P n hn h))
      (fun h => Or.inr (fragilePath_of_prefix S P n hn h)))
    S P parent hanch M R hM hseed hfar hcanon

/-! ## 5. Non-vacuity -/

namespace Example

open ATAM.Paths.Example ATAM.Transport2D.Example

/-- The mirror `x ↦ −x` of the line. -/
def mirror1 : LatticeSymmetry 1 := ⟨Equiv.refl _, fun _ => .negative, 0⟩

/-- B10 example of `MRW20/Definitions` restated: `threePath` is pumpable in the line
system. -/
theorem threePath_pumpable : Pumpable lineSystem threePath := by
  rcases TypedPath.pumpWord_maximalPrefixOrRay lineSystem lineSystem_temperatureOne threePath
      threePath_anchored 0 1 (by decide) (by decide) ⟨0, AxisSign.negative⟩
      threePath_seam.1 threePath_seam.2 with
    ⟨r, hr, hbad, -⟩ | ⟨-, R, hR, hanch, -⟩
  · exfalso
    rcases hbad with hs | ⟨s, hs, hpos⟩
    · rw [threePath_pumpPos] at hs
      have hv : Configuration.Vacant lineSystem.seedState.1 (pt ((r : ℤ) + 1)) :=
        pt_vacant (by omega)
      rw [seedState_val] at hv
      exact hs hv
    · rw [threePath_pumpPos, threePath_pumpPos] at hpos
      have := pt_injective hpos
      omega
  · exact ⟨0, 1, by decide, by decide, seedNode, R, hR, hanch⟩

/-- The mirror image of the pumpable line path (growing west) is pumpable in the mirrored
system. -/
example : Pumpable (mirror1.system lineSystem) (mirror1.path threePath) :=
  (pumpable_transport_iff mirror1 lineSystem threePath).mpr threePath_pumpable

/-- B5 example restated: `mixedPath` is fragile in the two-type line system. -/
theorem mixedPath_fragile : FragilePath twoTypeSystem mixedPath := by
  rcases anchored_placementRun twoTypeSystem twoTypeSystem_temperatureOne twoPath₂_anchored with
    ⟨α, _, hprod, hplaced, _⟩
  have hα2 : α.1 (pt 2) = some lineTile := hplaced (pt 2, lineTile) (by simp [twoPath₂])
  exact fragilePath_of_conflict twoTypeSystem mixedPath hprod (z := (pt 2, halfTile))
    (by simp [mixedPath]) hα2 lineTile_ne_halfTile

/-- Fragility survives the mirror. -/
example : FragilePath (mirror1.system twoTypeSystem) (mirror1.path mixedPath) :=
  (fragilePath_transport_iff mirror1 twoTypeSystem mixedPath).mpr mixedPath_fragile

/-- The horizontal path `east3` has width two; its quarter-turn image has height two. -/
example : ExtentAtLeast ((rotation 1).path east3).nodes 1 2 := by
  refine ((extentAtLeast_rotation_one east3 2).1).mpr ⟨(pt2 1 0, allTile), ?_,
    (pt2 3 0, allTile), ?_, ?_⟩
  · simp [east3]
  · simp [east3]
  · simp [pt2]

/-- The vertical path `(0,1), (0,2), (0,3)` above the one-tile seed. -/
def north3 : TypedPath 2 ((rotation 1).system planeSystem).glue.interactionLaw :=
  (rotation 1).path east3

theorem north3_seedAnchored :
    SeedAnchored ((rotation 1).system planeSystem) (pt2 0 0, allTile) north3 := by
  have h := ((rotation 1).seedAnchored_iff planeSystem (pt2 0 0, allTile) east3).mpr
    east3_seedAnchored
  simpa [north3, node, rotation_one_pt2, tile_allTile] using h

/-- The eastward normal form is inhabited: the vertical path `north3` (it exits the square
of radius 2 around `P₀ = (0,1)` through its north side) is normalized by the theorem to a
seed-anchored path in `EastCanonical … 2 1`. -/
example : ∃ (S' : System 2 Unit) (P' : TypedPath 2 S'.glue.interactionLaw)
    (parent' : Node 2 (GluePort Unit)), SeedAnchored S' parent' P' ∧ EastCanonical S' P' 2 1 := by
  have hhead : north3.head.1 = pt2 0 1 := by
    simp [north3, east3, TypedPath.head, node, rotation_one_pt2]
  rcases exists_eastCanonical ((rotation 1).system planeSystem) north3 (pt2 0 0, allTile)
      north3_seedAnchored 2 1 (by norm_num)
      (by
        intro q hq i
        rw [hhead]
        have hq' : q ∈ ((rotation 1).assembly seedRaw).support := hq
        rw [support_assembly, seedRaw_support, Set.image_singleton,
          Set.mem_singleton_iff] at hq'
        subst hq'
        rw [rotation_one_pt2]
        fin_cases i <;> simp [pt2])
      ⟨(pt2 0 3, allTile), by simp [north3, east3, node, rotation_one_pt2, tile_allTile], 1,
        by rw [hhead]; simp [pt2]⟩ with
    ⟨n, hn, -, v, k, h1, h2⟩
  exact ⟨_, _, _, h1, h2⟩

end Example

end MRW20
end Tile
