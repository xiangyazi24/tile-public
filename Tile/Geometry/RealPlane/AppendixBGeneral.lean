/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.AppendixBClosure
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Appendix B at the full Definition 12 scope

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 109 theorems, axioms propext,
Classical.choice, Quot.sound. Source target: tile, commit 5fdac28c934d7bd9dad02ac4898cd8ad1a7b92e8.
the source analysis repairs the elaboration errors of the the source analysis draft.

The change of coordinates is x ↦ 2 (x - o). Unit paper segments are
subdivided once; half-unit paper segments are already unit grid edges.
The timed subdivision retains orientation without assuming a global
integral witness or constructing a new real-time order isomorphism.
-/

namespace Tile.Geometry.RealPlane

open Set Topology Planar
open Planar.TwoEndedCut.RealBridge
open scoped unitInterval

noncomputable section


/-! ## Positive affine normalization and finite unit-edge subdivision -/

def appendixBNormalize (o x : Plane) : Plane :=
  (2 * (x.1 - o.1), 2 * (x.2 - o.2))

theorem appendixBNormalize_injective (o : Plane) :
    Function.Injective (appendixBNormalize o) := by
  intro x y h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · change 2 * (x.1 - o.1) = 2 * (y.1 - o.1) at hx
    linarith
  · change 2 * (x.2 - o.2) = 2 * (y.2 - o.2) at hy
    linarith

theorem appendixBNormalize_lineMap (o a b : Plane) (t : ℝ) :
    appendixBNormalize o (AffineMap.lineMap a b t) =
      AffineMap.lineMap (appendixBNormalize o a)
        (appendixBNormalize o b) t := by
  apply Prod.ext <;>
    simp [appendixBNormalize, AffineMap.fst_lineMap,
      AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring

/-- One paper edge becomes one or two unit grid edges. -/
theorem appendixBShortStep_normalized
    (o a b : Plane) (hstep : AppendixBShortStep a b)
    {p : Planar.Point} (hp : appendixBNormalize o a = pointToReal p) :
    ∃ q : Planar.Point,
      appendixBNormalize o b = pointToReal q ∧
      (Planar.UnitStep p q ∨
        ∃ r : Planar.Point, Planar.UnitStep p r ∧
          Planar.UnitStep r q ∧
          pointToReal r =
            AffineMap.lineMap (pointToReal p) (pointToReal q) (1 / 2 : ℝ)) := by
  have hx : 2 * (a.1 - o.1) = (p.1 : ℝ) := congrArg Prod.fst hp
  have hy : 2 * (a.2 - o.2) = (p.2 : ℝ) := congrArg Prod.snd hp
  rcases hstep with ⟨ell, hell, hdir⟩
  rcases hell with rfl | rfl
  · rcases hdir with rfl | rfl | rfl | rfl
    · refine ⟨(p.1 + 2, p.2), ?_,
        Or.inr ⟨(p.1 + 1, p.2), ?_, ?_, ?_⟩⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
      · dsimp [Planar.UnitStep]; omega
      · apply Prod.ext <;>
          simp [pointToReal, AffineMap.fst_lineMap,
            AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring
    · refine ⟨(p.1 - 2, p.2), ?_,
        Or.inr ⟨(p.1 - 1, p.2), ?_, ?_, ?_⟩⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
      · dsimp [Planar.UnitStep]; omega
      · apply Prod.ext <;>
          simp [pointToReal, AffineMap.fst_lineMap,
            AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring
    · refine ⟨(p.1, p.2 + 2), ?_,
        Or.inr ⟨(p.1, p.2 + 1), ?_, ?_, ?_⟩⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
      · dsimp [Planar.UnitStep]; omega
      · apply Prod.ext <;>
          simp [pointToReal, AffineMap.fst_lineMap,
            AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring
    · refine ⟨(p.1, p.2 - 2), ?_,
        Or.inr ⟨(p.1, p.2 - 1), ?_, ?_, ?_⟩⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
      · dsimp [Planar.UnitStep]; omega
      · apply Prod.ext <;>
          simp [pointToReal, AffineMap.fst_lineMap,
            AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring
  · rcases hdir with rfl | rfl | rfl | rfl
    · refine ⟨(p.1 + 1, p.2), ?_, Or.inl ?_⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
    · refine ⟨(p.1 - 1, p.2), ?_, Or.inl ?_⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
    · refine ⟨(p.1, p.2 + 1), ?_, Or.inl ?_⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega
    · refine ⟨(p.1, p.2 - 1), ?_, Or.inl ?_⟩
      · apply Prod.ext <;> simp [appendixBNormalize, pointToReal] <;> linarith
      · dsimp [Planar.UnitStep]; omega

abbrev AppendixBTimedVertex := ℝ × Planar.Point

def AppendixBTimedEdge (f : ℝ → Plane)
    (a b : AppendixBTimedVertex) : Prop :=
  a.1 < b.1 ∧
    Planar.UnitStep a.2 b.2 ∧
    f a.1 = pointToReal a.2 ∧
    f b.1 = pointToReal b.2 ∧
    (∀ t : ℝ, a.1 ≤ t → t ≤ b.1 →
      f t = AffineMap.lineMap (pointToReal a.2) (pointToReal b.2)
        ((t - a.1) / (b.1 - a.1)))

theorem appendixBTimedEdge_of_formula
    {f : ℝ → Plane} {s t : ℝ} {p q : Planar.Point}
    (hst : s < t) (hpq : Planar.UnitStep p q)
    (hformula : ∀ r : ℝ, s ≤ r → r ≤ t →
      f r = AffineMap.lineMap (pointToReal p) (pointToReal q)
        ((r - s) / (t - s))) :
    AppendixBTimedEdge f (s, p) (t, q) := by
  refine ⟨hst, hpq, ?_, ?_, hformula⟩
  · simpa only [sub_self, zero_div, AffineMap.lineMap_apply_zero] using
      hformula s le_rfl hst.le
  · simpa only [div_self (sub_ne_zero.mpr (ne_of_gt hst)),
      AffineMap.lineMap_apply_one] using hformula t hst.le le_rfl

theorem appendixBTimedEdge_image_interval
    {f : ℝ → Plane} {a b : AppendixBTimedVertex}
    (h : AppendixBTimedEdge f a b) :
    f '' Set.Icc a.1 b.1 =
      segment ℝ (pointToReal a.2) (pointToReal b.2) := by
  have hpos : 0 < b.1 - a.1 := sub_pos.mpr h.1
  apply Set.Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    rw [h.2.2.2.2 t ht.1 ht.2, segment_eq_image_lineMap]
    refine ⟨(t - a.1) / (b.1 - a.1), ⟨?_, ?_⟩, rfl⟩
    · exact div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    · apply (div_le_one hpos).mpr
      linarith [ht.2]
  · intro x hx
    rw [segment_eq_image_lineMap] at hx
    rcases hx with ⟨u, hu, rfl⟩
    let t : ℝ := a.1 + u * (b.1 - a.1)
    have hlo : 0 ≤ u * (b.1 - a.1) := mul_nonneg hu.1 hpos.le
    have hhi : u * (b.1 - a.1) ≤ b.1 - a.1 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 hpos.le
    have ht : t ∈ Set.Icc a.1 b.1 := by
      dsimp [t]
      constructor <;> linarith
    refine ⟨t, ht, ?_⟩
    rw [h.2.2.2.2 t ht.1 ht.2]
    congr 1
    apply (div_eq_iff (ne_of_gt hpos)).mpr
    dsimp [t]
    ring

theorem appendixB_timed_chain_of_subdivision
    {f : ℝ → Plane} {s : ℝ} {p q : Planar.Point}
    (hsub : Planar.UnitStep p q ∨
      ∃ r : Planar.Point, Planar.UnitStep p r ∧
        Planar.UnitStep r q ∧
        pointToReal r =
          AffineMap.lineMap (pointToReal p) (pointToReal q) (1 / 2 : ℝ))
    (hformula : ∀ t : ℝ, s ≤ t → t ≤ s + 1 →
      f t = AffineMap.lineMap (pointToReal p) (pointToReal q) (t - s)) :
    Relation.ReflTransGen (AppendixBTimedEdge f) (s, p) (s + 1, q) := by
  rcases hsub with hpq | ⟨r, hpr, hrq, hr⟩
  · apply Relation.ReflTransGen.tail Relation.ReflTransGen.refl
    apply appendixBTimedEdge_of_formula (by linarith) hpq
    intro t hlo hhi
    simpa only [show s + 1 - s = 1 by ring, div_one] using
      hformula t hlo hhi
  · have hleft : AppendixBTimedEdge f (s, p) (s + (1 / 2 : ℝ), r) := by
      apply appendixBTimedEdge_of_formula (by linarith) hpr
      intro t hlo hhi
      rw [hformula t hlo (by linarith), hr]
      rw [show s + (1 / 2 : ℝ) - s = (1 / 2 : ℝ) by ring]
      apply Prod.ext <;>
        simp only [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
          AffineMap.lineMap_apply_ring] <;> ring
    have hright : AppendixBTimedEdge f (s + (1 / 2 : ℝ), r) (s + 1, q) := by
      apply appendixBTimedEdge_of_formula (by linarith) hrq
      intro t hlo hhi
      rw [hformula t (by linarith) hhi, hr]
      rw [show s + 1 - (s + (1 / 2 : ℝ)) = (1 / 2 : ℝ) by ring]
      apply Prod.ext <;>
        simp only [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
          AffineMap.lineMap_apply_ring] <;> ring
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail Relation.ReflTransGen.refl hleft) hright

theorem appendixB_normalized_timed_chain
    (c : ℝ → Plane) (e : ℝ ≃o ℝ) (m : ℕ) (v : ℕ → Plane)
    (hstep : ∀ i < m, AppendixBShortStep (v i) (v (i + 1)))
    (hpiece : ∀ i < m, ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ (i : ℝ) + 1 →
      c (e t) =
        AffineMap.lineMap (v i) (v (i + 1)) (t - (i : ℝ))) :
    ∃ q : Planar.Point,
      appendixBNormalize (v 0) (v m) = pointToReal q ∧
      Relation.ReflTransGen
        (AppendixBTimedEdge
          (fun t => appendixBNormalize (v 0) (c (e t))))
        (0, (0, 0)) ((m : ℝ), q) := by
  let f : ℝ → Plane := fun t => appendixBNormalize (v 0) (c (e t))
  have hchain : ∀ n ≤ m, ∃ q : Planar.Point,
      appendixBNormalize (v 0) (v n) = pointToReal q ∧
      Relation.ReflTransGen (AppendixBTimedEdge f)
        (0, (0, 0)) ((n : ℝ), q) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨(0, 0), ?_, ?_⟩
        · simp [appendixBNormalize, pointToReal]
        · simpa only [Nat.cast_zero] using
            (Relation.ReflTransGen.refl :
              Relation.ReflTransGen (AppendixBTimedEdge f)
                ((0 : ℝ), ((0, 0) : Planar.Point))
                ((0 : ℝ), ((0, 0) : Planar.Point)))
    | succ n ih =>
        intro hn
        obtain ⟨p, hp, hprev⟩ := ih (by omega)
        obtain ⟨q, hq, hsub⟩ :=
          appendixBShortStep_normalized (v 0) (v n) (v (n + 1))
            (hstep n (by omega)) hp
        have hformula : ∀ t : ℝ, (n : ℝ) ≤ t → t ≤ (n : ℝ) + 1 →
            f t = AffineMap.lineMap (pointToReal p) (pointToReal q)
              (t - (n : ℝ)) := by
          intro t hlo hhi
          change appendixBNormalize (v 0) (c (e t)) = _
          rw [hpiece n (by omega) t hlo hhi,
            appendixBNormalize_lineMap, hp, hq]
        have hext : Relation.ReflTransGen (AppendixBTimedEdge f)
            ((n : ℝ), p) ((n : ℝ) + 1, q) :=
          appendixB_timed_chain_of_subdivision hsub hformula
        refine ⟨q, hq, ?_⟩
        simpa only [Nat.cast_succ] using hprev.trans hext
  exact hchain m le_rfl

theorem simpleInfiniteAlmostVertical_normalized_data
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    ∃ (o : Plane) (e : ℝ ≃o ℝ) (m : ℕ)
      (p : Planar.Point) (rest : List AppendixBTimedVertex),
      Function.Injective (fun t => appendixBNormalize o (c (e t))) ∧
      List.IsChain
        (AppendixBTimedEdge (fun t => appendixBNormalize o (c (e t))))
        ((0, (0, 0)) :: rest) ∧
      (((0, (0, 0)) :: rest).getLast (by simp)) = ((m : ℝ), p) ∧
      (∀ t : ℝ, t ≤ 0 →
        appendixBNormalize o (c (e t)) = (0, 2 * t)) ∧
      (∀ t : ℝ, (m : ℝ) ≤ t →
        appendixBNormalize o (c (e t)) =
          ((p.1 : ℝ), (p.2 : ℝ) + 2 * (t - (m : ℝ)))) := by
  rcases hc with ⟨_, hinj, e, m, v, hstep, hsouth, hpiece, hnorth⟩
  obtain ⟨p, hp, hchain⟩ :=
    appendixB_normalized_timed_chain c e m v hstep hpiece
  obtain ⟨rest, hlist, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hchain
  refine ⟨v 0, e, m, p, rest, ?_, hlist, hlast, ?_, ?_⟩
  · intro s t h
    exact e.injective (hinj (appendixBNormalize_injective (v 0) h))
  · intro t ht
    rw [hsouth t ht]
    apply Prod.ext <;> simp [appendixBNormalize] <;> ring
  · intro t ht
    have hx : 2 * ((v m).1 - (v 0).1) = (p.1 : ℝ) :=
      congrArg Prod.fst hp
    have hy : 2 * ((v m).2 - (v 0).2) = (p.2 : ℝ) :=
      congrArg Prod.snd hp
    rw [hnorth t ht]
    apply Prod.ext
    · exact hx
    · change 2 * ((v m).2 + (t - (m : ℝ)) - (v 0).2) =
        (p.2 : ℝ) + 2 * (t - (m : ℝ))
      linarith


/-- A finite ordered subdivision, retaining the original real clock. -/
structure AppendixBTimedSpine (f : ℝ → Plane) where
  first : AppendixBTimedVertex
  rest : List AppendixBTimedVertex
  chain : (first :: rest).IsChain (AppendixBTimedEdge f)
  first_on : f first.1 = pointToReal first.2

namespace AppendixBTimedSpine

variable {f : ℝ → Plane} (D : AppendixBTimedSpine f)

def nodes : List AppendixBTimedVertex := D.first :: D.rest
def len : ℕ := D.rest.length
def node (i : ℕ) : AppendixBTimedVertex := D.nodes.getD i D.first
def last : AppendixBTimedVertex := D.nodes.getLast (by simp [nodes])

theorem node_eq (i : ℕ) (hi : i ≤ D.len) :
    D.node i = D.nodes[i]'(by simpa [nodes, len] using Nat.lt_succ_of_le hi) := by
  unfold node
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [nodes, len] using Nat.lt_succ_of_le hi),
    Option.getD_some]

@[simp] theorem node_zero : D.node 0 = D.first := by
  simp [node, nodes]

@[simp] theorem node_last : D.node D.len = D.last := by
  rw [D.node_eq D.len le_rfl]
  simp [last, List.getLast_eq_getElem, nodes, len]

theorem node_mem (i : ℕ) (hi : i ≤ D.len) : D.node i ∈ D.nodes := by
  rw [D.node_eq i hi]
  exact List.getElem_mem _

theorem on_curve (a : AppendixBTimedVertex) (ha : a ∈ D.nodes) :
    f a.1 = pointToReal a.2 := by
  refine List.IsChain.induction
    (fun a : AppendixBTimedVertex => f a.1 = pointToReal a.2)
    D.nodes D.chain ?_ ?_ a ha
  · intro x y hxy hx
    exact hxy.2.2.2.1
  · intro hne
    change f D.first.1 = pointToReal D.first.2
    exact D.first_on

theorem node_on (i : ℕ) (hi : i ≤ D.len) :
    f (D.node i).1 = pointToReal (D.node i).2 :=
  D.on_curve (D.node i) (D.node_mem i hi)

theorem time_bounds (a : AppendixBTimedVertex) (ha : a ∈ D.nodes) :
    D.first.1 ≤ a.1 ∧ a.1 ≤ D.last.1 := by
  constructor
  · refine List.IsChain.induction
      (fun a : AppendixBTimedVertex => D.first.1 ≤ a.1)
      D.nodes D.chain ?_ ?_ a ha
    · intro x y hxy hx
      exact hx.trans hxy.1.le
    · intro hne
      change D.first.1 ≤ D.first.1
      exact le_rfl
  · refine List.IsChain.backwards_induction
      (fun a : AppendixBTimedVertex => a.1 ≤ D.last.1)
      D.nodes D.chain ?_ ?_ a ha
    · intro x y hxy hy
      exact hxy.1.le.trans hy
    · intro hne
      change D.last.1 ≤ D.last.1
      exact le_rfl

theorem edge (i : ℕ) (hi : i < D.len) :
    AppendixBTimedEdge f (D.node i) (D.node (i + 1)) := by
  rw [D.node_eq i hi.le, D.node_eq (i + 1) (by omega)]
  exact D.chain.getElem i (by simpa [nodes, len] using Nat.succ_lt_succ hi)

def core (hinj : Function.Injective f) : Planar.MicroPath where
  vertices := D.nodes.map (fun a => appendixBGridPosition a.2)
  ne_nil := by simp [nodes]
  chain := by
    rw [List.isChain_map]
    refine D.chain.imp ?_
    intro a b hab
    exact Planar.unitStep_ofPosition_iff.mp
      (by simpa only [ofPosition_appendixBGridPosition] using hab.2.1)
  nodup := by
    have hc : (D.nodes.map Prod.fst).IsChain (· < ·) := by
      rw [List.isChain_map]
      refine D.chain.imp ?_
      intro a b hab
      exact hab.1
    have hn : (D.nodes.map Prod.fst).Nodup := by
      change (D.nodes.map Prod.fst).Pairwise (· ≠ ·)
      have hne : ∀ {a b : ℝ}, a < b → a ≠ b := by
        intro a b hab
        exact ne_of_lt hab
      exact (List.isChain_iff_pairwise.mp hc).imp hne
    refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst hn)
    intro a ha b hb hab
    have hp : a.2 = b.2 := by
      simpa only [ofPosition_appendixBGridPosition] using
        congrArg Planar.Point.ofPosition hab
    have ht : a.1 = b.1 :=
      hinj ((D.on_curve a ha).trans
        ((congrArg pointToReal hp).trans (D.on_curve b hb).symm))
    exact Prod.ext ht hp

@[simp] theorem core_len (hinj : Function.Injective f) :
    (D.core hinj).len = D.len := by
  simp [core, Planar.MicroPath.len, nodes, len]

theorem core_pt (hinj : Function.Injective f) (i : ℕ) (hi : i ≤ D.len) :
    (D.core hinj).pt i = (D.node i).2 := by
  have hinodes : i < D.nodes.length := by
    simpa [nodes, len] using Nat.lt_succ_of_le hi
  have himap :
      i < (D.nodes.map
        (fun a : AppendixBTimedVertex => appendixBGridPosition a.2)).length := by
    simpa only [List.length_map] using hinodes
  have hil : i < (D.core hinj).vertices.length := by
    simpa only [core] using himap
  have hmap :
      (D.nodes.map
        (fun a : AppendixBTimedVertex => appendixBGridPosition a.2))[i]'himap =
        appendixBGridPosition (D.nodes[i]'hinodes).2 :=
    List.getElem_map
      (fun a : AppendixBTimedVertex => appendixBGridPosition a.2)
      (l := D.nodes) (i := i) (h := himap)
  have hv :
      (D.core hinj).vertexAt i =
        appendixBGridPosition (D.nodes[i]'hinodes).2 := by
    calc
      (D.core hinj).vertexAt i =
          (D.core hinj).vertices[i]'hil :=
        (D.core hinj).vertexAt_eq hil
      _ = (D.nodes.map
          (fun a : AppendixBTimedVertex => appendixBGridPosition a.2))[i]'himap :=
        rfl
      _ = appendixBGridPosition (D.nodes[i]'hinodes).2 := hmap
  change Planar.Point.ofPosition ((D.core hinj).vertexAt i) = (D.node i).2
  calc
    Planar.Point.ofPosition ((D.core hinj).vertexAt i) =
        Planar.Point.ofPosition
          (appendixBGridPosition (D.nodes[i]'hinodes).2) :=
      congrArg Planar.Point.ofPosition hv
    _ = (D.nodes[i]'hinodes).2 :=
      ofPosition_appendixBGridPosition _
    _ = (D.node i).2 :=
      congrArg Prod.snd (D.node_eq i hi).symm

theorem core_first (hinj : Function.Injective f) :
    (D.core hinj).pt 0 = D.first.2 := by
  rw [D.core_pt hinj 0 (Nat.zero_le _), D.node_zero]

theorem core_last (hinj : Function.Injective f) :
    (D.core hinj).pt (D.core hinj).len = D.last.2 := by
  rw [D.core_len hinj, D.core_pt hinj D.len le_rfl, D.node_last]

theorem start_clear
    (hinj : Function.Injective f)
    (hsouth : ∀ t : ℝ, t ≤ D.first.1 →
      f t = ((D.first.2.1 : ℝ),
        (D.first.2.2 : ℝ) + 2 * (t - D.first.1)))
    (i : ℕ) (hi : i ≤ D.len)
    (hx : (D.node i).2.1 = D.first.2.1) :
    (-1 : ℤ) * ((D.node i).2.2 - D.first.2.2) ≤ 0 := by
  by_contra hbad
  have hy : (D.node i).2.2 < D.first.2.2 := by omega
  have hyR : ((D.node i).2.2 : ℝ) < (D.first.2.2 : ℝ) := by
    exact_mod_cast hy
  let t : ℝ := D.first.1 +
    (((D.node i).2.2 : ℝ) - (D.first.2.2 : ℝ)) / 2
  have ht : t ≤ D.first.1 := by dsimp [t]; linarith
  have heq : f t = f (D.node i).1 := by
    rw [hsouth t ht, D.node_on i hi]
    apply Prod.ext
    · change (D.first.2.1 : ℝ) = ((D.node i).2.1 : ℝ)
      exact_mod_cast hx.symm
    · change (D.first.2.2 : ℝ) + 2 * (t - D.first.1) =
        ((D.node i).2.2 : ℝ)
      dsimp [t]
      ring
  have heqt := hinj heq
  have hlow := (D.time_bounds (D.node i) (D.node_mem i hi)).1
  dsimp [t] at heqt
  linarith

theorem end_clear
    (hinj : Function.Injective f)
    (hnorth : ∀ t : ℝ, D.last.1 ≤ t →
      f t = ((D.last.2.1 : ℝ),
        (D.last.2.2 : ℝ) + 2 * (t - D.last.1)))
    (i : ℕ) (hi : i ≤ D.len)
    (hx : (D.node i).2.1 = D.last.2.1) :
    (1 : ℤ) * ((D.node i).2.2 - D.last.2.2) ≤ 0 := by
  by_contra hbad
  have hy : D.last.2.2 < (D.node i).2.2 := by omega
  have hyR : (D.last.2.2 : ℝ) < ((D.node i).2.2 : ℝ) := by
    exact_mod_cast hy
  let t : ℝ := D.last.1 +
    (((D.node i).2.2 : ℝ) - (D.last.2.2 : ℝ)) / 2
  have ht : D.last.1 ≤ t := by dsimp [t]; linarith
  have heq : f t = f (D.node i).1 := by
    rw [hnorth t ht, D.node_on i hi]
    apply Prod.ext
    · change (D.last.2.1 : ℝ) = ((D.node i).2.1 : ℝ)
      exact_mod_cast hx.symm
    · change (D.last.2.2 : ℝ) + 2 * (t - D.last.1) =
        ((D.node i).2.2 : ℝ)
      dsimp [t]
      ring
  have heqt := hinj heq
  have hhigh := (D.time_bounds (D.node i) (D.node_mem i hi)).2
  dsimp [t] at heqt
  linarith

def toCut
    (hinj : Function.Injective f)
    (hsouth : ∀ t : ℝ, t ≤ D.first.1 →
      f t = ((D.first.2.1 : ℝ),
        (D.first.2.2 : ℝ) + 2 * (t - D.first.1)))
    (hnorth : ∀ t : ℝ, D.last.1 ≤ t →
      f t = ((D.last.2.1 : ℝ),
        (D.last.2.2 : ℝ) + 2 * (t - D.last.1))) : Planar.TwoEndedCut where
  core := D.core hinj
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro i hi hx
    have hi' : i ≤ D.len := by simpa only [D.core_len hinj] using hi
    have hx' : (D.node i).2.1 = D.first.2.1 := by
      simpa only [D.core_pt hinj i hi', D.core_first hinj] using hx
    simpa only [AxisSign.coefficient, D.core_pt hinj i hi', D.core_first hinj] using
      D.start_clear hinj hsouth i hi' hx'
  end_clear := by
    intro i hi hx
    have hi' : i ≤ D.len := by simpa only [D.core_len hinj] using hi
    have hx' : (D.node i).2.1 = D.last.2.1 := by
      simpa only [D.core_pt hinj i hi', D.core_last hinj] using hx
    simpa only [AxisSign.coefficient, D.core_pt hinj i hi', D.core_last hinj] using
      D.end_clear hinj hnorth i hi' hx'
  nondegenerate := by
    intro _ h
    cases h

end AppendixBTimedSpine

/-- Adjacent closed intervals cover the interval between the endpoints. -/
theorem appendixB_index_interval
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ) (hlo : a 0 ≤ t) :
    t ≤ a n →
      t = a 0 ∨ ∃ i, i < n ∧ a i ≤ t ∧ t ≤ a (i + 1) := by
  induction n with
  | zero =>
      intro hhi
      exact Or.inl (le_antisymm hhi hlo)
  | succ n ih =>
      intro hhi
      by_cases ht : t ≤ a n
      · rcases ih ht with h | ⟨i, hi, ha, hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, ha, hb⟩
      · exact Or.inr ⟨n, by omega, (lt_of_not_ge ht).le, hhi⟩

namespace AppendixBTimedSpine

variable {f : ℝ → Plane} (D : AppendixBTimedSpine f)

theorem range_eq
    (hinj : Function.Injective f)
    (hsouth : ∀ t : ℝ, t ≤ D.first.1 →
      f t = ((D.first.2.1 : ℝ),
        (D.first.2.2 : ℝ) + 2 * (t - D.first.1)))
    (hnorth : ∀ t : ℝ, D.last.1 ≤ t →
      f t = ((D.last.2.1 : ℝ),
        (D.last.2.2 : ℝ) + 2 * (t - D.last.1))) :
    Set.range f = realCarrier (D.toCut hinj hsouth hnorth) := by
  let κ := D.toCut hinj hsouth hnorth
  have hm : κ.m = D.len := D.core_len hinj
  have hfirst : κ.core.pt 0 = D.first.2 := D.core_first hinj
  have hlast : κ.core.pt κ.m = D.last.2 := D.core_last hinj
  have hpt : ∀ i, i ≤ D.len → κ.core.pt i = (D.node i).2 := D.core_pt hinj
  have hdlo : κ.d0 = .negative := rfl
  have hdhi : κ.d1 = .positive := rfl
  have hsignSouth : (κ.d0.coefficient : ℝ) = -1 := by
    rw [hdlo]
    norm_num [AxisSign.coefficient]
  have hsignNorth : (κ.d1.coefficient : ℝ) = 1 := by
    rw [hdhi]
    norm_num [AxisSign.coefficient]
  change Set.range f = realCarrier κ
  rw [realCarrier_eq_geometricCarrier]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    by_cases hs : t ≤ D.first.1
    · left; left
      change (f t).1 = ((κ.core.pt 0).1 : ℝ) ∧
        0 ≤ (κ.d0.coefficient : ℝ) *
          ((f t).2 - ((κ.core.pt 0).2 : ℝ))
      rw [hsignSouth, hfirst, hsouth t hs]
      constructor
      · rfl
      · dsimp
        linarith
    · by_cases hn : D.last.1 ≤ t
      · right
        change (f t).1 = ((κ.core.pt κ.m).1 : ℝ) ∧
          0 ≤ (κ.d1.coefficient : ℝ) *
            ((f t).2 - ((κ.core.pt κ.m).2 : ℝ))
        rw [hsignNorth, hlast, hnorth t hn]
        constructor
        · rfl
        · dsimp
          linarith
      · have hlo : (D.node 0).1 ≤ t := by
          rw [D.node_zero]
          exact (lt_of_not_ge hs).le
        have hhi : t ≤ (D.node D.len).1 := by
          rw [D.node_last]
          exact (lt_of_not_ge hn).le
        rcases appendixB_index_interval (fun i => (D.node i).1)
            D.len t hlo hhi with heq | ⟨i, hi, ha, hb⟩
        · rw [D.node_zero] at heq
          exact (hs (le_of_eq heq)).elim
        · left; right
          refine Set.mem_iUnion.mpr ⟨⟨i, by simpa only [hm] using hi⟩, ?_⟩
          rw [hpt i hi.le, hpt (i + 1) (by omega)]
          have he := D.edge i hi
          rw [he.2.2.2.2 t ha hb, segment_eq_image_lineMap]
          refine ⟨(t - (D.node i).1) /
            ((D.node (i + 1)).1 - (D.node i).1), ⟨?_, ?_⟩, rfl⟩
          · exact div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr he.1).le
          · apply (div_le_one (sub_pos.mpr he.1)).mpr
            linarith
  · rintro ((hs | hc) | hn)
    · change x.1 = ((κ.core.pt 0).1 : ℝ) ∧
        0 ≤ (κ.d0.coefficient : ℝ) *
          (x.2 - ((κ.core.pt 0).2 : ℝ)) at hs
      rw [hsignSouth, hfirst] at hs
      let t : ℝ := D.first.1 + (x.2 - (D.first.2.2 : ℝ)) / 2
      have ht : t ≤ D.first.1 := by
        dsimp [t]
        linarith [hs.2]
      refine ⟨t, ?_⟩
      rw [hsouth t ht]
      apply Prod.ext
      · exact hs.1.symm
      · dsimp [t]
        ring
    · obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hc
      have hi : i.1 < D.len := by simpa only [hm] using i.2
      rw [hpt i.1 hi.le, hpt (i.1 + 1) (by omega),
        segment_eq_image_lineMap] at hx
      obtain ⟨u, hu, hux⟩ := hx
      have he := D.edge i.1 hi
      let t : ℝ := (D.node i.1).1 +
        ((D.node (i.1 + 1)).1 - (D.node i.1).1) * u
      have hlo : (D.node i.1).1 ≤ t := by
        dsimp [t]
        nlinarith [mul_nonneg (sub_pos.mpr he.1).le hu.1]
      have hhi : t ≤ (D.node (i.1 + 1)).1 := by
        dsimp [t]
        nlinarith [mul_nonneg (sub_pos.mpr he.1).le (sub_nonneg.mpr hu.2)]
      refine ⟨t, (he.2.2.2.2 t hlo hhi).trans ?_⟩
      have hparam : (t - (D.node i.1).1) /
          ((D.node (i.1 + 1)).1 - (D.node i.1).1) = u := by
        dsimp [t]
        field_simp [ne_of_gt (sub_pos.mpr he.1)]
        <;> ring
      rw [hparam]
      exact hux
    · change x.1 = ((κ.core.pt κ.m).1 : ℝ) ∧
        0 ≤ (κ.d1.coefficient : ℝ) *
          (x.2 - ((κ.core.pt κ.m).2 : ℝ)) at hn
      rw [hsignNorth, hlast] at hn
      let t : ℝ := D.last.1 + (x.2 - (D.last.2.2 : ℝ)) / 2
      have ht : D.last.1 ≤ t := by
        dsimp [t]
        linarith [hn.2]
      refine ⟨t, ?_⟩
      rw [hnorth t ht]
      apply Prod.ext
      · exact hn.1.symm
      · dsimp [t]
        ring

end AppendixBTimedSpine


namespace AppendixBTimedSpine

variable {f : ℝ → Plane} (D : AppendixBTimedSpine f)

def clock (z : ℤ) : ℝ :=
  if z ≤ 0 then D.first.1 + (z : ℝ) / 2
  else if z ≤ (D.len : ℤ) then (D.node z.toNat).1
  else D.last.1 + ((z : ℝ) - (D.len : ℝ)) / 2

theorem clock_nonpos {z : ℤ} (hz : z ≤ 0) :
    D.clock z = D.first.1 + (z : ℝ) / 2 := by
  simp only [clock, if_pos hz]

theorem clock_core {z : ℤ} (hz : 0 ≤ z) (hlen : z ≤ (D.len : ℤ)) :
    D.clock z = (D.node z.toNat).1 := by
  unfold clock
  by_cases hzero : z ≤ 0
  · have hz : z = 0 := by omega
    subst z
    simp [D.node_zero]
  · rw [if_neg hzero, if_pos hlen]

theorem clock_ge {z : ℤ} (hz : (D.len : ℤ) ≤ z) :
    D.clock z = D.last.1 + ((z : ℝ) - (D.len : ℝ)) / 2 := by
  unfold clock
  by_cases hzero : z ≤ 0
  · have hzval : z = 0 := by omega
    have hlen : D.len = 0 := by omega
    have hfirst : D.first = D.last := by
      calc
        D.first = D.node 0 := D.node_zero.symm
        _ = D.node D.len := by rw [hlen]
        _ = D.last := D.node_last
    subst z
    simp [hlen, hfirst]
  · rw [if_neg hzero]
    by_cases hlen : z ≤ (D.len : ℤ)
    · have hzval : z = (D.len : ℤ) := le_antisymm hlen hz
      subst z
      simp [D.node_last]
    · rw [if_neg hlen]

theorem clock_lt_succ (z : ℤ) :
    D.clock z < D.clock (z + 1) := by
  by_cases hneg : z < 0
  · rw [D.clock_nonpos (by omega), D.clock_nonpos (z := z + 1) (by omega)]
    push_cast
    linarith
  · by_cases hge : (D.len : ℤ) ≤ z
    · rw [D.clock_ge hge, D.clock_ge (z := z + 1) (by omega)]
      push_cast
      linarith
    · rw [D.clock_core (by omega) (by omega),
        D.clock_core (z := z + 1) (by omega) (by omega)]
      have hsucc : (z + 1).toNat = z.toNat + 1 := by omega
      simpa only [hsucc] using (D.edge z.toNat (by omega)).1

theorem clock_strictMono : StrictMono D.clock :=
  strictMono_int_of_lt_succ D.clock_lt_succ

theorem clock_toCut_model
    (hinj : Function.Injective f)
    (hsouth : ∀ t : ℝ, t ≤ D.first.1 →
      f t = ((D.first.2.1 : ℝ),
        (D.first.2.2 : ℝ) + 2 * (t - D.first.1)))
    (hnorth : ∀ t : ℝ, D.last.1 ≤ t →
      f t = ((D.last.2.1 : ℝ),
        (D.last.2.2 : ℝ) + 2 * (t - D.last.1)))
    (z : ℤ) :
    f (D.clock z) =
      pointToReal ((D.toCut hinj hsouth hnorth).cutPt z) := by
  let κ := D.toCut hinj hsouth hnorth
  change f (D.clock z) = pointToReal (κ.cutPt z)
  have hm : κ.m = D.len := D.core_len hinj
  have hfirst : κ.core.pt 0 = D.first.2 := D.core_first hinj
  have hlast : κ.core.pt κ.m = D.last.2 := D.core_last hinj
  have hXfirst : κ.X0 = D.first.2.1 :=
    congrArg Prod.fst hfirst
  have hyfirst : κ.y0 = D.first.2.2 :=
    congrArg Prod.snd hfirst
  have hXlast : κ.X1 = D.last.2.1 :=
    congrArg Prod.fst hlast
  have hylast : κ.y1 = D.last.2.2 :=
    congrArg Prod.snd hlast
  have hdlo : κ.d0 = .negative := rfl
  have hdhi : κ.d1 = .positive := rfl
  by_cases hz : z ≤ 0
  · have htime : D.first.1 + (z : ℝ) / 2 ≤ D.first.1 := by
      have hzreal : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      linarith
    rw [D.clock_nonpos hz, hsouth _ htime, κ.cutPt_ray0 hz,
      hXfirst, hyfirst, hdlo]
    apply Prod.ext
    · rfl
    · simp only [pointToReal, AxisSign.coefficient,
        Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
  · by_cases hlen : z ≤ (D.len : ℤ)
    · have hzlo : 0 ≤ z := by omega
      have hzcore : z ≤ (κ.m : ℤ) := by simpa only [hm] using hlen
      rw [D.clock_core hzlo hlen, κ.cutPt_core hzlo hzcore]
      change f (D.node z.toNat).1 =
        pointToReal ((D.core hinj).pt z.toNat)
      rw [D.core_pt hinj z.toNat (by omega)]
      exact D.node_on z.toNat (by omega)
    · have hzge : (D.len : ℤ) ≤ z := by omega
      have htime : D.last.1 ≤
          D.last.1 + ((z : ℝ) - (D.len : ℝ)) / 2 := by
        have hzreal : (D.len : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzge
        linarith
      rw [D.clock_ge hzge, hnorth _ htime,
        κ.cutPt_ray1 (by simpa only [hm] using hzge),
        hXlast, hylast, hdhi]
      apply Prod.ext
      · rfl
      · simp only [pointToReal, AxisSign.coefficient,
          Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_sub,
          Int.cast_natCast, hm]
        ring

end AppendixBTimedSpine


/-- Every Definition 12 curve has an oriented integral model after a positive
affine change of spatial coordinates and finite unit-edge subdivision. -/
theorem simpleInfiniteAlmostVertical_exists_normalized_model
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    ∃ (o : Plane) (κ : Planar.TwoEndedCut) (clock : ℤ → ℝ),
      κ.d0 = .negative ∧ κ.d1 = .positive ∧
      Set.range (fun t => appendixBNormalize o (c t)) = realCarrier κ ∧
      StrictMono clock ∧
      (∀ z : ℤ, appendixBNormalize o (c (clock z)) =
        pointToReal (κ.cutPt z)) := by
  obtain ⟨o, e, m, p, rest, hinj, hchain, hlast, hsouth, hnorth⟩ :=
    simpleInfiniteAlmostVertical_normalized_data c hc
  let f : ℝ → Plane := fun t => appendixBNormalize o (c (e t))
  let D : AppendixBTimedSpine f :=
    { first := (0, (0, 0))
      rest := rest
      chain := hchain
      first_on := by
        simpa [pointToReal] using hsouth 0 le_rfl }
  have hlastD : D.last = ((m : ℝ), p) := hlast
  have hs : ∀ t : ℝ, t ≤ D.first.1 →
      f t = ((D.first.2.1 : ℝ),
        (D.first.2.2 : ℝ) + 2 * (t - D.first.1)) := by
    intro t ht
    simpa [D, f] using hsouth t ht
  have hn : ∀ t : ℝ, D.last.1 ≤ t →
      f t = ((D.last.2.1 : ℝ),
        (D.last.2.2 : ℝ) + 2 * (t - D.last.1)) := by
    intro t ht
    rw [hlastD] at ht ⊢
    exact hnorth t ht
  let κ := D.toCut hinj hs hn
  refine ⟨o, κ, fun z => e (D.clock z), rfl, rfl, ?_,
    e.strictMono.comp D.clock_strictMono, ?_⟩
  · calc
      Set.range (fun t => appendixBNormalize o (c t)) = Set.range f := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨e.symm t, ?_⟩
          simp [f]
        · rintro ⟨t, rfl⟩
          exact ⟨e t, rfl⟩
      _ = realCarrier κ := D.range_eq hinj hs hn
  · intro z
    exact D.clock_toCut_model hinj hs hn z

theorem simpleInfiniteAlmostVertical_exists_normalized_cut
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    ∃ (o : Plane) (κ : Planar.TwoEndedCut),
      κ.d0 = .negative ∧ κ.d1 = .positive ∧
      Set.range (fun t => appendixBNormalize o (c t)) = realCarrier κ := by
  obtain ⟨o, κ, _, hs, hn, hrange, _, _⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_model c hc
  exact ⟨o, κ, hs, hn, hrange⟩


/-! ## Homeomorphism transport and corrected B.3 -/

def appendixBNormalizeHomeomorph (o : Plane) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := appendixBNormalize o
      invFun := fun y => (y.1 / 2 + o.1, y.2 / 2 + o.2)
      left_inv := by
        intro x
        apply Prod.ext <;> dsimp [appendixBNormalize] <;> ring
      right_inv := by
        intro y
        apply Prod.ext <;> dsimp [appendixBNormalize] <;> ring }
  continuous_toFun := by
    change Continuous (fun x : Plane =>
      (2 * (x.1 - o.1), 2 * (x.2 - o.2)))
    fun_prop
  continuous_invFun := by
    change Continuous (fun y : Plane =>
      (y.1 / 2 + o.1, y.2 / 2 + o.2))
    fun_prop

@[simp]
theorem appendixBNormalizeHomeomorph_apply (o x : Plane) :
    appendixBNormalizeHomeomorph o x = appendixBNormalize o x := rfl

theorem curveJoinedAvoiding_homeomorph
    (Φ : Plane ≃ₜ Plane) (c : ℝ → Plane) (a b : Plane) :
    CurveJoinedAvoiding (fun t => Φ (c t)) (Φ a) (Φ b) ↔
      CurveJoinedAvoiding c a b := by
  change JoinedIn (Set.range (fun t => Φ (c t)))ᶜ (Φ a) (Φ b) ↔
    JoinedIn (Set.range c)ᶜ a b
  constructor
  · intro h
    have hs : Φ.symm '' (Set.range (fun t => Φ (c t)))ᶜ ⊆
        (Set.range c)ᶜ := by
      rintro x ⟨y, hy, rfl⟩ ⟨t, ht⟩
      apply hy
      refine ⟨t, ?_⟩
      exact (congrArg Φ ht).trans (Φ.apply_symm_apply y)
    simpa only [Φ.symm_apply_apply] using
      (h.map Φ.symm.continuous).mono hs
  · intro h
    have hs : Φ '' (Set.range c)ᶜ ⊆
        (Set.range (fun t => Φ (c t)))ᶜ := by
      rintro y ⟨x, hx, rfl⟩ ⟨t, ht⟩
      exact hx ⟨t, Φ.injective ht⟩
    exact (h.map Φ.continuous).mono hs

theorem curve_range_eq_preimage_homeomorph
    (Φ : Plane ≃ₜ Plane) (c : ℝ → Plane) :
    Set.range c = Φ ⁻¹' Set.range (fun t => Φ (c t)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Φ.injective ht⟩

theorem curveStrictSideFrom_homeomorph
    (Φ : Plane ≃ₜ Plane) (c : ℝ → Plane) (a : Plane) :
    CurveStrictSideFrom c a =
      Φ ⁻¹' CurveStrictSideFrom (fun t => Φ (c t)) (Φ a) := by
  ext x
  exact (curveJoinedAvoiding_homeomorph Φ c a x).symm

theorem curveStrictSideFrom_component
    (c : ℝ → Plane) (hclosed : IsClosed (Set.range c))
    (a : Plane) {x : Plane} (hx : x ∈ CurveStrictSideFrom c a) :
    connectedComponentIn (Set.range c)ᶜ x = CurveStrictSideFrom c a := by
  have hj : JoinedIn (Set.range c)ᶜ a x := hx
  rw [connectedComponentIn_eq_pathComponentIn_of_isOpen
    hclosed.isOpen_compl hj.target_mem]
  exact pathComponentIn_congr hx

theorem westReference_of_curve_bound_at
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ) (a : Plane)
    (hwest : ∀ t : ℝ, a.1 < (c t).1) :
    WestReference κ a := by
  constructor
  · intro ha
    have ha' : a ∈ Set.range c := by
      rw [hrange]
      exact ha
    obtain ⟨t, ht⟩ := ha'
    have ht' := hwest t
    rw [ht] at ht'
    exact (lt_irrefl a.1) ht'
  · intro z
    have hz : realPoint (κ.cutPt z) ∈ Set.range c := by
      rw [hrange]
      exact (realPoint_mem_realCarrier_iff κ (κ.cutPt z)).mpr ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := hz
    change a.1 < (realPoint (κ.cutPt z)).1
    rw [← ht]
    exact hwest t

theorem eastReference_of_curve_bound_at
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ) (a : Plane)
    (heast : ∀ t : ℝ, (c t).1 < a.1) :
    EastReference κ a := by
  constructor
  · intro ha
    have ha' : a ∈ Set.range c := by
      rw [hrange]
      exact ha
    obtain ⟨t, ht⟩ := ha'
    have ht' := heast t
    rw [ht] at ht'
    exact (lt_irrefl a.1) ht'
  · intro z
    have hz : realPoint (κ.cutPt z) ∈ Set.range c := by
      rw [hrange]
      exact (realPoint_mem_realCarrier_iff κ (κ.cutPt z)).mpr ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := hz
    change (realPoint (κ.cutPt z)).1 < a.1
    rw [← ht]
    exact heast t

theorem appendixBNormalize_westReference
    (o : Plane) (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) =
      realCarrier κ)
    (xL : ℝ) (hL : ∀ t : ℝ, xL < (c t).1) :
    WestReference κ (appendixBNormalize o (xL, 0)) := by
  apply westReference_of_curve_bound_at κ _ hrange
  intro t
  dsimp [appendixBNormalize]
  linarith [hL t]

theorem appendixBNormalize_eastReference
    (o : Plane) (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) =
      realCarrier κ)
    (xR : ℝ) (hR : ∀ t : ℝ, (c t).1 < xR) :
    EastReference κ (appendixBNormalize o (xR, 0)) := by
  apply eastReference_of_curve_bound_at κ _ hrange
  intro t
  dsimp [appendixBNormalize]
  linarith [hR t]

theorem appendixB_components_of_homeomorph
    (Φ : Plane ≃ₜ Plane) (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => Φ (c t)) = realCarrier κ)
    (hsouth : κ.d0 = .negative) (hnorth : κ.d1 = .positive)
    (xL xR : ℝ)
    (haL : WestReference κ (Φ (xL, 0)))
    (haR : EastReference κ (Φ (xR, 0))) :
    (Set.range c)ᶜ = CurveStrictLeft c xL ∪ CurveStrictRight c xR ∧
      Disjoint (CurveStrictLeft c xL) (CurveStrictRight c xR) ∧
      IsOpen (CurveStrictLeft c xL) ∧
      IsOpen (CurveStrictRight c xR) ∧
      IsPathConnected (CurveStrictLeft c xL) ∧
      IsPathConnected (CurveStrictRight c xR) ∧
      (CurveStrictLeft c xL).Nonempty ∧
      (CurveStrictRight c xR).Nonempty ∧
      (∀ x ∈ CurveStrictLeft c xL,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL) ∧
      (∀ x ∈ CurveStrictRight c xR,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) ∧
      (∀ x ∈ (Set.range c)ᶜ,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL ∨
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) := by
  have h := theoremBThreeCorrected κ hsouth hnorth haL haR
  have hcarrier : Set.range c = Φ ⁻¹' realCarrier κ :=
    (curve_range_eq_preimage_homeomorph Φ c).trans
      (congrArg (fun A : Set Plane => Φ ⁻¹' A) hrange)
  have hleft : CurveStrictLeft c xL = Φ ⁻¹' RealStrictLeft κ := by
    change CurveStrictSideFrom c (xL, 0) = _
    rw [curveStrictSideFrom_homeomorph Φ c (xL, 0),
      curveStrictSideFrom_eq_realStrictLeft κ (fun t => Φ (c t))
        hrange hsouth hnorth haL]
  have hright : CurveStrictRight c xR = Φ ⁻¹' RealStrictRight κ := by
    change CurveStrictSideFrom c (xR, 0) = _
    rw [curveStrictSideFrom_homeomorph Φ c (xR, 0),
      curveStrictSideFrom_eq_realStrictRight κ (fun t => Φ (c t))
        hrange hsouth hnorth haR]
  have hclosed : IsClosed (Set.range c) := by
    rw [hcarrier]
    exact h.carrier_closed.preimage Φ.continuous
  have hpartition : (Set.range c)ᶜ =
      CurveStrictLeft c xL ∪ CurveStrictRight c xR := by
    rw [hcarrier, hleft, hright]
    exact congrArg (fun A : Set Plane => Φ ⁻¹' A) h.complement_partition
  have hleftComponent : ∀ x ∈ CurveStrictLeft c xL,
      connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL := by
    intro x hx
    exact curveStrictSideFrom_component c hclosed (xL, 0) hx
  have hrightComponent : ∀ x ∈ CurveStrictRight c xR,
      connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR := by
    intro x hx
    exact curveStrictSideFrom_component c hclosed (xR, 0) hx
  refine ⟨hpartition, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hleftComponent, hrightComponent, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hxL hxR
    rw [hleft] at hxL
    rw [hright] at hxR
    exact Set.disjoint_left.mp h.strict_shores_disjoint hxL hxR
  · rw [hleft]
    exact h.left_open.preimage Φ.continuous
  · rw [hright]
    exact h.right_open.preimage Φ.continuous
  · rw [hleft]
    exact (Φ.isPathConnected_preimage).mpr h.left_pathConnected
  · rw [hright]
    exact (Φ.isPathConnected_preimage).mpr h.right_pathConnected
  · obtain ⟨y, hy⟩ := h.left_nonempty
    refine ⟨Φ.symm y, ?_⟩
    rw [hleft]
    change Φ (Φ.symm y) ∈ RealStrictLeft κ
    simpa only [Φ.apply_symm_apply] using hy
  · obtain ⟨y, hy⟩ := h.right_nonempty
    refine ⟨Φ.symm y, ?_⟩
    rw [hright]
    change Φ (Φ.symm y) ∈ RealStrictRight κ
    simpa only [Φ.apply_symm_apply] using hy
  · intro x hx
    rw [hpartition] at hx
    exact hx.elim (fun hxL => Or.inl (hleftComponent x hxL))
      (fun hxR => Or.inr (hrightComponent x hxR))

theorem curveClosedSideFrom_eq_compl_of_partition
    (c : ℝ → Plane) (a b : Plane)
    (hpartition : (Set.range c)ᶜ =
      CurveStrictSideFrom c a ∪ CurveStrictSideFrom c b)
    (hdisjoint : Disjoint
      (CurveStrictSideFrom c a) (CurveStrictSideFrom c b)) :
    CurveClosedSideFrom c a = (CurveStrictSideFrom c b)ᶜ := by
  ext x
  change (x ∈ Set.range c ∨ x ∈ CurveStrictSideFrom c a) ↔
    x ∉ CurveStrictSideFrom c b
  constructor
  · rintro (hx | hx)
    · intro hb
      exact (JoinedIn.target_mem hb) hx
    · intro hb
      exact Set.disjoint_left.mp hdisjoint hx hb
  · intro hb
    by_cases hx : x ∈ Set.range c
    · exact Or.inl hx
    · have hs : x ∈ CurveStrictSideFrom c a ∪
          CurveStrictSideFrom c b := by
        rw [← hpartition]
        exact hx
      exact Or.inr (hs.resolve_right hb)

theorem appendixB_closed_shores_of_components
    (c : ℝ → Plane) (xL xR : ℝ)
    (hpartition : (Set.range c)ᶜ =
      CurveStrictLeft c xL ∪ CurveStrictRight c xR)
    (hdisjoint : Disjoint (CurveStrictLeft c xL) (CurveStrictRight c xR))
    (hopenL : IsOpen (CurveStrictLeft c xL))
    (hopenR : IsOpen (CurveStrictRight c xR)) :
    IsClosed (CurveClosedLeft c xL) ∧
      IsClosed (CurveClosedRight c xR) ∧
      CurveClosedLeft c xL ∪ CurveClosedRight c xR = Set.univ ∧
      CurveClosedLeft c xL ∩ CurveClosedRight c xR = Set.range c ∧
      CurveClosedLeft c xL \ Set.range c = CurveStrictLeft c xL ∧
      CurveClosedRight c xR \ Set.range c = CurveStrictRight c xR := by
  have hleft : CurveClosedLeft c xL = (CurveStrictRight c xR)ᶜ :=
    curveClosedSideFrom_eq_compl_of_partition c (xL, 0) (xR, 0)
      hpartition hdisjoint
  have hright : CurveClosedRight c xR = (CurveStrictLeft c xL)ᶜ :=
    curveClosedSideFrom_eq_compl_of_partition c (xR, 0) (xL, 0)
      (hpartition.trans (Set.union_comm _ _)) hdisjoint.symm
  refine ⟨?_, ?_, ?_, ?_,
    curveClosedSideFrom_diff_range c (xL, 0),
    curveClosedSideFrom_diff_range c (xR, 0)⟩
  · rw [hleft]
    exact hopenR.isClosed_compl
  · rw [hright]
    exact hopenL.isClosed_compl
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      by_cases hx : x ∈ Set.range c
      · exact Or.inl (Or.inl hx)
      · have hs : x ∈ CurveStrictLeft c xL ∪ CurveStrictRight c xR := by
          rw [← hpartition]
          exact hx
        exact hs.elim (fun hl => Or.inl (Or.inr hl))
          (fun hr => Or.inr (Or.inr hr))
  · ext x
    change ((x ∈ Set.range c ∨ x ∈ CurveStrictLeft c xL) ∧
      (x ∈ Set.range c ∨ x ∈ CurveStrictRight c xR)) ↔ x ∈ Set.range c
    constructor
    · rintro ⟨hx, hy⟩
      exact hx.elim id (fun hl => hy.elim id
        (fun hr => False.elim (Set.disjoint_left.mp hdisjoint hl hr)))
    · intro hx
      exact ⟨Or.inl hx, Or.inl hx⟩

theorem realCarrier_horizontal_bounds
    (κ : Planar.TwoEndedCut) {x : Plane} (hx : x ∈ realCarrier κ) :
    -(horizontalRadius κ : ℝ) ≤ x.1 ∧
      x.1 ≤ (horizontalRadius κ : ℝ) := by
  change x ∈ gridEdgeCarrier κ.isCutEdge at hx
  rw [twoEndedGridCarrier_eq_segments] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  rw [segment_eq_image_lineMap] at hk
  obtain ⟨t, ht, rfl⟩ := hk
  have ha : -(horizontalRadius κ : ℝ) ≤ ((κ.cutPt k).1 : ℝ) := by
    exact_mod_cast (cutPt_x_bounds κ k).1.le
  have hA : ((κ.cutPt k).1 : ℝ) ≤ (horizontalRadius κ : ℝ) := by
    exact_mod_cast (cutPt_x_bounds κ k).2.le
  have hb : -(horizontalRadius κ : ℝ) ≤ ((κ.cutPt (k + 1)).1 : ℝ) := by
    exact_mod_cast (cutPt_x_bounds κ (k + 1)).1.le
  have hB : ((κ.cutPt (k + 1)).1 : ℝ) ≤ (horizontalRadius κ : ℝ) := by
    exact_mod_cast (cutPt_x_bounds κ (k + 1)).2.le
  simp only [AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring,
    pointToReal_fst]
  constructor
  · have hnonneg := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha))
      (mul_nonneg ht.1 (sub_nonneg.mpr hb))
    nlinarith
  · have hnonneg := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hA))
      (mul_nonneg ht.1 (sub_nonneg.mpr hB))
    nlinarith

theorem simpleInfiniteAlmostVertical_range_isClosed
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    IsClosed (Set.range c) := by
  obtain ⟨o, κ, _, _, hrange⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_cut c hc
  let Φ := appendixBNormalizeHomeomorph o
  have hcarrier : Set.range c = Φ ⁻¹' realCarrier κ :=
    (curve_range_eq_preimage_homeomorph Φ c).trans
      (congrArg (fun A : Set Plane => Φ ⁻¹' A) hrange)
  rw [hcarrier]
  exact (realCarrier_isClosed κ).preimage Φ.continuous

theorem simpleInfiniteAlmostVertical_strict_horizontal_bounds
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    ∃ xL xR : ℝ,
      (∀ t : ℝ, xL < (c t).1) ∧
      (∀ t : ℝ, (c t).1 < xR) := by
  obtain ⟨o, κ, _, _, hrange⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_cut c hc
  refine ⟨o.1 - ((horizontalRadius κ : ℝ) + 1) / 2,
    o.1 + ((horizontalRadius κ : ℝ) + 1) / 2, ?_, ?_⟩
  · intro t
    have hm : appendixBNormalize o (c t) ∈ realCarrier κ := by
      rw [← hrange]
      exact ⟨t, rfl⟩
    have hb := (realCarrier_horizontal_bounds κ hm).1
    dsimp [appendixBNormalize] at hb
    linarith
  · intro t
    have hm : appendixBNormalize o (c t) ∈ realCarrier κ := by
      rw [← hrange]
      exact ⟨t, rfl⟩
    have hb := (realCarrier_horizontal_bounds κ hm).2
    dsimp [appendixBNormalize] at hb
    linarith

/-- Corrected B.3, for every Definition 12 curve.
The strict exterior bounds implement MRW20-S28. The strict components and
their compass labels implement S30/S32/S33/S34. -/
theorem theoremBThree_general
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (xL xR : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1)
    (hR : ∀ t : ℝ, (c t).1 < xR) :
    (Set.range c)ᶜ = CurveStrictLeft c xL ∪ CurveStrictRight c xR ∧
      Disjoint (CurveStrictLeft c xL) (CurveStrictRight c xR) ∧
      IsOpen (CurveStrictLeft c xL) ∧
      IsOpen (CurveStrictRight c xR) ∧
      IsPathConnected (CurveStrictLeft c xL) ∧
      IsPathConnected (CurveStrictRight c xR) ∧
      (CurveStrictLeft c xL).Nonempty ∧
      (CurveStrictRight c xR).Nonempty ∧
      (∀ x ∈ CurveStrictLeft c xL,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL) ∧
      (∀ x ∈ CurveStrictRight c xR,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) ∧
      (∀ x ∈ (Set.range c)ᶜ,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL ∨
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) := by
  obtain ⟨o, κ, hsouth, hnorth, hrange⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_cut c hc
  exact appendixB_components_of_homeomorph
    (appendixBNormalizeHomeomorph o) κ c hrange hsouth hnorth xL xR
    (appendixBNormalize_westReference o κ c hrange xL hL)
    (appendixBNormalize_eastReference o κ c hrange xR hR)

/-- Closed-shore form of corrected B.3, including the shared boundary.
The closed shores cover the plane and meet exactly in the curve. -/
theorem appendixB_closed_shores_general
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (xL xR : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1)
    (hR : ∀ t : ℝ, (c t).1 < xR) :
    IsClosed (CurveClosedLeft c xL) ∧
      IsClosed (CurveClosedRight c xR) ∧
      CurveClosedLeft c xL ∪ CurveClosedRight c xR = Set.univ ∧
      CurveClosedLeft c xL ∩ CurveClosedRight c xR = Set.range c ∧
      CurveClosedLeft c xL \ Set.range c = CurveStrictLeft c xL ∧
      CurveClosedRight c xR \ Set.range c = CurveStrictRight c xR := by
  obtain ⟨hpartition, hdisjoint, hopenL, hopenR, _⟩ :=
    theoremBThree_general c hc xL xR hL hR
  exact appendixB_closed_shores_of_components
    c xL xR hpartition hdisjoint hopenL hopenR


/-! ## Intrinsic vertical tails and the final Appendix B Fact -/

theorem appendixBNormalize_mem_verticalRay_iff
    (o a x : Plane) (d : AxisSign) :
    appendixBNormalize o x ∈
        RealVerticalRay (appendixBNormalize o a) d ↔
      x ∈ RealVerticalRay a d := by
  cases d <;>
    simp only [RealVerticalRay, Set.mem_setOf_eq, appendixBNormalize,
      AxisSign.coefficient, Int.cast_neg, Int.cast_one] <;>
    constructor <;> rintro ⟨hx, hy⟩ <;> constructor <;> linarith

theorem realCarrier_extreme_columns
    (κ : Planar.TwoEndedCut)
    (hsouth : κ.d0 = .negative) (hnorth : κ.d1 = .positive) :
    ∃ lower upper : ℝ,
      (∀ x ∈ realCarrier κ, x.2 < lower → x.1 = (κ.X0 : ℝ)) ∧
      (∀ x ∈ realCarrier κ, upper < x.2 → x.1 = (κ.X1 : ℝ)) := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have hvertex : ∀ i ≤ κ.m,
      (B.ymin : ℝ) ≤ ((κ.core.pt i).2 : ℝ) ∧
      ((κ.core.pt i).2 : ℝ) ≤ (B.ymax : ℝ) := by
    intro i hi
    have hbi := hB i hi
    simp only [Planar.Box.Contains] at hbi
    constructor
    · exact_mod_cast (show B.ymin ≤ (κ.core.pt i).2 from by omega)
    · exact_mod_cast (show (κ.core.pt i).2 ≤ B.ymax from by omega)
  have hcore : ∀ x ∈ coreCarrier κ,
      (B.ymin : ℝ) ≤ x.2 ∧ x.2 ≤ (B.ymax : ℝ) := by
    intro x hx
    unfold coreCarrier at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨ha, hA⟩ := hvertex i.1 i.2.le
    obtain ⟨hb, hB'⟩ := hvertex (i.1 + 1) (by omega)
    simp only [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring,
      pointToReal_snd]
    constructor
    · have hnonneg := add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha))
        (mul_nonneg ht.1 (sub_nonneg.mpr hb))
      nlinarith
    · have hnonneg := add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hA))
        (mul_nonneg ht.1 (sub_nonneg.mpr hB'))
      nlinarith
  refine ⟨(B.ymin : ℝ), (B.ymax : ℝ), ?_, ?_⟩
  · intro x hx hlow
    rw [realCarrier_eq_geometricCarrier] at hx
    rcases hx with (hs | hc) | hn
    · exact hs.1
    · have hb := (hcore x hc).1
      linarith
    · have hy := hn.2
      simp only [hnorth, AxisSign.coefficient, Int.cast_one, one_mul] at hy
      have hb := (hvertex κ.m le_rfl).1
      linarith
  · intro x hx hhigh
    rw [realCarrier_eq_geometricCarrier] at hx
    rcases hx with (hs | hc) | hn
    · have hy := hs.2
      simp only [hsouth, AxisSign.coefficient, Int.cast_neg, Int.cast_one] at hy
      have hb := (hvertex 0 (Nat.zero_le κ.m)).2
      linarith
    · have hb := (hcore x hc).2
      linarith
    · exact hn.1

theorem realVerticalRay_subset_carrier_tailColumn
    (κ : Planar.TwoEndedCut)
    (hsouth : κ.d0 = .negative) (hnorth : κ.d1 = .positive)
    (a : Plane) (d : AxisSign)
    (htail : RealVerticalRay a d ⊆ realCarrier κ) :
    a.1 = (verticalTailColumn κ d : ℝ) := by
  obtain ⟨lower, upper, hlow, hhigh⟩ :=
    realCarrier_extreme_columns κ hsouth hnorth
  cases d with
  | negative =>
      let x : Plane := (a.1, min a.2 (lower - 1))
      have hx : x ∈ RealVerticalRay a .negative := by
        refine ⟨rfl, ?_⟩
        simpa [x, AxisSign.coefficient] using
          (sub_nonneg.mpr (min_le_left a.2 (lower - 1)))
      have hxlow : x.2 < lower := by
        have hm := min_le_right a.2 (lower - 1)
        dsimp [x]
        linarith
      simpa only [x, verticalTailColumn] using
        hlow x (htail hx) hxlow
  | positive =>
      let x : Plane := (a.1, max a.2 (upper + 1))
      have hx : x ∈ RealVerticalRay a .positive := by
        refine ⟨rfl, ?_⟩
        simpa [x, AxisSign.coefficient] using
          (sub_nonneg.mpr (le_max_left a.2 (upper + 1)))
      have hxhigh : upper < x.2 := by
        have hm := le_max_right a.2 (upper + 1)
        dsimp [x]
        linarith
      simpa only [x, verticalTailColumn] using
        hhigh x (htail hx) hxhigh

theorem simpleInfiniteAlmostVertical_vertical_tails
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c) :
    ∃ bSouth bNorth : Plane,
      RealVerticalRay bSouth .negative ⊆ Set.range c ∧
      RealVerticalRay bNorth .positive ⊆ Set.range c := by
  obtain ⟨_, _, e, m, v, _, hsouth, _, hnorth⟩ := hc
  refine ⟨v 0, v m, ?_, ?_⟩
  · intro x hx
    have hy := hx.2
    simp only [AxisSign.coefficient, Int.cast_neg, Int.cast_one] at hy
    have ht : x.2 - (v 0).2 ≤ 0 := by linarith
    refine ⟨e (x.2 - (v 0).2), ?_⟩
    rw [hsouth _ ht]
    apply Prod.ext
    · exact hx.1.symm
    · dsimp
      ring
  · intro x hx
    have hy := hx.2
    simp only [AxisSign.coefficient, Int.cast_one, one_mul] at hy
    have ht : (m : ℝ) ≤ (m : ℝ) + (x.2 - (v m).2) := by linarith
    refine ⟨e ((m : ℝ) + (x.2 - (v m).2)), ?_⟩
    rw [hnorth _ ht]
    apply Prod.ext
    · exact hx.1.symm
    · dsimp
      ring

theorem appendixBNormalize_tailColumn_eq
    (o : Plane) (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) =
      realCarrier κ)
    (hsouth : κ.d0 = .negative) (hnorth : κ.d1 = .positive)
    (b : Plane) (d : AxisSign)
    (htail : RealVerticalRay b d ⊆ Set.range c) :
    b.1 = o.1 + (verticalTailColumn κ d : ℝ) / 2 := by
  let Φ := appendixBNormalizeHomeomorph o
  have htail' : RealVerticalRay (appendixBNormalize o b) d ⊆
      realCarrier κ := by
    intro y hy
    have hinv : appendixBNormalize o (Φ.symm y) = y :=
      Φ.apply_symm_apply y
    have hx : Φ.symm y ∈ RealVerticalRay b d :=
      (appendixBNormalize_mem_verticalRay_iff o b (Φ.symm y) d).mp
        (by rw [hinv]; exact hy)
    obtain ⟨t, ht⟩ := htail hx
    rw [← hrange]
    exact ⟨t, (congrArg (appendixBNormalize o) ht).trans hinv⟩
  have hcol := realVerticalRay_subset_carrier_tailColumn
    κ hsouth hnorth (appendixBNormalize o b) d htail'
  dsimp [appendixBNormalize] at hcol
  linarith

theorem appendixB_verticalRayFact_of_normalized_cut
    (o : Plane) (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) =
      realCarrier κ)
    (hsouth : κ.d0 = .negative) (hnorth : κ.d1 = .positive)
    (xL xR : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1)
    (hR : ∀ t : ℝ, (c t).1 < xR)
    (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ Set.range c) :
    (a.1 < o.1 + (verticalTailColumn κ d : ℝ) / 2 →
      RealVerticalRay a d ⊆ CurveStrictLeft c xL) ∧
    (o.1 + (verticalTailColumn κ d : ℝ) / 2 < a.1 →
      RealVerticalRay a d ⊆ CurveStrictRight c xR) := by
  let Φ := appendixBNormalizeHomeomorph o
  have hmem : ∀ x : Plane,
      appendixBNormalize o x ∈ realCarrier κ ↔ x ∈ Set.range c := by
    intro x
    rw [← hrange]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, Φ.injective ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  have hoff' : ∀ y ∈ RealVerticalRay (appendixBNormalize o a) d,
      y ∉ realCarrier κ := by
    intro y hy hcut
    have hinv : appendixBNormalize o (Φ.symm y) = y :=
      Φ.apply_symm_apply y
    have hx : Φ.symm y ∈ RealVerticalRay a d :=
      (appendixBNormalize_mem_verticalRay_iff o a (Φ.symm y) d).mp
        (by rw [hinv]; exact hy)
    exact hoff (Φ.symm y) hx ((hmem (Φ.symm y)).mp
      (by rw [hinv]; exact hcut))
  have haL : WestReference κ (Φ (xL, 0)) :=
    appendixBNormalize_westReference o κ c hrange xL hL
  have haR : EastReference κ (Φ (xR, 0)) :=
    appendixBNormalize_eastReference o κ c hrange xR hR
  have hleft : CurveStrictLeft c xL = Φ ⁻¹' RealStrictLeft κ := by
    change CurveStrictSideFrom c (xL, 0) = _
    rw [curveStrictSideFrom_homeomorph Φ c (xL, 0),
      curveStrictSideFrom_eq_realStrictLeft κ (fun t => Φ (c t))
        hrange hsouth hnorth haL]
  have hright : CurveStrictRight c xR = Φ ⁻¹' RealStrictRight κ := by
    change CurveStrictSideFrom c (xR, 0) = _
    rw [curveStrictSideFrom_homeomorph Φ c (xR, 0),
      curveStrictSideFrom_eq_realStrictRight κ (fun t => Φ (c t))
        hrange hsouth hnorth haR]
  obtain ⟨hwest, heast⟩ :=
    appendixB_verticalRayFact κ hsouth hnorth (appendixBNormalize o a) d hoff'
  constructor
  · intro hax x hx
    have hax' : (appendixBNormalize o a).1 <
        (verticalTailColumn κ d : ℝ) := by
      dsimp [appendixBNormalize]
      linarith
    rw [hleft]
    exact hwest hax'
      ((appendixBNormalize_mem_verticalRay_iff o a x d).mpr hx)
  · intro hax x hx
    have hax' : (verticalTailColumn κ d : ℝ) <
        (appendixBNormalize o a).1 := by
      dsimp [appendixBNormalize]
      linarith
    rw [hright]
    exact heast hax'
      ((appendixBNormalize_mem_verticalRay_iff o a x d).mpr hx)

/-- Final Appendix B Fact at the full Definition 12 scope.
The base b names an actual vertical tail of the curve in direction d.
Both signs, both compass comparisons, and all real points of the ray are covered. -/
theorem appendixB_verticalRayFact_general
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (xL xR : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1)
    (hR : ∀ t : ℝ, (c t).1 < xR)
    (a b : Plane) (d : AxisSign)
    (htail : RealVerticalRay b d ⊆ Set.range c)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ Set.range c) :
    (a.1 < b.1 → RealVerticalRay a d ⊆ CurveStrictLeft c xL) ∧
    (b.1 < a.1 → RealVerticalRay a d ⊆ CurveStrictRight c xR) := by
  obtain ⟨o, κ, hsouth, hnorth, hrange⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_cut c hc
  have hcol := appendixBNormalize_tailColumn_eq
    o κ c hrange hsouth hnorth b d htail
  simpa only [← hcol] using appendixB_verticalRayFact_of_normalized_cut
    o κ c hrange hsouth hnorth xL xR hL hR a d hoff

/-- Printed closed-side conclusion, obtained from the stronger strict-side Fact. -/
theorem appendixB_verticalRayFact_general_closed
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (xL xR : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1)
    (hR : ∀ t : ℝ, (c t).1 < xR)
    (a b : Plane) (d : AxisSign)
    (htail : RealVerticalRay b d ⊆ Set.range c)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ Set.range c) :
    (a.1 < b.1 → RealVerticalRay a d ⊆ CurveClosedLeft c xL) ∧
    (b.1 < a.1 → RealVerticalRay a d ⊆ CurveClosedRight c xR) := by
  obtain ⟨hwest, heast⟩ :=
    appendixB_verticalRayFact_general c hc xL xR hL hR a b d htail hoff
  exact ⟨fun h x hx => Or.inr (hwest h hx),
    fun h x hx => Or.inr (heast h hx)⟩


/-! ## Local turns, including nonintegral contact points -/

def generalRealDirection (d : Direction 2) : Plane :=
  pointToReal (stepVector d)

@[simp] theorem generalRealDirection_east :
    generalRealDirection east = (1, 0) := by
  simp [generalRealDirection, stepVector_east, pointToReal]

@[simp] theorem generalRealDirection_west :
    generalRealDirection west = (-1, 0) := by
  simp [generalRealDirection, stepVector_west, pointToReal]

@[simp] theorem generalRealDirection_north :
    generalRealDirection north = (0, 1) := by
  simp [generalRealDirection, stepVector_north, pointToReal]

@[simp] theorem generalRealDirection_south :
    generalRealDirection south = (0, -1) := by
  simp [generalRealDirection, stepVector_south, pointToReal]

theorem generalRealPoint_add (p q : Point) :
    pointToReal (p + q) = pointToReal p + pointToReal q := by
  apply Prod.ext <;> simp [pointToReal]

theorem generalRealPoint_sub (p q : Point) :
    pointToReal (p - q) = pointToReal p - pointToReal q := by
  apply Prod.ext <;> simp [pointToReal]

theorem generalRealDirection_opposite (d : Direction 2) :
    generalRealDirection d.opposite = -generalRealDirection d := by
  rw [generalRealDirection, stepVector_opposite]
  apply Prod.ext <;> simp [pointToReal, generalRealDirection]

theorem generalReal_step_lineMap (p : Point) (d : Direction 2) (s : ℝ) :
    AffineMap.lineMap (pointToReal p) (pointToReal (p + stepVector d)) s =
      pointToReal p + s • generalRealDirection d := by
  rw [generalRealPoint_add]
  apply Prod.ext <;>
    simp [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
      AffineMap.lineMap_apply_ring, generalRealDirection] <;> ring

theorem general_signedOrder_straight_right (h e : Direction 2) :
    signedOutgoingOrder .positive h h e ↔ e = turnRight h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;> decide

theorem general_signedOrder_straight_left (h e : Direction 2) :
    signedOutgoingOrder .positive h e h ↔ e = turnLeft h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;> decide

theorem general_toReal_adjacent {u x : Position 2} (hux : Adjacent u x) :
    toReal x = toReal u + generalRealDirection (incomingHeading hux) := by
  have hh := congrArg Point.ofPosition (incomingHeading_spec hux)
  rw [TwoEndedCut.ofPosition_translate] at hh
  calc
    toReal x = pointToReal (Point.ofPosition x) := rfl
    _ = pointToReal (Point.ofPosition u + stepVector (incomingHeading hux)) :=
      congrArg pointToReal hh
    _ = pointToReal (Point.ofPosition u) +
        pointToReal (stepVector (incomingHeading hux)) :=
      generalRealPoint_add _ _
    _ = toReal u + generalRealDirection (incomingHeading hux) := rfl

theorem general_cellInterior_off_carrier
    (κ : TwoEndedCut) (a : Cell) (x : Plane)
    (hx : (a.1 : ℝ) < x.1 ∧ x.1 < (a.1 : ℝ) + 1)
    (hy : (a.2 : ℝ) < x.2 ∧ x.2 < (a.2 : ℝ) + 1) :
    x ∉ realCarrier κ := by
  have no_int (b z : ℤ) (r : ℝ)
      (hlo : (b : ℝ) < r) (hhi : r < (b : ℝ) + 1) :
      r ≠ (z : ℝ) := by
    intro h
    have hlow : b < z := by exact_mod_cast (hlo.trans_eq h)
    have hhigh : z < b + 1 := by
      exact_mod_cast
        (show (z : ℝ) < (b : ℝ) + 1 by simpa only [h] using hhi)
    omega
  change x ∉ gridEdgeCarrier κ.isCutEdge
  rintro ⟨E, _, hE⟩
  cases E with
  | horizontal p =>
      exact no_int a.2 p.2 x.2 hy.1 hy.2
        ((mem_horizontal_segment_iff p x).mp hE).1
  | vertical p =>
      exact no_int a.1 p.1 x.1 hx.1 hx.2
        ((mem_vertical_segment_iff p x).mp hE).1

theorem general_floorCell_of_cellInterior
    (a : Cell) (x : Plane)
    (hx : (a.1 : ℝ) < x.1 ∧ x.1 < (a.1 : ℝ) + 1)
    (hy : (a.2 : ℝ) < x.2 ∧ x.2 < (a.2 : ℝ) + 1) :
    floorCell x = a := by
  apply Prod.ext
  · exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
  · exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩

theorem general_cellInterior_strictRight
    (κ : TwoEndedCut) (a : Cell) (ha : κ.RightCell a) (x : Plane)
    (hx : (a.1 : ℝ) < x.1 ∧ x.1 < (a.1 : ℝ) + 1)
    (hy : (a.2 : ℝ) < x.2 ∧ x.2 < (a.2 : ℝ) + 1) :
    x ∈ RealStrictRight κ := by
  refine ⟨general_cellInterior_off_carrier κ a x hx hy, ?_⟩
  change κ.sideParity (floorCell x) = κ.leftValue + 1
  rw [general_floorCell_of_cellInterior a x hx hy]
  exact ha

theorem general_cellInterior_strictLeft
    (κ : TwoEndedCut) (a : Cell) (ha : κ.LeftCell a) (x : Plane)
    (hx : (a.1 : ℝ) < x.1 ∧ x.1 < (a.1 : ℝ) + 1)
    (hy : (a.2 : ℝ) < x.2 ∧ x.2 < (a.2 : ℝ) + 1) :
    x ∈ RealStrictLeft κ := by
  refine ⟨general_cellInterior_off_carrier κ a x hx hy, ?_⟩
  change κ.sideParity (floorCell x) = κ.leftValue
  rw [general_floorCell_of_cellInterior a x hx hy]
  exact ha

/-- The integer clock, rather than a whole real reparametrization, recovers
the orientation of each cut edge. -/
theorem general_isCutStep_of_oriented_real_edge
    (κ : TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c)
    (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    {p q : Point} (hpq : UnitStep p q)
    {s t : ℝ} (hst : s < t)
    (hp : c s = pointToReal p) (hq : c t = pointToReal q)
    (hmid : AffineMap.lineMap (pointToReal p) (pointToReal q)
      (1 / 2 : ℝ) ∈ Set.range c) :
    κ.IsCutStep p q := by
  classical
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses hpq
  have hcut : κ.isCutEdge E := by
    by_contra hnc
    have hoff := appendixB_noncut_unitEdge_interior_off
      κ E hnc (1 / 2 : ℝ) (by norm_num) (by norm_num)
    apply hoff
    have hm := hmid
    rw [hrange] at hm
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · rw [appendixB_lineMap_swap] at hm
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hm
  obtain ⟨k, hk⟩ := hcut
  have hpairs :
      (κ.cutPt k = p ∧ κ.cutPt (k + 1) = q) ∨
        (κ.cutPt k = q ∧ κ.cutPt (k + 1) = p) := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk
    · rcases hk with h | h
      · exact Or.inr h
      · exact Or.inl h
  rcases hpairs with ⟨hkp, hkq⟩ | ⟨hkq, hkp⟩
  · exact ⟨k, hkp, hkq⟩
  · have heq : c (clock k) = pointToReal q := by
      rw [hmodel, hkq]
    have hep : c (clock (k + 1)) = pointToReal p := by
      rw [hmodel, hkp]
    have hs : s = clock (k + 1) := hinj (hp.trans hep.symm)
    have ht : t = clock k := hinj (hq.trans heq.symm)
    have hforward : clock k < clock (k + 1) := hclock (by omega)
    rw [hs, ht] at hst
    exact (lt_asymm hforward hst).elim

/-- A right normal to an oriented cut edge enters its right open flank cell,
at every real interior contact point. -/
theorem general_unitCut_rightNormal
    (κ : TwoEndedCut) (p : Point) (d : Direction 2)
    (hcut : κ.IsCutStep p (p + stepVector d))
    (s r : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hr : 0 < r) (hr' : r < 1) :
    pointToReal p + s • generalRealDirection d +
      r • generalRealDirection (turnRight d) ∈ RealStrictRight κ := by
  have hlabel :
      κ.sideParity (rightCell p (p + stepVector d)) =
        κ.leftValue + 1 :=
    (κ.g1_8.1 p (p + stepVector d) hcut).2
  rcases p with ⟨a, b⟩
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · have hR : κ.RightCell (a, b - 1) := by
      change κ.sideParity (a, b - 1) = κ.leftValue + 1
      simpa only [stepVector_east, Prod.mk_add_mk, add_zero,
        rightCell_east] using hlabel
    apply general_cellInterior_strictRight κ (a, b - 1) hR
    · constructor <;>
        norm_num [pointToReal, turnRight_east] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnRight_east] <;> linarith
  · have hR : κ.RightCell (a - 1, b) := by
      change κ.sideParity (a - 1, b) = κ.leftValue + 1
      simpa only [stepVector_west, Prod.mk_add_mk, add_zero,
        ← sub_eq_add_neg, rightCell_west] using hlabel
    apply general_cellInterior_strictRight κ (a - 1, b) hR
    · constructor <;>
        norm_num [pointToReal, turnRight_west] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnRight_west] <;> linarith
  · have hR : κ.RightCell (a, b) := by
      change κ.sideParity (a, b) = κ.leftValue + 1
      simpa only [stepVector_north, Prod.mk_add_mk, add_zero,
        rightCell_north] using hlabel
    apply general_cellInterior_strictRight κ (a, b) hR
    · constructor <;>
        norm_num [pointToReal, turnRight_north] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnRight_north] <;> linarith
  · have hR : κ.RightCell (a - 1, b - 1) := by
      change κ.sideParity (a - 1, b - 1) = κ.leftValue + 1
      simpa only [stepVector_south, Prod.mk_add_mk, add_zero,
        ← sub_eq_add_neg, rightCell_south] using hlabel
    apply general_cellInterior_strictRight κ (a - 1, b - 1) hR
    · constructor <;>
        norm_num [pointToReal, turnRight_south] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnRight_south] <;> linarith

theorem general_unitCut_leftNormal
    (κ : TwoEndedCut) (p : Point) (d : Direction 2)
    (hcut : κ.IsCutStep p (p + stepVector d))
    (s r : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hr : 0 < r) (hr' : r < 1) :
    pointToReal p + s • generalRealDirection d +
      r • generalRealDirection (turnLeft d) ∈ RealStrictLeft κ := by
  have hlabel :
      κ.sideParity (leftCell p (p + stepVector d)) =
        κ.leftValue :=
    (κ.g1_8.1 p (p + stepVector d) hcut).1
  rcases p with ⟨a, b⟩
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · have hL : κ.LeftCell (a, b) := by
      change κ.sideParity (a, b) = κ.leftValue
      simpa only [stepVector_east, Prod.mk_add_mk, add_zero,
        leftCell_east] using hlabel
    apply general_cellInterior_strictLeft κ (a, b) hL
    · constructor <;>
        norm_num [pointToReal, turnLeft_east] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnLeft_east] <;> linarith
  · have hL : κ.LeftCell (a - 1, b - 1) := by
      change κ.sideParity (a - 1, b - 1) = κ.leftValue
      simpa only [stepVector_west, Prod.mk_add_mk, add_zero,
        ← sub_eq_add_neg, leftCell_west] using hlabel
    apply general_cellInterior_strictLeft κ (a - 1, b - 1) hL
    · constructor <;>
        norm_num [pointToReal, turnLeft_west] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnLeft_west] <;> linarith
  · have hL : κ.LeftCell (a - 1, b) := by
      change κ.sideParity (a - 1, b) = κ.leftValue
      simpa only [stepVector_north, Prod.mk_add_mk, add_zero,
        leftCell_north] using hlabel
    apply general_cellInterior_strictLeft κ (a - 1, b) hL
    · constructor <;>
        norm_num [pointToReal, turnLeft_north] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnLeft_north] <;> linarith
  · have hL : κ.LeftCell (a, b - 1) := by
      change κ.sideParity (a, b - 1) = κ.leftValue
      simpa only [stepVector_south, Prod.mk_add_mk, add_zero,
        ← sub_eq_add_neg, leftCell_south] using hlabel
    apply general_cellInterior_strictLeft κ (a, b - 1) hL
    · constructor <;>
        norm_num [pointToReal, turnLeft_south] <;> linarith
    · constructor <;>
        norm_num [pointToReal, turnLeft_south] <;> linarith

theorem general_straightPiece_isCutStep
    (κ : TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c) (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (p : Point) (h : Direction 2) (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hlocal : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      c (φ r) = pointToReal p + (s + r) • generalRealDirection h) :
    κ.IsCutStep p (p + stepVector h) := by
  have hp : c (φ (-s)) = pointToReal p := by
    rw [hlocal (-s) ⟨by linarith, by linarith⟩]
    simp
  have hq : c (φ (1 - s)) = pointToReal (p + stepVector h) := by
    rw [hlocal (1 - s) ⟨by linarith, by linarith⟩,
      show s + (1 - s) = 1 by ring, one_smul]
    exact (generalRealPoint_add p (stepVector h)).symm
  have hmid : AffineMap.lineMap (pointToReal p)
      (pointToReal (p + stepVector h)) (1 / 2 : ℝ) ∈ Set.range c := by
    refine ⟨φ (1 / 2 - s), ?_⟩
    rw [hlocal (1 / 2 - s) ⟨by linarith, by linarith⟩,
      generalReal_step_lineMap,
      show s + (1 / 2 - s) = (1 / 2 : ℝ) by ring]
  exact general_isCutStep_of_oriented_real_edge
    κ c hinj hrange clock hclock hmodel (unitStep_add_stepVector p h)
    (hφ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith))
    hp hq hmid

theorem general_straight_turn_germs
    (κ : TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c) (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (p : Point) (h : Direction 2) (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hlocal : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      c (φ r) = pointToReal p + (s + r) • generalRealDirection h) :
    ∀ e : Direction 2,
      (signedOutgoingOrder .positive h h e → ∀ r : ℝ, 0 < r → r < 1 →
        pointToReal p + s • generalRealDirection h +
          r • generalRealDirection e ∈ RealStrictRight κ) ∧
      (signedOutgoingOrder .positive h e h → ∀ r : ℝ, 0 < r → r < 1 →
        pointToReal p + s • generalRealDirection h +
          r • generalRealDirection e ∈ RealStrictLeft κ) := by
  have hcut := general_straightPiece_isCutStep
    κ c hinj hrange clock hclock hmodel φ hφ p h s hs hs' hlocal
  intro e
  constructor
  · intro hturn r hr hr'
    rw [(general_signedOrder_straight_right h e).mp hturn]
    exact general_unitCut_rightNormal κ p h hcut s r hs hs' hr hr'
  · intro hturn r hr hr'
    rw [(general_signedOrder_straight_left h e).mp hturn]
    exact general_unitCut_leftNormal κ p h hcut s r hs hs' hr hr'

theorem general_local_no_backtrack
    (c : ℝ → Plane) (hinj : Function.Injective c)
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (x : Plane) (h o : Direction 2)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) 0,
      c (φ r) = x + r • generalRealDirection h)
    (hpos : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      c (φ r) = x + r • generalRealDirection o) :
    o ≠ h.opposite := by
  intro ho
  have heq : c (φ (-1)) = c (φ 1) := by
    rw [hneg (-1) ⟨le_rfl, by norm_num⟩,
      hpos 1 ⟨by norm_num, le_rfl⟩, ho,
      generalRealDirection_opposite, neg_one_smul, one_smul]
  exact (ne_of_lt (hφ ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, le_rfl⟩ (by norm_num))) (hinj heq)

theorem general_vertex_turn_germs
    (κ : TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c) (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (p : Point) (h o : Direction 2)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) 0,
      c (φ r) = pointToReal p + r • generalRealDirection h)
    (hpos : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      c (φ r) = pointToReal p + r • generalRealDirection o) :
    ∀ e : Direction 2,
      (signedOutgoingOrder .positive h o e → ∀ r : ℝ, 0 < r → r < 1 →
        pointToReal p + r • generalRealDirection e ∈ RealStrictRight κ) ∧
      (signedOutgoingOrder .positive h e o → ∀ r : ℝ, 0 < r → r < 1 →
        pointToReal p + r • generalRealDirection e ∈ RealStrictLeft κ) := by
  have hzero : c (φ 0) = pointToReal p := by
    simpa using hneg 0 ⟨by norm_num, le_rfl⟩
  have hprev : c (φ (-1)) = pointToReal (p - stepVector h) := by
    rw [hneg (-1) ⟨le_rfl, by norm_num⟩,
      generalRealPoint_sub, neg_one_smul]
    simp only [generalRealDirection, sub_eq_add_neg]
  have hnext : c (φ 1) = pointToReal (p + stepVector o) := by
    rw [hpos 1 ⟨by norm_num, le_rfl⟩, one_smul]
    exact (generalRealPoint_add p (stepVector o)).symm
  have hprevMid : AffineMap.lineMap (pointToReal (p - stepVector h))
      (pointToReal p) (1 / 2 : ℝ) ∈ Set.range c := by
    refine ⟨φ (-(1 / 2)), ?_⟩
    rw [hneg (-(1 / 2)) ⟨by norm_num, by norm_num⟩,
      generalRealPoint_sub]
    apply Prod.ext <;>
      simp [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
        AffineMap.lineMap_apply_ring, generalRealDirection] <;> ring
  have hnextMid : AffineMap.lineMap (pointToReal p)
      (pointToReal (p + stepVector o)) (1 / 2 : ℝ) ∈ Set.range c := by
    refine ⟨φ (1 / 2), ?_⟩
    rw [hpos (1 / 2) ⟨by norm_num, by norm_num⟩,
      generalReal_step_lineMap]
  have hunit : UnitStep (p - stepVector h) p := by
    simpa only [sub_add_cancel] using
      unitStep_add_stepVector (p - stepVector h) h
  have hfirst : κ.IsCutStep (p - stepVector h) p :=
    general_isCutStep_of_oriented_real_edge
      κ c hinj hrange clock hclock hmodel hunit
      (hφ ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num))
      hprev hzero hprevMid
  have hsecond : κ.IsCutStep p (p + stepVector o) :=
    general_isCutStep_of_oriented_real_edge
      κ c hinj hrange clock hclock hmodel (unitStep_add_stepVector p o)
      (hφ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, le_rfl⟩ (by norm_num))
      hzero hnext hnextMid
  intro e
  constructor
  · intro hturn r hr hr'
    have hne : e ≠ o := by
      intro he
      subst e
      exact (Nat.lt_irrefl _) hturn.2.2
    obtain ⟨E, hE, hnc, hR, _⟩ :=
      appendixB_outgoing_edge_classification κ
        (u := p - stepVector h) (p := p) (v := p + stepVector o)
        (q := p + stepVector e) (h := h) (o := o) (e := e)
        hfirst hsecond (by abel) rfl rfl hturn.2.1 hne
    have hmem := appendixB_noncut_traversedEdge_strictRight
      κ E hE hnc (hR.mpr hturn) r hr hr'
    simpa only [generalReal_step_lineMap] using hmem
  · intro hturn r hr hr'
    have hne : e ≠ o := by
      intro he
      subst e
      exact (Nat.lt_irrefl _) hturn.2.2
    obtain ⟨E, hE, hnc, _, hL⟩ :=
      appendixB_outgoing_edge_classification κ
        (u := p - stepVector h) (p := p) (v := p + stepVector o)
        (q := p + stepVector e) (h := h) (o := o) (e := e)
        hfirst hsecond (by abel) rfl rfl hturn.1 hne
    have hmem := appendixB_noncut_traversedEdge_strictLeft
      κ E hE hnc (hL.mpr hturn) r hr hr'
    simpa only [generalReal_step_lineMap] using hmem

namespace Printed

/-- The actual normalized E needs only a positive initial subsegment
of the departure edge. -/
theorem general_E_turnsFromInto_of_short_germ
    (a : Position 2) (rest : List (Position 2)) (i : Fin rest.length)
    {c : ℝ → Plane} {A : Set Plane} {w : ℝ}
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hcontact : c w = toReal (vertexAt a rest i.val))
    (hshore : ∀ r : ℝ, 0 < r → r < δ →
      AffineMap.lineMap (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1))) r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c (E a rest) A
      ((i.val : ℝ) / (rest.length : ℝ)) w := by
  have hk : 0 < rest.length := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hkR : (0 : ℝ) < (rest.length : ℝ) := by exact_mod_cast hk
  have hk0 : (rest.length : ℝ) ≠ 0 := ne_of_gt hkR
  let z : ℝ := (i.val : ℝ) / (rest.length : ℝ)
  let ε : ℝ := δ / (2 * (rest.length : ℝ))
  have hε : 0 < ε := by
    exact div_pos hδ (mul_pos (by norm_num) hkR)
  have hzmul : z * (rest.length : ℝ) = (i.val : ℝ) := by
    exact div_mul_cancel₀ _ hk0
  have hεmul : ε * (rest.length : ℝ) = δ / 2 := by
    dsimp [ε]
    field_simp [hk0] <;> ring
  have hpiece : ∀ t : ℝ, z ≤ t → t ≤ z + ε →
      t ∈ pieceInterval rest.length i := by
    intro t hlo hhi
    constructor
    · exact hlo
    · change t ≤ ((i.val + 1 : ℕ) : ℝ) / (rest.length : ℝ)
      apply (le_div_iff₀ hkR).2
      have hmul := mul_le_mul_of_nonneg_right hhi hkR.le
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith [hzmul, hεmul, hmul]
  have hz : E a rest z = toReal (vertexAt a rest i.val) :=
    E_vertexTime a rest i.isLt.le
  change TurnsFromInto c (E a rest) A z w
  refine ⟨E_continuous a rest, hz.trans hcontact.symm, ε, hε, ?_, ?_⟩
  · rw [E_eq_on_piece a rest i (hpiece (z + ε) (by linarith) le_rfl)]
    have hmid : (z + ε) * (rest.length : ℝ) - (i.val : ℝ) = δ / 2 := by
      nlinarith [hzmul, hεmul]
    rw [hmid]
    exact hshore (δ / 2) (by linarith) (by linarith)
  · intro t ht
    rw [E_eq_on_piece a rest i (hpiece t ht.1.le ht.2.le)]
    have hlo := mul_lt_mul_of_pos_right ht.1 hkR
    have hhi := mul_lt_mul_of_pos_right ht.2 hkR
    apply hA
    apply hshore
    · nlinarith [hzmul, hlo]
    · nlinarith [hzmul, hεmul, hhi]

theorem general_EUnit_turnsFromInto_of_short_germ
    (a : Position 2) (rest : List (Position 2)) (i : Fin rest.length)
    {c : ℝ → Plane} {A : Set Plane} {w : ℝ}
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hcontact : c w = toReal (vertexAt a rest i.val))
    (hshore : ∀ r : ℝ, 0 < r → r < δ →
      AffineMap.lineMap (toReal (vertexAt a rest i.val))
        (toReal (vertexAt a rest (i.val + 1))) r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c (EUnit a rest) A (i.val : ℝ) w := by
  have hhalf_pos : 0 < δ / 2 := by
    linarith only [hδ]
  have hhalf_le : δ / 2 ≤ 1 := by
    linarith only [hδ']
  have hhalf_lt : δ / 2 < δ := by
    linarith only [hδ]
  have hz : EUnit a rest (i.val : ℝ) =
      toReal (vertexAt a rest i.val) := by
    rw [EUnit_eq_on_piece a rest i ⟨le_rfl, by linarith⟩]
    simp
  refine ⟨EUnit_continuous a rest, hz.trans hcontact.symm,
    δ / 2, hhalf_pos, ?_, ?_⟩
  · have hendTime : (i.val : ℝ) + δ / 2 ∈
        Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
      constructor
      · linarith only [hhalf_pos]
      · linarith only [hhalf_le]
    rw [EUnit_eq_on_piece a rest i hendTime,
      show (i.val : ℝ) + δ / 2 - (i.val : ℝ) = δ / 2 by ring]
    exact hshore (δ / 2) hhalf_pos hhalf_lt
  · intro t ht
    rcases ht with ⟨htlo, hthi⟩
    have hpiece : t ∈
        Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
      constructor
      · exact htlo.le
      · linarith only [hthi, hhalf_le]
    rw [EUnit_eq_on_piece a rest i hpiece]
    apply hA
    apply hshore
    · linarith only [htlo]
    · linarith only [hthi, hhalf_lt]

end Printed

/-! ## Real contact points, including interiors of grid edges -/

theorem general_horizontal_half_direction
    (κ : Planar.TwoEndedCut) (a : Planar.Point)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (d : Direction 2) (r : ℝ)
    (hr : r = 1 / 2 ∨ r = -(1 / 2))
    (hmem : (((a.1 : ℝ) + s, (a.2 : ℝ)) +
      r • generalRealDirection d : Plane) ∈ realCarrier κ) :
    d = east ∨ d = west := by
  have hup : (((a.1 : ℝ) + s, (a.2 : ℝ) + 1 / 2) : Plane)
      ∉ realCarrier κ := by
    apply general_cellInterior_off_carrier κ a
    · constructor <;> dsimp <;> linarith
    · constructor <;> dsimp <;> linarith
  have hdown : (((a.1 : ℝ) + s, (a.2 : ℝ) - 1 / 2) : Plane)
      ∉ realCarrier κ := by
    apply general_cellInterior_off_carrier κ (a.1, a.2 - 1)
    · constructor <;> dsimp <;> linarith
    · constructor <;> dsimp <;> push_cast <;> linarith
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases hr with rfl | rfl
    · exact (hup (by simpa using hmem)).elim
    · exact (hdown (by simpa [sub_eq_add_neg] using hmem)).elim
  · rcases hr with rfl | rfl
    · exact (hdown (by simpa [sub_eq_add_neg] using hmem)).elim
    · exact (hup (by simpa using hmem)).elim

theorem general_vertical_half_direction
    (κ : Planar.TwoEndedCut) (a : Planar.Point)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (d : Direction 2) (r : ℝ)
    (hr : r = 1 / 2 ∨ r = -(1 / 2))
    (hmem : (((a.1 : ℝ), (a.2 : ℝ) + s) +
      r • generalRealDirection d : Plane) ∈ realCarrier κ) :
    d = north ∨ d = south := by
  have hright : (((a.1 : ℝ) + 1 / 2, (a.2 : ℝ) + s) : Plane)
      ∉ realCarrier κ := by
    apply general_cellInterior_off_carrier κ a
    · constructor <;> dsimp <;> linarith
    · constructor <;> dsimp <;> linarith
  have hleft : (((a.1 : ℝ) - 1 / 2, (a.2 : ℝ) + s) : Plane)
      ∉ realCarrier κ := by
    apply general_cellInterior_off_carrier κ (a.1 - 1, a.2)
    · constructor <;> dsimp <;> push_cast <;> linarith
    · constructor <;> dsimp <;> linarith
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · rcases hr with rfl | rfl
    · exact (hright (by simpa using hmem)).elim
    · exact (hleft (by simpa [sub_eq_add_neg] using hmem)).elim
  · rcases hr with rfl | rfl
    · exact (hleft (by simpa [sub_eq_add_neg] using hmem)).elim
    · exact (hright (by simpa using hmem)).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem general_straight_contact_germs
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c) (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (x : Plane) (p : Planar.Point) (h : Direction 2)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hx : x = pointToReal p + s • generalRealDirection h)
    (hlocal : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      c (φ r) = x + r • generalRealDirection h) :
    ∀ e : Direction 2,
      (signedOutgoingOrder .positive h h e →
        ∀ r : ℝ, 0 < r → r < 1 →
          x + r • generalRealDirection e ∈ RealStrictRight κ) ∧
      (signedOutgoingOrder .positive h e h →
        ∀ r : ℝ, 0 < r → r < 1 →
          x + r • generalRealDirection e ∈ RealStrictLeft κ) := by
  have hformula : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      c (φ r) = pointToReal p + (s + r) • generalRealDirection h := by
    intro r hr
    rw [hlocal r hr, hx, add_smul, add_assoc]
  simpa only [← hx] using
    general_straight_turn_germs κ c hinj hrange clock hclock hmodel
      φ hφ p h s hs hs' hformula

theorem general_local_turn_germs
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hinj : Function.Injective c) (hrange : Set.range c = realCarrier κ)
    (clock : ℤ → ℝ) (hclock : StrictMono clock)
    (hmodel : ∀ k, c (clock k) = pointToReal (κ.cutPt k))
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc (-1 : ℝ) 1))
    (x : Plane) (h o : Direction 2)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) 0,
      c (φ r) = x + r • generalRealDirection h)
    (hpos : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      c (φ r) = x + r • generalRealDirection o) :
    ∀ e : Direction 2,
      (signedOutgoingOrder .positive h o e →
        ∀ r : ℝ, 0 < r → r < 1 →
          x + r • generalRealDirection e ∈ RealStrictRight κ) ∧
      (signedOutgoingOrder .positive h e o →
        ∀ r : ℝ, 0 < r → r < 1 →
          x + r • generalRealDirection e ∈ RealStrictLeft κ) := by
  classical
  by_cases hgrid : ∃ p : Planar.Point, x = pointToReal p
  · rcases hgrid with ⟨p, rfl⟩
    exact general_vertex_turn_germs κ c hinj hrange clock hclock hmodel
      φ hφ p h o hneg hpos
  have hnb :=
    general_local_no_backtrack c hinj φ hφ x h o hneg hpos
  have hcarrier : x ∈ realCarrier κ := by
    rw [← hrange]
    refine ⟨φ 0, ?_⟩
    simpa only [zero_smul, add_zero] using
      hneg 0 ⟨by norm_num, le_rfl⟩
  have hminus :
      x + (-(1 / 2 : ℝ)) • generalRealDirection h ∈ realCarrier κ := by
    rw [← hrange]
    exact ⟨φ (-(1 / 2 : ℝ)), hneg _ ⟨by norm_num, by norm_num⟩⟩
  have hplus :
      x + (1 / 2 : ℝ) • generalRealDirection o ∈ realCarrier κ := by
    rw [← hrange]
    exact ⟨φ (1 / 2 : ℝ), hpos _ ⟨by norm_num, by norm_num⟩⟩
  have hstraight : ∃ (p : Planar.Point) (s : ℝ),
      0 < s ∧ s < 1 ∧ o = h ∧
        x = pointToReal p + s • generalRealDirection h := by
    change ∃ E : Planar.UnitEdge, κ.isCutEdge E ∧
      x ∈ segment ℝ (pointToReal E.base) (pointToReal E.tip) at hcarrier
    rcases hcarrier with ⟨E, _, hmem⟩
    cases E with
    | horizontal a =>
        have hseg := (mem_horizontal_segment_iff a x).mp hmem
        let s : ℝ := x.1 - (a.1 : ℝ)
        have hs : 0 < s := by
          by_contra hbad
          have heq : x.1 = (a.1 : ℝ) := by
            dsimp [s] at hbad
            linarith [hseg.2.1]
          exact hgrid ⟨a, Prod.ext heq hseg.1⟩
        have hs' : s < 1 := by
          by_contra hbad
          have heq : x.1 = ((a.1 + 1 : ℤ) : ℝ) := by
            push_cast
            dsimp [s] at hbad
            linarith [hseg.2.2]
          exact hgrid ⟨(a.1 + 1, a.2), Prod.ext heq hseg.1⟩
        have hxeq : x = ((a.1 : ℝ) + s, (a.2 : ℝ)) := by
          apply Prod.ext
          · dsimp [s]
            ring
          · exact hseg.1
        rw [hxeq] at hminus hplus
        have hh := general_horizontal_half_direction κ a s hs hs'
          h (-(1 / 2)) (Or.inr rfl) hminus
        have ho := general_horizontal_half_direction κ a s hs hs'
          o (1 / 2) (Or.inl rfl) hplus
        have hoh : o = h := by
          rcases hh with rfl | rfl <;> rcases ho with rfl | rfl
          · rfl
          · exact (hnb (by decide)).elim
          · exact (hnb (by decide)).elim
          · rfl
        rcases hh with rfl | rfl
        · refine ⟨a, s, hs, hs', hoh, ?_⟩
          rw [hxeq]
          apply Prod.ext <;> simp [pointToReal]
        · refine ⟨(a.1 + 1, a.2), 1 - s,
            by linarith, by linarith, hoh, ?_⟩
          rw [hxeq]
          apply Prod.ext <;> simp [pointToReal] <;> ring
    | vertical a =>
        have hseg := (mem_vertical_segment_iff a x).mp hmem
        let s : ℝ := x.2 - (a.2 : ℝ)
        have hs : 0 < s := by
          by_contra hbad
          have heq : x.2 = (a.2 : ℝ) := by
            dsimp [s] at hbad
            linarith [hseg.2.1]
          exact hgrid ⟨a, Prod.ext hseg.1 heq⟩
        have hs' : s < 1 := by
          by_contra hbad
          have heq : x.2 = ((a.2 + 1 : ℤ) : ℝ) := by
            push_cast
            dsimp [s] at hbad
            linarith [hseg.2.2]
          exact hgrid ⟨(a.1, a.2 + 1), Prod.ext hseg.1 heq⟩
        have hxeq : x = ((a.1 : ℝ), (a.2 : ℝ) + s) := by
          apply Prod.ext
          · exact hseg.1
          · dsimp [s]
            ring
        rw [hxeq] at hminus hplus
        have hh := general_vertical_half_direction κ a s hs hs'
          h (-(1 / 2)) (Or.inr rfl) hminus
        have ho := general_vertical_half_direction κ a s hs hs'
          o (1 / 2) (Or.inl rfl) hplus
        have hoh : o = h := by
          rcases hh with rfl | rfl <;> rcases ho with rfl | rfl
          · rfl
          · exact (hnb (by decide)).elim
          · exact (hnb (by decide)).elim
          · rfl
        rcases hh with rfl | rfl
        · refine ⟨a, s, hs, hs', hoh, ?_⟩
          rw [hxeq]
          apply Prod.ext <;> simp [pointToReal]
        · refine ⟨(a.1, a.2 + 1), 1 - s,
            by linarith, by linarith, hoh, ?_⟩
          rw [hxeq]
          apply Prod.ext <;> simp [pointToReal] <;> ring
  rcases hstraight with ⟨p, s, hs, hs', hoh, hx⟩
  subst o
  apply general_straight_contact_germs κ c hinj hrange clock hclock hmodel
    φ hφ x p h s hs hs' hx
  intro r hr
  by_cases hzero : r ≤ 0
  · exact hneg r ⟨hr.1, hzero⟩
  · exact hpos r ⟨(lt_of_not_ge hzero).le, hr.2⟩

/-! ## Original finite paths and the two actual embedding clocks -/

theorem appendixBNormalize_lineMap_start
    (o a b v : Plane) (hb : b = a + v) (r : ℝ) :
    appendixBNormalize o (AffineMap.lineMap a b (r / 2)) =
      appendixBNormalize o a + r • v := by
  rw [hb]
  apply Prod.ext <;>
    simp [appendixBNormalize, AffineMap.fst_lineMap,
      AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring

theorem appendixBNormalize_lineMap_finish
    (o a b v : Plane) (hb : b = a + v) (r : ℝ) :
    appendixBNormalize o (AffineMap.lineMap a b (1 + r / 2)) =
      appendixBNormalize o b + r • v := by
  rw [hb]
  apply Prod.ext <;>
    simp [appendixBNormalize, AffineMap.fst_lineMap,
      AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring] <;> ring

/-- Only a half edge on either side of the finite-path vertex is needed. -/
theorem general_orientedContains_local
    (o : Plane) (c : ℝ → Plane) (P : SimpleLatticePolyline)
    (hcontains : OrientedCurveContains c (Printed.E P.first P.rest))
    (i : ℕ) (hi : 0 < i) (hiP : i < P.rest.length)
    (hprev : Adjacent (vertexAt P.first P.rest (i - 1))
      (vertexAt P.first P.rest i))
    (hnext : Adjacent (vertexAt P.first P.rest i)
      (vertexAt P.first P.rest (i + 1))) :
    ∃ ψ : ℝ → ℝ,
      StrictMonoOn ψ (Set.Icc (-1 : ℝ) 1) ∧
      c (ψ 0) = toReal (vertexAt P.first P.rest i) ∧
      (∀ r ∈ Set.Icc (-1 : ℝ) 0,
        appendixBNormalize o (c (ψ r)) =
          appendixBNormalize o (toReal (vertexAt P.first P.rest i)) +
            r • generalRealDirection (incomingHeading hprev)) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        appendixBNormalize o (c (ψ r)) =
          appendixBNormalize o (toReal (vertexAt P.first P.rest i)) +
            r • generalRealDirection (incomingHeading hnext)) := by
  obtain ⟨φ, hmono, hφ⟩ := hcontains
  have hn : (0 : ℝ) < (P.rest.length : ℝ) := by
    exact_mod_cast (show 0 < P.rest.length by omega)
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  have hiPR : (i : ℝ) + 1 ≤ (P.rest.length : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hiP)
  have hprevR : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
    exact_mod_cast (show i - 1 + 1 = i by omega)
  let ψ : ℝ → ℝ := fun r =>
    φ (((i : ℝ) + r / 2) / (P.rest.length : ℝ))
  have hmem : ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      ((i : ℝ) + r / 2) / (P.rest.length : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    constructor
    · exact div_nonneg (by linarith [hr.1]) hn.le
    · apply (div_le_one hn).mpr
      linarith [hr.2]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    apply hmono (hmem r hr) (hmem s hs)
    apply (div_lt_div_iff_of_pos_right hn).mpr
    linarith
  · change c (φ (((i : ℝ) + 0 / 2) / (P.rest.length : ℝ))) = _
    simp only [zero_div, add_zero]
    rw [hφ _ (normalized_vertexTime_mem (by omega) hiP.le)]
    exact Printed.E_vertexTime P.first P.rest hiP.le
  · intro r hr
    have hmem' := hmem r ⟨hr.1, by linarith [hr.2]⟩
    have hpiece : (i : ℝ) + r / 2 ∈
        Set.Icc ((i - 1 : ℕ) : ℝ) (((i - 1 : ℕ) : ℝ) + 1) := by
      constructor <;> linarith [hr.1, hr.2]
    calc
      appendixBNormalize o (c (ψ r)) =
          appendixBNormalize o
            (Printed.EUnit P.first P.rest ((i : ℝ) + r / 2)) := by
          exact congrArg (appendixBNormalize o) (hφ _ hmem')
      _ = appendixBNormalize o
          (AffineMap.lineMap
            (toReal (vertexAt P.first P.rest (i - 1)))
            (toReal (vertexAt P.first P.rest i)) (1 + r / 2)) := by
          rw [Printed.EUnit_eq_on_piece P.first P.rest
            ⟨i - 1, by omega⟩ hpiece]
          rw [show i - 1 + 1 = i by omega,
            show (i : ℝ) + r / 2 - ((i - 1 : ℕ) : ℝ) =
              1 + r / 2 by linarith]
      _ = _ := appendixBNormalize_lineMap_finish o _ _ _
        (general_toReal_adjacent hprev) r
  · intro r hr
    have hmem' := hmem r ⟨by linarith [hr.1], hr.2⟩
    have hpiece : (i : ℝ) + r / 2 ∈
        Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
      constructor <;> linarith [hr.1, hr.2]
    calc
      appendixBNormalize o (c (ψ r)) =
          appendixBNormalize o
            (Printed.EUnit P.first P.rest ((i : ℝ) + r / 2)) := by
          exact congrArg (appendixBNormalize o) (hφ _ hmem')
      _ = appendixBNormalize o
          (AffineMap.lineMap
            (toReal (vertexAt P.first P.rest i))
            (toReal (vertexAt P.first P.rest (i + 1))) (r / 2)) := by
          rw [Printed.EUnit_eq_on_piece P.first P.rest ⟨i, hiP⟩ hpiece,
            show (i : ℝ) + r / 2 - (i : ℝ) = r / 2 by ring]
      _ = _ := appendixBNormalize_lineMap_start o _ _ _
        (general_toReal_adjacent hnext) r


theorem general_normalized_left_membership
    (o : Plane) (κ : TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) = realCarrier κ)
    (hs : κ.d0 = .negative) (hn : κ.d1 = .positive)
    (xL : ℝ) (hL : ∀ t : ℝ, xL < (c t).1) (x : Plane) :
    x ∈ CurveStrictLeft c xL ↔ appendixBNormalize o x ∈ RealStrictLeft κ := by
  let Φ := appendixBNormalizeHomeomorph o
  have heq : CurveStrictLeft c xL = Φ ⁻¹' RealStrictLeft κ := by
    change CurveStrictSideFrom c (xL, 0) = _
    exact (curveStrictSideFrom_homeomorph Φ c (xL, 0)).trans
      (congrArg (fun A : Set Plane => Φ ⁻¹' A)
        (curveStrictSideFrom_eq_realStrictLeft κ (fun t => Φ (c t))
          hrange hs hn (appendixBNormalize_westReference o κ c hrange xL hL)))
  exact Iff.of_eq (congrArg (fun A : Set Plane => x ∈ A) heq)

theorem general_normalized_right_membership
    (o : Plane) (κ : TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range (fun t => appendixBNormalize o (c t)) = realCarrier κ)
    (hs : κ.d0 = .negative) (hn : κ.d1 = .positive)
    (xR : ℝ) (hR : ∀ t : ℝ, (c t).1 < xR) (x : Plane) :
    x ∈ CurveStrictRight c xR ↔ appendixBNormalize o x ∈ RealStrictRight κ := by
  let Φ := appendixBNormalizeHomeomorph o
  have heq : CurveStrictRight c xR = Φ ⁻¹' RealStrictRight κ := by
    change CurveStrictSideFrom c (xR, 0) = _
    exact (curveStrictSideFrom_homeomorph Φ c (xR, 0)).trans
      (congrArg (fun A : Set Plane => Φ ⁻¹' A)
        (curveStrictSideFrom_eq_realStrictRight κ (fun t => Φ (c t))
          hrange hs hn (appendixBNormalize_eastReference o κ c hrange xR hR)))
  exact Iff.of_eq (congrArg (fun A : Set Plane => x ∈ A) heq)

/-- Post-Definition-14 right-turn consistency, with S35's side of the
reference curve and no integral-witness premise. Both printed clocks are explicit. -/
theorem definition14_right_of_finitePath_general
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (P Q : SimpleLatticePolyline)
    (hcontains : OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsRight P Q)
    (xR : ℝ) (hR : ∀ t : ℝ, (c t).1 < xR) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsRight c (Printed.E Q.first Q.rest) xR
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsRight c (Printed.EUnit Q.first Q.rest) xR
            (i : ℝ) w := by
  obtain ⟨o, κ, clock, hs, hn, hrange, hclock, hmodel⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_model c hc
  obtain ⟨i, hi, hiP, hiQ, hprefix, hprev, hnext, hdepart, horder⟩ := hturn
  obtain ⟨ψ, hψ, hw, hneg, hpos⟩ :=
    general_orientedContains_local o c P hcontains i hi hiP hprev hnext
  have hlocal := general_local_turn_germs
    κ (fun t => appendixBNormalize o (c t))
    ((appendixBNormalize_injective o).comp hc.2.1)
    hrange clock hclock hmodel ψ hψ
    (appendixBNormalize o (toReal (vertexAt P.first P.rest i)))
    (incomingHeading hprev) (incomingHeading hnext) hneg hpos
  have hwQ : c (ψ 0) = toReal (vertexAt Q.first Q.rest i) :=
    hw.trans (congrArg toReal (hprefix i le_rfl).symm)
  have hgerm : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      AffineMap.lineMap
        (toReal (vertexAt Q.first Q.rest i))
        (toReal (vertexAt Q.first Q.rest (i + 1))) r ∈ CurveStrictRight c xR := by
    intro r hr hrhalf
    apply (general_normalized_right_membership o κ c hrange hs hn xR hR _).mpr
    rw [hprefix i le_rfl]
    have hnorm :=
      appendixBNormalize_lineMap_start o
        (toReal (vertexAt P.first P.rest i))
        (toReal (vertexAt Q.first Q.rest (i + 1)))
        (generalRealDirection (incomingHeading hdepart))
        (general_toReal_adjacent hdepart) (2 * r)
    rw [show (2 * r) / 2 = r by ring] at hnorm
    rw [hnorm]
    exact (hlocal (incomingHeading hdepart)).1 horder
      (2 * r) (by linarith) (by linarith)
  have hA : CurveStrictRight c xR ⊆ (Set.range c)ᶜ := by
    intro x hx
    exact (show JoinedIn (Set.range c)ᶜ (xR, 0) x from hx).target_mem
  refine ⟨i, hi, hiP, hiQ, ψ 0, ?_, ?_⟩
  · exact Printed.general_E_turnsFromInto_of_short_germ
      Q.first Q.rest ⟨i, hiQ⟩ (1 / 2) (by norm_num) (by norm_num) hwQ hgerm hA
  · exact Printed.general_EUnit_turnsFromInto_of_short_germ
      Q.first Q.rest ⟨i, hiQ⟩ (1 / 2) (by norm_num) (by norm_num) hwQ hgerm hA

/-- Post-Definition-14 left-turn consistency at the same full curve scope. -/
theorem definition14_left_of_finitePath_general
    (c : ℝ → Plane) (hc : SimpleInfiniteAlmostVertical c)
    (P Q : SimpleLatticePolyline)
    (hcontains : OrientedCurveContains c (Printed.E P.first P.rest))
    (hturn : FinitePathTurnsLeft P Q)
    (xL : ℝ) (hL : ∀ t : ℝ, xL < (c t).1) :
    ∃ i : ℕ,
      0 < i ∧ i < P.rest.length ∧ i < Q.rest.length ∧
        ∃ w : ℝ,
          CurveTurnsLeft c (Printed.E Q.first Q.rest) xL
            ((i : ℝ) / (Q.rest.length : ℝ)) w ∧
          CurveTurnsLeft c (Printed.EUnit Q.first Q.rest) xL
            (i : ℝ) w := by
  obtain ⟨o, κ, clock, hs, hn, hrange, hclock, hmodel⟩ :=
    simpleInfiniteAlmostVertical_exists_normalized_model c hc
  obtain ⟨i, hi, hiP, hiQ, hprefix, hprev, hnext, hdepart, horder⟩ := hturn
  obtain ⟨ψ, hψ, hw, hneg, hpos⟩ :=
    general_orientedContains_local o c P hcontains i hi hiP hprev hnext
  have hlocal := general_local_turn_germs
    κ (fun t => appendixBNormalize o (c t))
    ((appendixBNormalize_injective o).comp hc.2.1)
    hrange clock hclock hmodel ψ hψ
    (appendixBNormalize o (toReal (vertexAt P.first P.rest i)))
    (incomingHeading hprev) (incomingHeading hnext) hneg hpos
  have hwQ : c (ψ 0) = toReal (vertexAt Q.first Q.rest i) :=
    hw.trans (congrArg toReal (hprefix i le_rfl).symm)
  have hgerm : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      AffineMap.lineMap
        (toReal (vertexAt Q.first Q.rest i))
        (toReal (vertexAt Q.first Q.rest (i + 1))) r ∈ CurveStrictLeft c xL := by
    intro r hr hrhalf
    apply (general_normalized_left_membership o κ c hrange hs hn xL hL _).mpr
    rw [hprefix i le_rfl]
    have hnorm :=
      appendixBNormalize_lineMap_start o
        (toReal (vertexAt P.first P.rest i))
        (toReal (vertexAt Q.first Q.rest (i + 1)))
        (generalRealDirection (incomingHeading hdepart))
        (general_toReal_adjacent hdepart) (2 * r)
    rw [show (2 * r) / 2 = r by ring] at hnorm
    rw [hnorm]
    exact (hlocal (incomingHeading hdepart)).2 horder
      (2 * r) (by linarith) (by linarith)
  have hA : CurveStrictLeft c xL ⊆ (Set.range c)ᶜ := by
    intro x hx
    exact (show JoinedIn (Set.range c)ᶜ (xL, 0) x from hx).target_mem
  refine ⟨i, hi, hiP, hiQ, ψ 0, ?_, ?_⟩
  · exact Printed.general_E_turnsFromInto_of_short_germ
      Q.first Q.rest ⟨i, hiQ⟩ (1 / 2) (by norm_num) (by norm_num) hwQ hgerm hA
  · exact Printed.general_EUnit_turnsFromInto_of_short_germ
      Q.first Q.rest ⟨i, hiQ⟩ (1 / 2) (by norm_num) (by norm_num) hwQ hgerm hA


/-! ## Existing counterexamples to the unrepaired text -/

/-- S28: the two printed extremal-column anchors both lie on this curve. -/
theorem appendixB_recorded_anchor_counterexample :
    SimpleInfiniteAlmostVertical appendixBVerticalLine ∧
      ((1, 0) : Plane) ∉
        CurveClosedLeft appendixBVerticalLine 0 ∪
          CurveClosedRight appendixBVerticalLine 0 :=
  ⟨appendixB_vertical_is_definition12, appendixB_vertical_printed_union_misses⟩

/-- S35: a corrected right turn exists, whereas the printed self-side target
is impossible even for this explicit vertical/horizontal pair. -/
theorem appendixB_recorded_self_side_counterexample :
    CurveTurnsRight
      (fun t : ℝ => ((0, t) : Plane))
      (fun t : ℝ => ((t, 0) : Plane)) 1 0 0 ∧
    ¬ TurnsFromInto
      (fun t : ℝ => ((0, t) : Plane))
      (fun t : ℝ => ((t, 0) : Plane))
      (CurveStrictSideFrom (fun t : ℝ => ((t, 0) : Plane)) (1, 0)) 0 0 :=
  ⟨vertical_horizontal_curve_turns_right,
    not_turnsFromInto_own_strictSide _ _ _ _ _⟩

end
end Tile.Geometry.RealPlane
