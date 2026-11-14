/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Sides
import Tile.ATAM.Transport2D

/-!
# MRW20 §4 notions under whole-system lattice symmetries (SL4 consumers)

MRW20 PLAN v10 §4 row **SL4** (consumers nodes 39, 42–44, 45), the paper's "by symmetry"
steps in §4: Lemma 4.2's mirror flip (mrw. 2499–2510), Lemma 4.3's vertical mirror
(mrw. 2554), Corollary 4.4 "rotated" (mrw. 2571–2576), Lemma 4.5 "without loss of
generality … up" (mrw. 2586–2587), Theorem 4.6 Case 1 (mrw. 2633–2635, 2735).

`ATAM/Transport2D` (SL4) transports systems, states, production, typed paths, anchoring,
conflicts, pump words and `VisibleFrom`.  This module adds the MRW20 notions on top: for a
lattice symmetry `g`, the image system `g.system S` and image path `g.path P`

* positions: `pathPos (g.path P) a = g.pos (pathPos P a)` (`pathPos_path`);
* the repaired obstacle set is carried into the image of the source obstacle set
  (`obstacles_path_subset`), so repaired visibility is pushed forward with the viewing
  direction (`GlueVisible.map`); pointing directions likewise (`GluePoints.map`), and glue
  types are unchanged (`glueType_path`);
* producibility is pushed forward (`ProduciblePath.map`);
* the conclusion is pulled back (`pumpable_of_map`, `fragilePath_of_map`,
  `pumpableOrFragile_of_map`).  These are the backward halves of SL4's
  `pumpable_transport_iff` / `fragilePath_transport_iff` (`MRW20/Transport`); that module
  cannot be imported together with `MRW20/Shield` at a0ad68180 / f1f25979f (both declare
  `Tile.MRW20.pumpable_of_take`), so the two halves are proved here from `ATAM/Transport2D`
  directly.  Once the clash is resolved they can be replaced by the SL4 iffs.

Hypotheses travel forward and conclusions backward, which is the shape of every
"without loss of generality" step; no statement here assumes a particular symmetry.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label]

namespace LatticeTransport

variable (g : LatticeSymmetry 2)

section Positions

variable {law : Model.InteractionLaw (GluePort Label)}

theorem pathNode_path (P : TypedPath 2 law) (a : ℕ) :
    pathNode (g.path P) a = g.node (pathNode P a) := by
  unfold pathNode
  rw [LatticeSymmetry.path_head, LatticeSymmetry.path_nodes, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.nodes[a]? <;> rfl

theorem pathPos_path (P : TypedPath 2 law) (a : ℕ) :
    pathPos (g.path P) a = g.pos (pathPos P a) := by
  unfold pathPos
  rw [pathNode_path]
  rfl

theorem gluePoints_map {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : GluePoints (g.path P) a (g.dir e) := by
  refine ⟨by rw [LatticeSymmetry.path_length]; exact h.1, ?_⟩
  rw [pathPos_path, pathPos_path, h.2, LatticeSymmetry.pos_step]

/-- The direction of glue `a` is `e` when the glue points in direction `e`. -/
theorem bondDir_of_gluePoints {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : bondDir P a = e := by
  have hc0 : pathPos P (a + 1) 0 = e.step 0 + pathPos P a 0 := by
    rw [h.2, Position.translate_apply]
  have hc1 : pathPos P (a + 1) 1 = e.step 1 + pathPos P a 1 := by
    rw [h.2, Position.translate_apply]
  unfold bondDir
  rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east, west, north, south, Direction.step, AxisSign.coefficient] at hc0 hc1 <;>
    simp at hc0 hc1
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The glue type of glue `a` is the side `e` of `P_a` when the glue points in direction `e`. -/
theorem glueType_of_gluePoints {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : glueType P a = (pathNode P a).2 e := by
  rw [glueType, bondDir_of_gluePoints h]

theorem glueType_path {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : glueType (g.path P) a = glueType P a := by
  rw [glueType_of_gluePoints (gluePoints_map g h), glueType_of_gluePoints h, pathNode_path]
  exact LatticeSymmetry.tile_apply_dir g _ e

end Positions

section System

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- `pathPos_path` at the image system's interaction law. -/
theorem pathPos_sys (a : ℕ) :
    pathPos (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a =
      g.pos (pathPos P a) :=
  pathPos_path g P a

theorem pathNode_sys (a : ℕ) :
    pathNode (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a =
      g.node (pathNode P a) :=
  pathNode_path g P a

theorem length_sys :
    (g.path P : TypedPath 2 (g.system S).glue.interactionLaw).nodes.length =
      P.nodes.length :=
  LatticeSymmetry.path_length g P

theorem head_sys :
    (g.path P : TypedPath 2 (g.system S).glue.interactionLaw).head.1 = g.pos P.head.1 := by
  have := LatticeSymmetry.path_head g P
  exact congrArg Prod.fst this

theorem glueType_sys {a : ℕ} {e : Direction 2} (h : GluePoints P a e) :
    glueType (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a = glueType P a :=
  glueType_path g h

/-- The repaired obstacle set of the image is contained in the image of the obstacle set. -/
theorem obstacles_path_subset :
    obstacles (g.system S) (g.path P) ⊆ g.segment '' obstacles S P := by
  have hsupp : (g.system S).seed.support = g.pos '' S.seed.support :=
    g.support_assembly S.seed
  rintro ⟨u, v⟩ ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    rw [length_sys] at ha
    refine ⟨(pathPos P a, pathPos P (a + 1)), Or.inl (Or.inl (mem_pathObstacles_iff.2
      ⟨a, ha, rfl⟩)), ?_⟩
    rw [he, pathPos_sys, pathPos_sys]; rfl
  · obtain ⟨hadj, hu, hv⟩ := hs
    rw [hsupp] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨(u', v'), Or.inl (Or.inr ⟨(g.adjacent_pos_iff u' v').1 hadj, hu', hv'⟩), rfl⟩
  · obtain ⟨hu, hadj, hv⟩ := hs
    rw [hsupp] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    have hu' : u = g.pos P.head.1 := by
      rw [← head_sys g]; exact hu
    subst hu'
    exact ⟨(P.head.1, v'), Or.inr ⟨rfl, (g.adjacent_pos_iff _ _).1 hadj, hv'⟩, rfl⟩

/-- Repaired visibility is pushed forward together with the viewing direction. -/
theorem glueVisible_map {a : ℕ} {e : Direction 2} (h : GlueVisible S P a e) :
    GlueVisible (g.system S) (g.path P) a (g.dir e) := by
  refine ⟨by rw [length_sys]; exact h.1, ?_⟩
  rw [pathPos_sys, pathPos_sys]
  exact visibleFrom_mono (obstacles_path_subset g)
    ((LatticeSymmetry.visibleFrom_iff g _ e _ _).2 h.2)

/-- Producibility is pushed forward. -/
theorem producible_map (h : ProduciblePath S P) : ProduciblePath (g.system S) (g.path P) := by
  obtain ⟨parent, hp⟩ := h
  exact ⟨g.node parent, (g.seedAnchored_iff S parent P).2 hp⟩

/-- Fragility of the image path gives fragility of the path. -/
theorem fragilePath_of_map (h : FragilePath (g.system S) (g.path P)) : FragilePath S P := by
  obtain ⟨β, hβ, hc⟩ := h
  refine ⟨g.unstate S β, ?_, ?_⟩
  · rw [← g.finiteProduces_iff S, g.state_unstate S β]
    exact hβ
  · rw [← g.conflict_iff]
    have : (g.state S (g.unstate S β)).1 = β.1 := by rw [g.state_unstate S β]
    rw [show g.assembly (g.unstate S β).1 = (g.state S (g.unstate S β)).1 from rfl, this]
    exact hc

/-- Pumpability of the image path gives pumpability of the path (pump words correspond,
`path_pumpWord`; anchored rays correspond, `rayAnchored_iff`). -/
theorem pumpable_of_map (h : Pumpable (g.system S) (g.path P)) : Pumpable S P := by
  obtain ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩ := h
  have hj' : j < P.nodes.length := by rw [length_sys] at hj; exact hj
  let Q' : TypedRay 2 S.glue.interactionLaw := Q
  have hpw := g.path_pumpWord P i j hij hj'
  refine ⟨i, j, hij, hj', g.symm.node parent, g.symm.ray Q', ?_, ?_⟩
  · funext n
    show g.symm.node (Q.node n) = _
    calc g.symm.node (Q.node n) = g.symm.node ((g.path P).pumpWord i j hij hj n) :=
          congrArg g.symm.node (congrFun hQ n)
      _ = g.symm.node (g.node (P.pumpWord i j hij hj' n)) := congrArg _ (congrFun hpw n)
      _ = _ := g.symm_node_node _
  · refine (g.rayAnchored_iff S S.seedState _ _).1 ?_
    have h1 : g.ray (law := (g.system S).glue.interactionLaw)
        (g.symm.ray (law := S.glue.interactionLaw) Q') = Q :=
      g.ray_symm_ray Q'
    rw [g.node_symm_node, h1]
    exact hanch

/-- The §4 conclusion is pulled back. -/
theorem pumpableOrFragile_of_map (h : PumpableOrFragile (g.system S) (g.path P)) :
    PumpableOrFragile S P :=
  h.imp (pumpable_of_map g) (fragilePath_of_map g)

end System

end LatticeTransport

end MRW20
end Tile
