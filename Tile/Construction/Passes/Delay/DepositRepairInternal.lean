/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairStock
public import Tile.Construction.Passes.Delay.DepositFBoundary

@[expose] public section


/-! Fresh internal receiver fibres of the actual repaired deposit paths.
Source witnesses may differ; physical value congruence retains exactly the
mode, parity, key, edge index and normalized frame printed in the object. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

/-- This does not assume that the queried old spelling occurs in stock.
It therefore also covers the empty dormant and final boundary queries. -/
theorem fresh_ne_query (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (q : Query) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠ framedQuery q r := by
  intro h
  have hh := freshRendered_first a j
  rw [framedQuery,render_eq_frame] at h
  rw [h,frame_char (querySpell q) r 0 'c' (query_char_zero q)] at hh
  contradiction

theorem fresh_ne_gate (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p,r) := by
  intro h
  have hh := freshRendered_first a j
  rw [render_eq_frame] at h
  rw [h,frame_char (Tile.Construction.Family.F0DelayTagged.gateBase μ p) r 0 'c'
      (gate_char_zero μ p)] at hh
  contradiction

noncomputable def newFibre (e : Direction 3) (g : GluePort String) :
    Finset (PhysicalTile 3 String) := N.filter fun t => t e = g

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem newPoints_congr (a b : Params) (hk : key a = key b) :
    newPoints a = newPoints b := by
  dsimp only [newPoints]
  rw [hk]

theorem point_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (i : Fin xs.length) (j : Fin ys.length) (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i =
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.point ys j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem prior_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (i : Fin xs.length)
        (j : Fin ys.length)
    (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior ys producer j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem newInputFace_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    newInputFace a i = newInputFace b j := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (prior_congr _ _ (newPoints_congr a b hk) _ i j hi)

/-- Control witnesses are retained in Params, but physical value
congruence needs only the data actually printed in the fresh labels. -/
theorem newTaggedTile_congr (a b : Params)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTaggedTile a ia = newTaggedTile b ib := by
  have hpts := newPoints_congr a b hk
  have hlen := congrArg List.length hpts
  have hf (n : Nat) : fields a n = fields b n := by
    unfold fields
    rw [hμ,hp,hk]
  have ht (m n : Nat) (hmn : m = n) : freshTag a m = freshTag b n := by
    subst n
    exact congrArg (fun f => (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f,
                                (0 : Fin 4))) (hf m)
  have hin : newInput a ia = newInput b ib := by
    unfold newInput
    rw [hi]
    split_ifs
    · rw [hμ,hp,hk]
    · exact ht _ _ rfl
  have hout : newOutput a ia = newOutput b ib := by
    have hh : ia.val+1 < (newPoints a).length ↔ ib.val+1 < (newPoints b).length := by
      rw [hi,hlen]
    unfold newOutput
    by_cases ha : ia.val+1 < (newPoints a).length
    · have hb := hh.mp ha
      rw [dif_pos ha,dif_pos hb]
      apply congrArg some
      apply Prod.ext
      · exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point_congr _ _ hpts ia ib hi)
          (point_congr _ _ hpts ⟨ia.val+1,ha⟩ ⟨ib.val+1,hb⟩ (by dsimp; omega))
      · exact ht _ _ hi
    · have hb : ¬ ib.val+1 < (newPoints b).length := fun h => ha (hh.mpr h)
      rw [dif_neg ha,dif_neg hb,hμ,hp,hk]
  unfold newTaggedTile
  rw [newInputFace_congr a b ia ib hk hi,hin,hout]

theorem newTile_congr (a b : Params) (j : Fin 4)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTile a j ia = newTile b j ib := by
  exact congrArg (renderTile j) (newTaggedTile_congr a b ia ib hμ hp hk hi)

theorem fields_reflect (a b : Params) (m n : Nat)
    (h : fields a m = fields b n) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ key a = key b ∧ m = n := by
  obtain ⟨ph,bit,first,final,hka⟩ := key_deposit a
  obtain ⟨ph',bit',first',final',hkb⟩ := key_deposit b
  have hh : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ph = ph' ∧ bit = bit' ∧
      first = first' ∧ final = final' ∧ m = n := by
    simpa only [fields,hka,hkb,Tile.Construction.Passes.Delay.DepositRepairLabels.Fields.mk.injEq]
        using h
  obtain ⟨hμ,hp,rfl,rfl,rfl,rfl,hn⟩ := hh
  exact ⟨hμ,hp,hka.trans hkb.symm,hn⟩

theorem fresh_label_reflect (a b : Params) (m n : Nat) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a m) j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields b n) r) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ key a = key b ∧ m = n ∧ j = r := by
  obtain ⟨hf,hj⟩ := Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_injective _ _ j
      r h
  obtain ⟨hμ,hp,hk,hn⟩ := fields_reflect a b m n hf
  exact ⟨hμ,hp,hk,hn,hj⟩

def firstIndex (a : Params) : Fin (newPoints a).length :=
  ⟨0,by obtain ⟨rest,hr⟩ := newPoints_start a; simp only [hr,List.length_cons]; omega⟩

theorem newInputFace_first (a : Params) : newInputFace a (firstIndex a) = ym := by
  obtain ⟨rest,hr⟩ := newPoints_start a
  simp [newInputFace,firstIndex,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hr,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]

theorem renderTile_face (j : Fin 4) (t : PhysicalTile 3 (String × Fin 4)) (e : Direction 3) :
    renderTile j t e = (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm
        e)).map
      (fun g => Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j g)) := by
  simp only
      [renderTile,GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
      Option.map_map]
  rfl

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem serialPort_input {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) : serialPort din input out din = some input := by
  simp only [serialPort,ite_true]

theorem newTile_first_input (a : Params) (j : Fin 4) :
    newTile a j (firstIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        ym) =
      some (framedQuery (.reset a.1 a.2.1 (.live (key a))) j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply]
  rw [← newInputFace_first a]
  simp only [newTaggedTile,serialPort_input,newInput,firstIndex,ite_true]
  exact congrArg some (Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset a.1
      a.2.1 (.live (key a)) j)

/-- The forward face of a proper internal edge of the actual source walk. -/
def internalOut (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,hi⟩)

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

theorem internalOut_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (ha : i.val+1 < (newPoints a).length)
    (hb : j.val+1 < (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    internalOut a i ha = internalOut b j hb := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (point_congr _ _ (newPoints_congr a b hk) ⟨i.val+1,ha⟩ ⟨j.val+1,hb⟩ (by dsimp; omega))

theorem producer_newPoints_nodup (a : Params) :
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a).Nodup := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.producer_points_nodup a.2.2.val ph bit
      first final hk

theorem producer_newPoints_chain (a : Params) :
    List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Adjacent
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  apply Tile.Construction.Passes.Delay.DepositRepairGeometry.producer_points_chain
  exact (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions a.2.2.val ph bit
      first final hk).2.2.2

theorem newPoints_chain (a : Params) :
    List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Adjacent (newPoints a) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  apply Tile.Construction.Passes.Delay.DepositRepairGeometry.points_chain
  exact (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions a.2.2.val ph bit
      first final hk).2.2.2

/-- The source prior is exactly the preceding point in the producer-extended
list, including the zero-index incoming edge. -/
theorem prior_eq_extended (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (i : Fin xs.length) : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      (producer :: xs)[i.val]'(by simp only [List.length_cons]; omega) := by
  rcases i with ⟨n,hn⟩
  cases n with
  | zero => simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
      ite_true,List.getElem_cons_zero]
  | succ n => simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
      Nat.succ_ne_zero,if_false,
      Nat.succ_sub_one,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
          List.getElem_cons_succ]

theorem newInputFace_ne_internal (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) : newInputFace a i ≠ internalOut a i hi := by
  have h := Tile.Construction.Passes.Delay.DepositRepairGeometry.indexed_faces_distinct
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a)
        (producer_newPoints_nodup a)
    (producer_newPoints_chain a) i.val (by simp only [List.length_cons]; omega)
  have hin : newInputFace a i = Tile.Construction.Passes.Fan.StructuralGuide.toward
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+1]'(by simp only [List.length_cons]; omega))
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val]'(by simp only [List.length_cons]; omega)) := by
    unfold newInputFace
    rw [prior_eq_extended]
    rfl
  have hout : internalOut a i hi = Tile.Construction.Passes.Fan.StructuralGuide.toward
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+1]'(by simp only [List.length_cons]; omega))
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+2]'(by simp only [List.length_cons]; omega)) := by
    rfl
  rw [hin,hout]
  exact h

/-- Adjacent source sites use opposite faces at the exact successor index. -/
theorem successor_input (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newInputFace a ⟨i.val+1,hi⟩ = (internalOut a i hi).opposite := by
  have hadj := List.isChain_iff_getElem.mp (newPoints_chain a) i.val hi
  have h := (Tile.Construction.Passes.Delay.PrefixAdjacency.adjacent_geometry _ _ hadj).2
  simpa only [newInputFace,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
    show ¬ i.val+1 = 0 from by omega,if_false,Nat.add_sub_cancel,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,internalOut] using h

/-- The same symbolic unit edge is a physical neighbor step. -/
theorem internal_neighbor (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i))
      (internalOut a i hi) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,hi⟩) :=
  (Tile.Construction.Passes.Delay.PrefixAdjacency.adjacent_geometry _ _
    (List.isChain_iff_getElem.mp (newPoints_chain a) i.val hi)).1

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem newTile_internal_out (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j i ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (internalOut a i hi)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
          j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply]
  have hn := (newInputFace_ne_internal a i hi).symm
  unfold internalOut at hn
  have hraw : newTaggedTile a i (internalOut a i hi) = some (freshTag a i.val) := by
    simp only [newTaggedTile,serialPort,newOutput,dif_pos hi,internalOut,if_neg hn,ite_true]
  rw [hraw,Option.map_some,render_freshTag]

theorem newTile_fresh_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : 0 < i.val) :
    newTile a j i ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1))
          j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,newTaggedTile,serialPort,ite_true,newInput,
    show ¬ i.val = 0 from by omega,if_false,Option.map_some,render_freshTag]

theorem newTile_successor_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j ⟨i.val+1,hi⟩
      (((Tile.Construction.Family.FrameAction.standard String).rotDir j
          (internalOut a i hi)).opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
          j) := by
  have h := newTile_fresh_input a j ⟨i.val+1,hi⟩ (by dsimp; omega)
  rw [successor_input,frame_opposite] at h
  simpa only [Fin.val_mk,Nat.add_sub_cancel] using h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

theorem reset_boundary_ne_fresh (μ : Mode) (p : Parity) (k : DKey) (j r : Fin 4)
    (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p (.live k))
        j ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r := by
  rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
  exact (fresh_ne_query f r j (.reset μ p (.live k))).symm

/-- The real final handoff is either the retained tail query or the gate
with its embedded frame-one tag. Neither can be a fresh internal label. -/
theorem final_boundary_ne_fresh (a : Params) (j r : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    exact (fresh_ne_query f r j (.tail a.1 a.2.1 (.deposit ph bit first false))).symm
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact (fresh_ne_gate f r ((1 : Fin 4)+j) a.1 (uniformLaunch a.2.1 ph)).symm

/-- A physical fresh match decodes exactly the printed tuple and source
frame, followed by either the preceding input or the current internal output. -/
theorem fresh_face_source (a b : Params) (n : Nat) (j r : Fin 4)
    (i : Fin (newPoints b).length) (e : Direction 3)
    (h : newTile b j i e = some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
        (fields a n) r)) :
    b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ key b = key a ∧ j = r ∧
      ((0 < i.val ∧ i.val-1 = n ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir
          j (newInputFace b i)) ∨
       (∃ hi : i.val+1 < (newPoints b).length,
         i.val = n ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
             (internalOut b i hi))) := by
  rcases newTile_face_source b j i e _ h with hreset | hprev | hnext | hfinal
  · exact False.elim ((reset_boundary_ne_fresh b.1 b.2.1 (key b) j r (fields a n)) hreset.2.2.symm)
  · obtain ⟨hμ,hp,hk,hn,hj⟩ := fresh_label_reflect b a (i.val-1) n j r hprev.2.2.symm
    exact ⟨hμ,hp,hk,hj,Or.inl ⟨hprev.1,hn,hprev.2.1⟩⟩
  · obtain ⟨hi,he,hg⟩ := hnext
    obtain ⟨hμ,hp,hk,hn,hj⟩ := fresh_label_reflect b a i.val n j r hg.symm
    exact ⟨hμ,hp,hk,hj,Or.inr ⟨hi,hn,he⟩⟩
  · obtain ⟨d,l,_,hf,_,hg⟩ := hfinal
    exact False.elim ((final_boundary_ne_fresh b j r d l hf (fields a n)) hg.symm)

/-- At the opposite physical face, the emitting-index alternative is
impossible. The remaining source witness yields the same physical successor. -/
theorem fresh_receiver_eq (a b : Params) (j r : Fin 4)
    (i : Fin (newPoints a).length) (hi : i.val+1 < (newPoints a).length)
    (k : Fin (newPoints b).length)
    (h : newTile b j k (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) :
    newTile b j k = newTile a r ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hj,hprev | hnext⟩ := fresh_face_source a b i.val j r k _ h
  · subst j
    apply newTile_congr b a r k ⟨i.val+1,hi⟩ hμ hp hk
    dsimp only
    omega
  · subst j
    obtain ⟨hb,hn,he⟩ := hnext
    have hd := internalOut_congr b a k i hb hi hk hn
    rw [hd] at he
    exact False.elim (Direction.opposite_ne_self _ he)

/-- The entire new physical stock has exactly the actual next tile at
an emitted internal fresh edge, for every normalized source frame. -/
theorem newFibre_internal (a : Params) (r : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newFibre (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) =
      {newTile a r ⟨i.val+1,hi⟩} := by
  ext t
  rw [mem_newFibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨b,j,k,rfl⟩ := (mem_N_iff t).mp ht
    exact fresh_receiver_eq a b j r i hi k hface
  · intro ht
    subst t
    exact ⟨(mem_N_iff _).mpr ⟨a,r,⟨i.val+1,hi⟩,rfl⟩,newTile_successor_input a r i hi⟩

/-- The maximum-length namespace rule excludes every retained old type,
so fresh receiver fibres in the repaired inventory are exactly those of N. -/
theorem star_fresh_eq_new (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (r : Fin 4) (e : Direction 3) :
    starInventory.fibre e (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f
        r)) =
      newFibre e (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r)) := by
  ext t
  rw [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,mem_newFibre]
  constructor
  · rintro ⟨hold | hnew,hface⟩
    · have ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
        rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
        exact Finset.mem_union_right _ hold.1
      exact False.elim
          ((Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face f r t ht e
          _ hface) rfl)
    · exact ⟨hnew,hface⟩
  · rintro ⟨hnew,hface⟩
    exact ⟨Or.inr hnew,hface⟩

/-- The installed repaired inventory has the same exact fresh successor. -/
theorem star_internal_fibre (a : Params) (r : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    starInventory.fibre (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) =
      {newTile a r ⟨i.val+1,hi⟩} := by
  rw [star_fresh_eq_new,newFibre_internal]

#print axioms bangs_first
#print axioms freshBase_first
#print axioms freshRendered_first
#print axioms fresh_ne_query
#print axioms fresh_ne_gate
#print axioms newFibre
#print axioms mem_newFibre
#print axioms newTaggedTile_congr
#print axioms newTile_congr
#print axioms fields_reflect
#print axioms fresh_label_reflect
#print axioms firstIndex
#print axioms newInputFace_first
#print axioms renderTile_face
#print axioms render_freshTag
#print axioms serialPort_source
#print axioms serialPort_input
#print axioms newTile_first_input
#print axioms internalOut
#print axioms frame_face_eq
#print axioms newPoints_congr
#print axioms point_congr
#print axioms prior_congr
#print axioms newInputFace_congr
#print axioms internalOut_congr
#print axioms producer_newPoints_nodup
#print axioms producer_newPoints_chain
#print axioms newPoints_chain
#print axioms prior_eq_extended
#print axioms newInputFace_ne_internal
#print axioms successor_input
#print axioms internal_neighbor
#print axioms frame_opposite
#print axioms newTile_internal_out
#print axioms newTile_fresh_input
#print axioms newTile_successor_input
#print axioms newTile_face_source
#print axioms newTile_boundary_or_fresh
#print axioms reset_boundary_ne_fresh
#print axioms final_boundary_ne_fresh
#print axioms fresh_face_source
#print axioms fresh_receiver_eq
#print axioms newFibre_internal
#print axioms star_fresh_eq_new
#print axioms star_internal_fibre

#check @newTile_congr
#check @fresh_face_source
#check @newFibre_internal
#check @star_internal_fibre

end Tile.Construction.Passes.Delay.DepositRepairInternal
