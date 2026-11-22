/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectInput
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Select.ShapeIdx

/-!
# Native predecessor orientation of every even SELECT source receiver

All actual rows, slots and receiver aliases are retained. The existing
cross-shape recv theorem gives forward/backward predecessor geometry;
backward is excluded only by the producer's actual predecessor inequality.
The two last outputs are classified using launch_zm/no_ym37/extra_launch.
Head extras are returned with their actual nonblank ym input. Their own
outgoing keyed-return law is deliberately not asserted here.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSourceContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Orientation.SelectOccurrence Tile.Construction.Orientation.SelectInput
open Tile.Construction.Select.ShapeFacts (boundary cls)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- Unit neighbour directions at one source cell are injective. -/
theorem neighbour_direction_injective (p : Position 3) (d e : Direction 3)
    (h : nbr p d = nbr p e) : d = e := by
  apply Direction.step_injective
  funext axis
  have he := congrFun h axis
  simp only [nbr, Position.translate_apply] at he
  omega

/-- A rendered symbolic face retains its canonical source class. -/
theorem class_of_tile_face (D : Data) (kind : Kind) (r : Row)
    (e : Direction 3) (l : Label) (h : D.tile kind r e = some l) :
    cls kind e = some (Tile.Construction.Select.Fibres.canon l.1) := by
  change (kind.face e).map _ = some l at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  rw [cls, hg]
  exact congrArg (fun L : Label => some (Tile.Construction.Select.Fibres.canon L.1)) he

/-- Reindex the actual source lookup at the existing shape theorem's data. -/
theorem even_slot_at {k : Fin 4} (o : EvenOccurrence k) :
    ((Tile.Construction.Family.Select.evenData k).slots o.row.b o.row.bp)[o.index]? =
        some o.slot := by
  rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
  exact o.slot_at

/-- Exact actual label on the last source slot's head exit. -/
theorem last_yp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile yp = some (37, [(tab k).base.data.keyOf o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fyp = some (37, [Sel.key]) :=
    congrArg (fun p => p.2.1) (Option.some.inj hh)
  change o.slot.2.1.fyp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

/-- Exact actual label on the last source slot's next-LU exit. -/
theorem last_zp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile zp = some (5, [o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fzp = some (5, [Sel.t]) :=
    congrArg (fun p => p.2.2) (Option.some.inj hh)
  change o.slot.2.1.fzp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

/-- Forward and backward cross-shape source aliases are oriented by their
actual indexed predecessor, not by a uniqueness assumption on rows/tiles. -/
theorem internal_receiver_pred {k : Fin 4} (o z : EvenOccurrence k)
    (e : Direction 3) (c : ℕ) (A : List Sel)
    (hf : o.slot.2.1.face e = some (c, A))
    (hnb : boundary o.row.b o.index e = false)
    (hz : cls z.slot.2.1 e.opposite = some (Tile.Construction.Select.Fibres.canon c))
    (hne : e ≠ o.sourcePred) : e.opposite = z.sourcePred := by
  obtain ⟨hpos, _, _, horder⟩ := Tile.Construction.Select.ShapeIdx.recv k
    (even_slot_at o) hf hnb (even_slot_at z) hz
  rcases horder with ⟨hj, hp, _⟩ | ⟨hj, hp⟩
  · have hj0 : z.index ≠ 0 := by omega
    have hprev : z.previous.1 = o.slot.1 := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k, z.previous_at hj0] at hp
      exact Option.some.inj hp
    have hd : routeDirection z.previous.1 z.slot.1 = e := by
      rw [hprev, hpos]
      exact routeDirection_nbr o.slot.1 e
    simp only [Occurrence.sourcePred, if_neg hj0, hd]
  · have hj0 : o.index ≠ 0 := by omega
    have hprev : o.previous.1 = z.slot.1 := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k, o.previous_at hj0] at hp
      exact Option.some.inj hp
    have he : o.sourcePred = e := neighbour_direction_injective o.slot.1 _ _
      ((sourcePred_neighbour o hj0).trans (hprev.trans hpos))
    exact False.elim (hne he.symm)

/-- Complete source receiver orientation for a non-predecessor face.
The extra branch is exactly a genuine source extra with native ym input;
it does not supply or assume that extra's own outgoing closure. -/
theorem source_receiver_orientation {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hsource : o.sourceTile e = some l)
    (hne : e ≠ o.sourcePred) (v : PTile) (hv : v ∈ (tab k).base.data.stock)
    (hreceiver : v e.opposite = some l) :
    (∃ z : EvenOccurrence k, v = z.sourceTile ∧ e.opposite = z.sourcePred) ∨
      (v ∈ (tab k).base.data.extras ∧ e.opposite = ym ∧ v ym ≠ none) := by
  change (o.slot.2.1.face e).map _ = some l at hsource
  obtain ⟨⟨c, A⟩, hf, hlabel⟩ := Option.map_eq_some_iff.mp hsource
  have hlclass : l.1 = c := congrArg Prod.fst hlabel.symm
  have hsource' : o.sourceTile e = some l := by
    change (o.slot.2.1.face e).map _ = some l
    rw [hf]
    exact congrArg some hlabel
  cases hnb : boundary o.row.b o.index e with
  | false =>
      rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
      · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
          e.opposite l hreceiver
        rw [hlclass] at hz
        exact Or.inl ⟨z, rfl, internal_receiver_pred o z e c A hf hnb hz hne⟩
      · have hext' : v ∈ (Tile.Construction.Family.Select.evenData k).extras := by
          rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
          exact hext
        have hn := Tile.Construction.Select.ShapeIdx.recv_extra k (even_slot_at o) hf hnb v hext'
        apply False.elim
        apply hn
        rw [hreceiver]
        exact congrArg some (congrArg Tile.Construction.Select.Fibres.canon hlclass)
  | true =>
      simp only [boundary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnb
      rcases hnb with ⟨hj, he⟩ | ⟨hj, he | he⟩
      · exact False.elim (hne (he.trans (o.sourcePred_zero hj).symm))
      · subst e
        have hl : l = (37, [(tab k).base.data.keyOf o.row.t]) :=
          Option.some.inj (hsource'.symm.trans (last_yp o hj))
        have hopp : (yp : Direction 3).opposite = ym := rfl
        rw [hopp, hl] at hreceiver
        rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
        · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
            ym (37, [(tab k).base.data.keyOf o.row.t]) hreceiver
          have hz' : cls z.slot.2.1 ym = some 37 := hz
          exact False.elim (Tile.Construction.Select.ShapeIdx.no_ym37 k (even_slot_at z) hz')
        · refine Or.inr ⟨hext, hopp, ?_⟩
          rw [hreceiver]
          exact Option.some_ne_none _
      · subst e
        have hl : l = (5, [o.row.t]) :=
          Option.some.inj (hsource'.symm.trans (last_zp o hj))
        have hopp : (zp : Direction 3).opposite = zm := rfl
        rw [hopp, hl] at hreceiver
        rcases (stock_coverage (tab k).base.data v).mp hv with ⟨z, rfl⟩ | hext
        · have hz := class_of_tile_face (tab k).base.data z.slot.2.1 z.row
            zm (5, [o.row.t]) hreceiver
          have hz' : cls z.slot.2.1 zm = some 5 := hz
          have hj0 := (Tile.Construction.Select.ShapeIdx.launch_zm k (even_slot_at z) hz').1
          exact Or.inl ⟨z, rfl, hopp.trans (z.sourcePred_zero hj0).symm⟩
        · have hext' : v ∈ (Tile.Construction.Family.Select.evenData k).extras := by
            rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
            exact hext
          have hn := (Tile.Construction.Select.ShapeIdx.extra_launch k v hext').2.1
          apply False.elim
          apply hn
          rw [hreceiver] <;> rfl

end Tile.Construction.Orientation.SelectSourceContact

#print axioms Tile.Construction.Orientation.SelectSourceContact.source_receiver_orientation
