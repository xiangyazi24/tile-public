/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelExhaustion

@[expose] public section


/-!
# Actual even SELECT station occurrences

Intended path: Tile/Section4/Round3/R5StarOrientationSelectOccurrence.lean.
No compilation claim.

An occurrence retains an actual source row and an actual indexed slot. Its
native predecessor is -z at index zero and the reverse direction of the
preceding source step otherwise. Distinct occurrences, including physical
aliases with distinct predecessors, are retained.

The generic row-to-driver reindexing uses WF.opts_cases, without unfolding
an option table. The stock coverage statement leaves the actual extras as
an explicit disjunct. It does not cover odd stations or keyed supplements.
This module does not assert Checked, nonblank input, contact closure, seed
occupancy or PaperStatic.Valid. The input transport equation records the
exact face to which an independently established source input is mapped.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect PassDriverChoice
open R5NativeSelectClassifier R5SelExhaustion

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows

/-- Every actual option is chosen by one of the two driver acts. This is a
structural consequence of the existing one-or-two-options WF theorem. -/
theorem pick_exists (D : Data) (hW : D.WF) (s : Nat) (hs : s < D.n)
    (b : Bool) (o : Bool × Nat) (ho : o ∈ D.opts s b) :
    ∃ a : Bool, D.pick s b a = o := by
  rcases hW.opts_cases s hs b with ⟨o₀, hopt⟩ | ⟨o₀, o₁, hopt⟩
  · have heq : o = o₀ := by simpa only [hopt, List.mem_singleton] using ho
    subst o
    exact ⟨false, by simp [Data.pick, hopt]⟩
  · have heq : o = o₀ ∨ o = o₁ := by
      simpa [hopt] using ho
    rcases heq with rfl | rfl
    · exact ⟨false, by simp [Data.pick, hopt]⟩
    · exact ⟨true, by simp [Data.pick, hopt]⟩

/-- Reindex an arbitrary actual row through the installed driver's rowOf.
There is no uniqueness assertion: duplicated choices need not be identified. -/
theorem rowOf_exists (D : Data) (hW : D.WF) (r : Row) (hr : r ∈ D.rows) :
    ∃ a : Bool, D.rowOf r.s r.b a = r := by
  obtain ⟨hs, ho⟩ := (D.mem_rows r).mp hr
  obtain ⟨a, ha⟩ := pick_exists D hW r.s hs r.b (r.bp, r.t) ho
  refine ⟨a, ?_⟩
  unfold Data.rowOf
  rw [ha]

/-- An actual source occurrence, retaining both row and shape index. -/
structure Occurrence (D : Data) where
  row : Row
  row_mem : row ∈ D.rows
  index : Nat
  slot : Slot
  slot_at : (D.slots row.b row.bp)[index]? = some slot

namespace Occurrence

variable {D : Data}

/-- The finite source state of this actual transition row. -/
def state (o : Occurrence D) : Fin D.n :=
  ⟨o.row.s, ((D.mem_rows o.row).mp o.row_mem).1⟩

def sourceTile (o : Occurrence D) : PTile := D.tile o.slot.2.1 o.row

/-- At positive indices the default is unreachable; slot_at proves the
preceding index is in range. Keeping getD avoids a dependent direction term. -/
def previous (o : Occurrence D) : Slot :=
  (D.slots o.row.b o.row.bp).getD (o.index - 1) o.slot

def sourcePred (o : Occurrence D) : Direction 3 :=
  if o.index = 0 then zm else (routeDirection o.previous.1 o.slot.1).opposite

theorem index_lt (o : Occurrence D) :
    o.index < (D.slots o.row.b o.row.bp).length :=
  (List.getElem?_eq_some_iff.mp o.slot_at).1

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

/-- The predecessor accessor has no default at a noninitial occurrence. -/
theorem previous_at (o : Occurrence D) (h : o.index ≠ 0) :
    (D.slots o.row.b o.row.bp)[o.index - 1]? = some o.previous := by
  have hi : o.index - 1 < (D.slots o.row.b o.row.bp).length := by
    have := o.index_lt
    omega
  simp only [previous, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem sourcePred_zero (o : Occurrence D) (h : o.index = 0) :
    o.sourcePred = zm := by
  simp only [sourcePred, h, if_pos]

/-- A designated predecessor is determined by the exact preceding slot,
without a face-classifier or an orientation assumption. -/
theorem sourcePred_succ (o : Occurrence D) (j : Nat) (x : Slot)
    (hj : o.index = j + 1) (hx : (D.slots o.row.b o.row.bp)[j]? = some x) :
    o.sourcePred = (routeDirection x.1 o.slot.1).opposite := by
  have hn : o.index ≠ 0 := by omega
  rw [sourcePred, if_neg hn]
  simp only [previous, hj, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD, hx, Option.getD_some]

/-- An actual rowOf witness identifies the complete driver template, while
leaving the shape and all option-table data symbolic. -/
theorem template_eq (o : Occurrence D) (a : Bool)
    (ha : D.rowOf o.row.s o.row.b a = o.row) :
    D.driver.template o.state (o.row.b, a) =
      (D.slots o.row.b o.row.bp).map
        (D.slotEntry o.row (D.altOf o.row.s o.row.b a)) := by
  have hbp : (D.pick o.row.s o.row.b a).1 = o.row.bp :=
    congrArg Row.bp ha
  change (D.slots o.row.b (D.pick o.row.s o.row.b a).1).map
    (D.slotEntry (D.rowOf o.row.s o.row.b a) (D.altOf o.row.s o.row.b a)) = _
  rw [ha, hbp]

/-- The same occurrence is at the same index in an actual source template. -/
theorem template_at (hW : D.WF) (o : Occurrence D) :
    ∃ a : Bool, D.rowOf o.row.s o.row.b a = o.row ∧
      (D.driver.template o.state (o.row.b, a))[o.index]? =
        some (D.slotEntry o.row (D.altOf o.row.s o.row.b a) o.slot) := by
  obtain ⟨a, ha⟩ := rowOf_exists D hW o.row o.row_mem
  refine ⟨a, ha, ?_⟩
  rw [o.template_eq a ha]
  simp only [List.getElem?_map, o.slot_at, Option.map_some]

/-- Membership form of template_at, exposing the actual occupied source cell. -/
theorem template_occurrence (hW : D.WF) (o : Occurrence D) :
    ∃ a : Bool, ∃ e ∈ D.driver.template o.state (o.row.b, a),
      e.1 = (o.slot.1, o.sourceTile) := by
  obtain ⟨a, _, he⟩ := o.template_at hW
  exact ⟨a, _, List.mem_of_getElem? he, rfl⟩

end Occurrence

/-- Exact source coverage: all actual station occurrences, plus the actual
extras. This does not remove the extras or replace them with a closure premise. -/
theorem stock_coverage (D : Data) (v : PTile) :
    v ∈ D.stock ↔ (∃ o : Occurrence D, v = o.sourceTile) ∨ v ∈ D.extras := by
  constructor
  · intro hv
    rcases (D.mem_stock v).mp hv with ⟨r, hr, x, hx, hvx⟩ | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact Or.inl ⟨⟨r, hr, j, x, hj⟩, hvx⟩
    · exact Or.inr he
  · rintro (⟨o, rfl⟩ | he)
    · exact o.source_mem
    · exact (D.mem_stock v).mpr (Or.inr he)

/-- The actual installed even source leaf, indexed by the four CBP sides. -/
abbrev EvenOccurrence (k : Fin 4) := Occurrence (tab k).base.data

namespace EvenOccurrence

variable {k : Fin 4}

def tile (o : EvenOccurrence k) : PhysicalTile 3 String :=
  renderSelect k false o.sourceTile

def pred (o : EvenOccurrence k) : Direction 3 := σk k o.sourcePred

/-- The exact physical family ownership of every indexed even occurrence. -/
theorem owning (o : EvenOccurrence k) :
    o.tile ∈ (FamilySelect.physicalFamily k).stock :=
  render_mem k (tab k).base.data (oddD k) (cbp_tab k) _ o.source_mem

/-- The predecessor face is mapped by the installed frame and spelling. -/
theorem input_face (o : EvenOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (false, l))) :=
  render_face k o.sourceTile o.sourcePred

/-- Once the actual source input is established, its installed label is exact. -/
theorem input_of_source (o : EvenOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
      (FamilySelectSpelling.spell k (false, l))) := by
  rw [o.input_face, hl] <;> rfl

/-- Actual even driver reindexing, without a caller-supplied WF premise. -/
theorem template_at (o : EvenOccurrence k) :
    ∃ a : Bool, (tab k).base.data.rowOf o.row.s o.row.b a = o.row ∧
      ((tab k).base.data.driver.template o.state (o.row.b, a))[o.index]? =
        some ((tab k).base.data.slotEntry o.row
          ((tab k).base.data.altOf o.row.s o.row.b a) o.slot) :=
  Occurrence.template_at (tab k).base.wf o

end EvenOccurrence

/-- All even-stock renderings have an actual station occurrence or an actual
extra provenance. Physical aliases need not select a unique occurrence. -/
theorem even_render_coverage (k : Fin 4) (u : PhysicalTile 3 String) :
    (∃ v ∈ (tab k).base.data.stock, u = renderSelect k false v) ↔
      (∃ o : EvenOccurrence k, u = o.tile) ∨
        ∃ v ∈ (tab k).base.data.extras, u = renderSelect k false v := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases (stock_coverage (tab k).base.data v).mp hv with ⟨o, rfl⟩ | he
    · exact Or.inl ⟨o, rfl⟩
    · exact Or.inr ⟨v, he, rfl⟩
  · rintro (⟨o, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨o.sourceTile, o.source_mem, rfl⟩
    · exact ⟨v, ((tab k).base.data.mem_stock v).mpr (Or.inr hv), rfl⟩

end Tile.Section4.Round3.R5StarOrientationSelectOccurrence
#print axioms Tile.Section4.Round3.R5StarOrientationSelectOccurrence.rowOf_exists
#print axioms Tile.Section4.Round3.R5StarOrientationSelectOccurrence.stock_coverage
#print axioms Tile.Section4.Round3.R5StarOrientationSelectOccurrence.even_render_coverage
