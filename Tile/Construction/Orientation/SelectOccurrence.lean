/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.SelExhaustion

@[expose] public section


/-!
# Actual even SELECT station occurrences

Intended path: Tile/Construction/Orientation/SelectOccurrence.lean.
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

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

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
    o.tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock :=
  render_mem k (tab k).base.data (oddD k) (cbp_tab k) _ o.source_mem

/-- The predecessor face is mapped by the installed frame and spelling. -/
theorem input_face (o : EvenOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l =>
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (false, l))) :=
  render_face k o.sourceTile o.sourcePred

/-- Once the actual source input is established, its installed label is exact. -/
theorem input_of_source (o : EvenOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectSpelling.spell k (false, l))) := by
  rw [o.input_face, hl] <;> rfl

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence
#print axioms Tile.Construction.Orientation.SelectOccurrence.rowOf_exists
#print axioms Tile.Construction.Orientation.SelectOccurrence.stock_coverage
