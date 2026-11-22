/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectOccurrence
import Tile.Construction.Orientation.SelectChecked

/-!
# Actual indexed even SELECT occurrences lie in the checked domain

The actual row is reindexed through rowOf; no new domain hypothesis is
introduced. Every nonblank face other than this occurrence's designated
predecessor is Checked. Extras are not station occurrences.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrenceChecked

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.CertNative
open Tile.Construction.Orientation.SelectOccurrence

/-- Every outward nonblank face of an actual even source occurrence is in
certSel_installed's exact domain. No row uniqueness or reachability is used. -/
theorem occurrence_checked {k : Fin 4} (o : EvenOccurrence k) (e : Direction 3)
    (hf : o.sourceTile e ≠ none) (hne : e ≠ o.sourcePred) :
    Checked (tab k) o.sourceTile e := by
  obtain ⟨a, ha⟩ := rowOf_exists (tab k).base.data (tab k).base.wf
    o.row o.row_mem
  have hbp : ((tab k).base.data.pick o.row.s o.row.b a).1 = o.row.bp :=
    congrArg Row.bp ha
  have hx : ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.state o.row.b a).1)[o.index]? = some o.slot := by
    change ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.row.s o.row.b a).1)[o.index]? = some o.slot
    rw [hbp]
    exact o.slot_at
  have ht : (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.state o.row.b a) = o.sourceTile := by
    change (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.row.s o.row.b a) = o.sourceTile
    rw [ha] <;> rfl
  have hentry : ¬ (o.index = 0 ∧ e = zm) := by
    rintro ⟨hj, he⟩
    exact hne (he.trans (o.sourcePred_zero hj).symm)
  have hc := Tile.Construction.Orientation.SelectChecked.slot_checked k o.state o.row.b a
    o.index o.slot hx e (by simpa only [ht] using hf) hentry
  simpa only [ht] using hc

end Tile.Construction.Orientation.SelectOccurrenceChecked

#print axioms Tile.Construction.Orientation.SelectOccurrenceChecked.occurrence_checked
