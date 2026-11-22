/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectOccurrenceChecked
import Tile.Construction.Orientation.SelectInput
import Tile.Construction.Orientation.SelectExtras
import Tile.Construction.Orientation.CertSelNativeProved

/-!
# Actual even-stock faces matching an arbitrary keyed spelling

No compilation claim. Existing Checked coverage and the installed H3 theorem
force every matching station face to its first LU entry. The only remaining
actual-extra faces are the four head outputs. All actual rows, occurrences,
extras and physical aliases are retained. No Port injectivity, receiver
existence, closed contact law or global orientation certificate is asserted.

No new class/shape/stock scan is performed. Inherited H3 uses the pinned
path_noKeyed, head_noKeyed and launch_noKeyed separation theorems and the
installed option-target check; those dependencies are not re-evaluated here.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedEvenBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.CertNative
open Tile.Construction.Orientation.SelectOccurrence
open Tile.Construction.Family.SelectKeyedRoute (Key Port)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- The smallest orientation consequence: an arbitrary keyed spelling can
match an actual even station only on that occurrence's native input. -/
theorem station_keyed_match_pred {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      Tile.Construction.Family.SelectSpelling.spell k (false, l)) : e = o.sourcePred := by
  classical
  by_contra hne
  have hc := Tile.Construction.Orientation.SelectOccurrenceChecked.occurrence_checked o e
    (by rw [hface]; exact Option.some_ne_none _) hne
  exact Tile.Construction.Orientation.CertSelNativeProved.H3 k l ⟨o.sourceTile, e, hc, hface⟩ parity
      key p hspell

/-- The stronger existing slot theorem excludes only the first LU entry,
including when a later face happens to be the occurrence's own input. -/
theorem occurrence_checked_off_entry {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (hface : o.sourceTile e ≠ none)
    (hentry : ¬ (o.index = 0 ∧ e = zm)) :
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
  have hc := Tile.Construction.Orientation.SelectChecked.slot_checked k o.state o.row.b a
    o.index o.slot hx e (by simpa only [ht] using hface) hentry
  simpa only [ht] using hc

/-- Every keyed-matching actual station face is the first LU's downward
entry. This conclusion quantifies all actual rows, with no reachability gate. -/
theorem station_keyed_match_entry {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      Tile.Construction.Family.SelectSpelling.spell k (false, l)) : o.index = 0 ∧ e = zm := by
  classical
  by_contra hentry
  have hc := occurrence_checked_off_entry o e
    (by rw [hface]; exact Option.some_ne_none _) hentry
  exact Tile.Construction.Orientation.CertSelNativeProved.H3 k l ⟨o.sourceTile, e, hc, hface⟩ parity
      key p hspell

/-- The station residual is exactly a class-5 launch at source state 0 or 2.
The source state remains attached to its actual transition occurrence. -/
theorem station_keyed_match_launch {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      Tile.Construction.Family.SelectSpelling.spell k (false, l)) :
    o.index = 0 ∧ e = zm ∧ l = (5, [o.row.s]) ∧
      (o.row.s = 0 ∨ o.row.s = 2) := by
  obtain ⟨hzero, he⟩ := station_keyed_match_entry o e l hface parity key p hspell
  have hinput := Tile.Construction.Orientation.SelectInput.source_input_zero o hzero
  rw [o.sourcePred_zero hzero, ← he] at hinput
  have hl : l = (5, [o.row.s]) := Option.some.inj (hface.symm.trans hinput)
  refine ⟨hzero, he, hl, ?_⟩
  by_cases h0 : o.row.s = 0
  · exact Or.inl h0
  by_cases h2 : o.row.s = 2
  · exact Or.inr h2
  have hn := Tile.Construction.Select.StoreSpelling.launch_noKeyed k o.row.s h0 h2 parity key p
  exact False.elim (hn (by simpa only [hl] using hspell))

/-- The separate actual-extra alternative is an upward head output with its
exact low class. The head input cannot match any keyed spelling. -/
theorem extra_keyed_match_output (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (l : Label)
    (hface : v e = some l) (parity : Bool) (key : Key) (p : Port)
    (hspell : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      Tile.Construction.Family.SelectSpelling.spell k (false, l)) :
    ∃ headKey : Key,
      v = Tile.Construction.Orientation.SelectExtras.sourceHead headKey ∧ e = zp ∧
      l = (Tile.Construction.Orientation.SelectExtras.keyCode headKey, []) := by
  have hnonblank : v e ≠ none := by rw [hface]; exact Option.some_ne_none _
  obtain ⟨headKey, rfl⟩ := Tile.Construction.Orientation.SelectExtras.source_coverage k v hv e
      hnonblank
  rcases Tile.Construction.Orientation.SelectExtras.source_support headKey e hnonblank with he | he
  · subst e
    have hl : l = (37, [Tile.Construction.Orientation.SelectExtras.keyCode headKey]) :=
      Option.some.inj (hface.symm.trans (Tile.Construction.Orientation.SelectExtras.source_input
          headKey))
    have hn := Tile.Construction.Select.StoreSpelling.head_noKeyed k
      (Tile.Construction.Orientation.SelectExtras.keyCode headKey) parity key p
    exact False.elim (hn (by simpa only [hl] using hspell))
  · subst e
    exact ⟨headKey, rfl, rfl,
      Option.some.inj (hface.symm.trans (Tile.Construction.Orientation.SelectExtras.source_output
          headKey))⟩

end Tile.Construction.Orientation.SelectKeyedEvenBoundary

#print axioms Tile.Construction.Orientation.SelectKeyedEvenBoundary.station_keyed_match_pred
#print axioms Tile.Construction.Orientation.SelectKeyedEvenBoundary.station_keyed_match_launch
