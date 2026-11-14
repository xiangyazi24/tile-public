/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectOccurrenceChecked
import Tile.Section4.Round3.R5StarOrientationSelectInput
import Tile.Section4.Round3.R5StarOrientationSelectExtras
import Tile.Section4.Round3.R5CertSelNativeProved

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

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5SelExhaustion R5SelectCertNative
open R5StarOrientationSelectOccurrence
open FamilySelectKeyedRouteStructural (Key Port)

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows

/-- The smallest orientation consequence: an arbitrary keyed spelling can
match an actual even station only on that occurrence's native input. -/
theorem station_keyed_match_pred {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) : e = o.sourcePred := by
  classical
  by_contra hne
  have hc := R5StarOrientationSelectOccurrenceChecked.occurrence_checked o e
    (by rw [hface]; exact Option.some_ne_none _) hne
  exact R5CertSelNativeProved.H3 k l ⟨o.sourceTile, e, hc, hface⟩ parity key p hspell

/-- The native input conclusion also applies directly to a rendered face.
Only the common installed frame label is cancelled; no keyed spelling is
inverted to recover a Port, key or parity. -/
theorem rendered_station_keyed_match_pred {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (parity : Bool) (key : Key) (p : Port)
    (hface : o.tile (σk k e) =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectKeyedRouteStructural.spell k parity key p))) :
    σk k e = o.pred := by
  change R5NativeSelectClassifier.renderSelect k false o.sourceTile (σk k e) = _ at hface
  rw [render_face] at hface
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hface
  have hspell := (FrozenFrames.label_injective _ hlabel).symm
  exact congrArg (σk k) (station_keyed_match_pred o e l hl parity key p hspell)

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
  have hc := R5StarOrientationSelectChecked.slot_checked k o.state o.row.b a
    o.index o.slot hx e (by simpa only [ht] using hface) hentry
  simpa only [ht] using hc

/-- Every keyed-matching actual station face is the first LU's downward
entry. This conclusion quantifies all actual rows, with no reachability gate. -/
theorem station_keyed_match_entry {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) : o.index = 0 ∧ e = zm := by
  classical
  by_contra hentry
  have hc := occurrence_checked_off_entry o e
    (by rw [hface]; exact Option.some_ne_none _) hentry
  exact R5CertSelNativeProved.H3 k l ⟨o.sourceTile, e, hc, hface⟩ parity key p hspell

/-- The station residual is exactly a class-5 launch at source state 0 or 2.
The source state remains attached to its actual transition occurrence. -/
theorem station_keyed_match_launch {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) :
    o.index = 0 ∧ e = zm ∧ l = (5, [o.row.s]) ∧
      (o.row.s = 0 ∨ o.row.s = 2) := by
  obtain ⟨hzero, he⟩ := station_keyed_match_entry o e l hface parity key p hspell
  have hinput := R5StarOrientationSelectInput.source_input_zero o hzero
  rw [o.sourcePred_zero hzero, ← he] at hinput
  have hl : l = (5, [o.row.s]) := Option.some.inj (hface.symm.trans hinput)
  refine ⟨hzero, he, hl, ?_⟩
  by_cases h0 : o.row.s = 0
  · exact Or.inl h0
  by_cases h2 : o.row.s = 2
  · exact Or.inr h2
  have hn := SelectStoreSpelling.launch_noKeyed k o.row.s h0 h2 parity key p
  exact False.elim (hn (by simpa only [hl] using hspell))

/-- Existing launch-prefix separation identifies the keyed launch constructor
for any matching arity-one even launch, including invalid station indices.
This is a scoped prefix argument, not general keyed-spelling injectivity. -/
theorem keyed_match_launch_port (k : Fin 4) (t : Nat)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, (5, [t]))) :
    p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace) := by
  by_cases ht : t < FamilySelectSpelling.stationNames.size
  · rw [SelectStoreSpelling.launch_exact k t ht] at hspell
    rcases SelectStoreSpelling.keyed5 k parity key p with hlaunch | hno
    · exact hlaunch
    · apply False.elim
      apply hno
      rw [hspell]
      exact ⟨(FamilySelectSpelling.stationNames[t] ++ ",3]]]").toList,
        by simp [SelectStoreSpelling.P5full, String.toList_append]⟩
  · obtain ⟨rest, hrest⟩ := SelectStoreSpelling.invalid_tilde false k 5 t
      (SelectStoreSpelling.nativeSpell_one_none false 5 t false _
        (by simpa using SelectStoreSpelling.evenTemplates_5) (by simpa using ht))
    exact False.elim (SelectStoreSpelling.tilde_not_c _ rest (hspell.trans hrest)
      (SelectStoreSpelling.keyed37 k parity key p).2)

/-- Every arbitrary keyed match on an actual even station is specifically
an odd ALIGN/PACE launch. No nonlaunch keyed Port can match such a station. -/
theorem station_keyed_match_port {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) :
    p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace) := by
  obtain ⟨_, _, hl, _⟩ := station_keyed_match_launch o e l hface parity key p hspell
  exact keyed_match_launch_port k o.row.s parity key p (by simpa only [hl] using hspell)

/-- All actual even station occurrences are excluded for a nonlaunch keyed
Port, with no restriction on the station face or its predecessor. -/
theorem station_nonlaunch_no_match {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port) (hp : p ≠ .launch) :
    FamilySelectKeyedRouteStructural.spell k parity key p ≠
      FamilySelectSpelling.spell k (false, l) := by
  intro hspell
  exact hp (station_keyed_match_port o e l hface parity key p hspell).1

/-- The separate actual-extra alternative is an upward head output with its
exact low class. The head input cannot match any keyed spelling. -/
theorem extra_keyed_match_output (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (l : Label)
    (hface : v e = some l) (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) :
    ∃ headKey : Key,
      v = R5StarOrientationSelectExtras.sourceHead headKey ∧ e = zp ∧
      l = (R5StarOrientationSelectExtras.keyCode headKey, []) := by
  have hnonblank : v e ≠ none := by rw [hface]; exact Option.some_ne_none _
  obtain ⟨headKey, rfl⟩ := R5StarOrientationSelectExtras.source_coverage k v hv e hnonblank
  rcases R5StarOrientationSelectExtras.source_support headKey e hnonblank with he | he
  · subst e
    have hl : l = (37, [R5StarOrientationSelectExtras.keyCode headKey]) :=
      Option.some.inj (hface.symm.trans (R5StarOrientationSelectExtras.source_input headKey))
    have hn := SelectStoreSpelling.head_noKeyed k
      (R5StarOrientationSelectExtras.keyCode headKey) parity key p
    exact False.elim (hn (by simpa only [hl] using hspell))
  · subst e
    exact ⟨headKey, rfl, rfl,
      Option.some.inj (hface.symm.trans (R5StarOrientationSelectExtras.source_output headKey))⟩

/-- Exact source-provenance boundary for the whole installed even stock:
an actual first station launch, or an actual head's upward low-class output.
In particular the low classes are not residual station possibilities. -/
theorem even_stock_keyed_match (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.stock) (e : Direction 3) (l : Label)
    (hface : v e = some l) (parity : Bool) (key : Key) (p : Port)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (false, l)) :
    (∃ o : EvenOccurrence k, v = o.sourceTile ∧ o.index = 0 ∧ e = zm ∧
      l = (5, [o.row.s]) ∧ (o.row.s = 0 ∨ o.row.s = 2)) ∨
    (∃ headKey : Key,
      v = R5StarOrientationSelectExtras.sourceHead headKey ∧ e = zp ∧
      l = (R5StarOrientationSelectExtras.keyCode headKey, [])) := by
  rcases (stock_coverage (tab k).base.data v).mp hv with ⟨o, rfl⟩ | hext
  · exact Or.inl ⟨o, rfl, station_keyed_match_launch o e l hface parity key p hspell⟩
  · exact Or.inr (extra_keyed_match_output k v hext e l hface parity key p hspell)

end Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary.station_keyed_match_pred
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary.station_keyed_match_launch
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary.station_keyed_match_port
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedEvenBoundary.even_stock_keyed_match
