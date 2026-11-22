/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStockFast
public import Tile.Construction.Prefix.ReaderTemplates
public import Tile.Construction.Prefix.SourceStateClass
public import Tile.Construction.Prefix.PathGeometry
public import Tile.Construction.Prefix.PositiveParent
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.List.Zip
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# Q6SER station side facts, proved at a variable station

`qstationOK s b` checks a station template: its head, its fork cell, the class
geometry of every cell (`qcellOK`), the two route checks, the length of the template
and the written bit (`qwriteOK`).  Only the route checks depend on the stock rows
along the route.  The other facts depend on the station only through its geometry,
and the geometry is not data: `qkindOf s b` is computed from the read bit `b`, the
written bit `(qdelta s b).1` and the class `qcls s b`, and each of the seven
geometries is the source cell list of its case
(`Tile.Construction.Passes.Lift.SemanticGeometry.suffix`). The rows of the template are the station
rule's rows (`Q6serGen.qidx_rule`), so its LU row is `qLu s` by construction.

So each side fact is proved once at a variable station, on the source cells
`Tile.Construction.Passes.Lift.SemanticGeometry.positions` of the station (`qgeom_positions`): the
geometry suffix is the source suffix at the typed state (`qsuffix_source`), after one table fact
about the driver (`qcls_cases`).  Distinctness is the source route's freshness
(`Tile.Construction.Prefix.PositiveParent.station_positions_nodup`).  The class geometry, the exits
and the written bit follow from one region fact per piece of the station (reader, store, double
store, return, LO, marker, BACKWRITE, guide, fork), each from the piece's source corners or its
explicit arithmetic runs; no geometry is expanded cell by cell.  The length of the template is the
number of cells of the source station (`qlen_ok`): the rule has one row per source cell
(`Tile.Construction.Prefix.StockTemplate.templateRows_length`).

`qstationOK_of_route` replaces `qstationOK_of_parts` in the generated station checks,
which now prove only the two route checks of each station.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.ReaderStock

/-- **Driver-table fact.** Every station is ordinary (class 0), or a tail station
(class 1) that writes the bit it reads, or the trigger station (class 2), which reads
and writes `false`.  These are the facts the geometry selector `qkind` relies on;
they are a property of the literal driver table, checked per entry. -/
theorem qcls_cases (s : QState) (b : Bool) :
    qcls s b = 0 ∨ (qcls s b = 1 ∧ (qdelta s b).1 = b) ∨
      (qcls s b = 2 ∧ b = false ∧ (qdelta s b).1 = false) := by
  cases s <;> cases b <;> decide

/-- A geometry is the common reader prefix followed by its suffix. -/
theorem qsuffix_coordinates {b : Bool} (k : GeometryKind b) :
    k.coordinates readerGeometries = readerPrefix b ++ qsuffix k := by
  cases k <;> rfl

/-- The cells of a station template, at a variable station. -/
theorem qgeom_qgeoOf (s : QState) (b : Bool) :
    qgeom (qgeoOf s b) = readerPrefix b ++ qsuffix (qkindOf s b) :=
  (GeometryCatalog.at_ordinal readerGeometries (qkindOf s b)).trans (qsuffix_coordinates _)

/-- The row ordinals of a station template, at a variable station: the LU row is
`qLu s` by construction. -/
theorem qidx_eq (s : QState) (b : Bool) :
    qidx s b = qLu s :: Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 1) ::
      Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 2) ::
          Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 3) ::
      Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 4) ::
          Tile.Construction.Prefix.Stock.q6Idx (.branch (sourceState s) b 0) ::
      (Tile.Construction.Prefix.StockTemplate.tailRows (sourceState s) b).map
          Tile.Construction.Prefix.Stock.q6Idx := (rfl)

/-- The station class decides the tail and trigger flags of the source state. -/
private theorem class_flags (src : Tile.Construction.Prefix.State.State) (b : Bool) :
    (Tile.Construction.Prefix.Transition.stationClass src b = 0 →
      Tile.Construction.Prefix.Transition.isTrigger src b = false ∧
          Tile.Construction.Prefix.Transition.hasTail src = false) ∧
    (Tile.Construction.Prefix.Transition.stationClass src b = 1 →
      Tile.Construction.Prefix.Transition.isTrigger src b = false ∧
          Tile.Construction.Prefix.Transition.hasTail src = true) ∧
    (Tile.Construction.Prefix.Transition.stationClass src b = 2 →
      Tile.Construction.Prefix.Transition.isTrigger src b = true ∧
          Tile.Construction.Prefix.Transition.hasTail src = false) := by
  have hnt : Tile.Construction.Prefix.Transition.isTrigger src b = true →
      Tile.Construction.Prefix.Transition.hasTail src = false := by
    intro h
    obtain ⟨p, rfl, hp, -⟩ := (Tile.Construction.Prefix.Transition.trigger_iff src b).mp h
    have hn : ¬ ([false, false, false] <+: p.1) := by
      rw [hp]; intro hpre; have := hpre.length_le; simp at this
    simp [Tile.Construction.Prefix.Transition.hasTail, hn]
  unfold Tile.Construction.Prefix.Transition.stationClass
  cases hi : Tile.Construction.Prefix.Transition.isTrigger src b <;>
    cases ht : Tile.Construction.Prefix.Transition.hasTail src <;> simp_all

/-- **The geometry suffix of a station is the source suffix at its typed state.**  At a variable
station, from the two driver-table facts `sourceState_writtenBit` and `sourceState_stationClass` and
the class cases `qcls_cases`. -/
theorem qsuffix_source (s : QState) (b : Bool) :
    qsuffix (qkindOf s b) =
      Tile.Construction.Passes.Lift.SemanticGeometry.suffix b
          (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b) := by
  have hc := Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass s b
  rw [Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit]
  unfold qkindOf
  obtain ⟨h0, h1, h2⟩ := class_flags (sourceState s) b
  rcases qcls_cases s b with h | ⟨h, hw⟩ | ⟨h, hb, hw⟩
  · obtain ⟨hi, ht⟩ := h0 (hc.trans h)
    rw [h, hi, ht]
    generalize (qdelta s b).1 = c
    cases b <;> cases c <;> rfl
  · obtain ⟨hi, ht⟩ := h1 (hc.trans h)
    rw [h, hi, ht, hw]
    cases b <;> rfl
  · subst hb
    obtain ⟨hi, ht⟩ := h2 (hc.trans h)
    rw [h, hi, ht, hw]
    rfl

/-- The template has as many cells as row ordinals: both are the cells of the source station. -/
theorem qlen_ok (s : QState) (b : Bool) :
    (qgeom (qgeoOf s b)).length = (qidx s b).length := by
  rw [qgeom_qgeoOf, qsuffix_source, ← Tile.Construction.Passes.Lift.SemanticGeometry.positions_eq,
    ← Tile.Construction.Passes.Lift.SemanticGeometry.station_positions, List.length_map,
    ← Tile.Construction.Prefix.StockTemplate.templateRows_length, qidx_rule,
        Tile.Construction.Prefix.StockTemplate.templateIdx, List.length_map]

/-- The cells of the template are its geometry. -/
theorem qtemplate_fst (s : QState) (b : Bool) :
    (qtemplate s b).map Prod.fst = qgeom (qgeoOf s b) :=
  List.map_fst_zip (Nat.le_of_eq (qlen_ok s b))

/-! ## The template cells are the source station cells

`qgeom (qgeoOf s b)` is `Tile.Construction.Passes.Lift.SemanticGeometry.positions` at the read bit,
the written bit and the tail and trigger flags of the source state.  The side facts below are proved
on `positions` piece by piece: each piece is a source path constructor, and its cells are bounded by
its source corners (`Tile.Construction.Prefix.PathGeometry`) or by its explicit arithmetic runs.  No
geometry is expanded cell by cell.
-/

/-- The cells of a station template are the source station cells. -/
theorem qgeom_positions (s : QState) (b : Bool) :
    qgeom (qgeoOf s b) =
      Tile.Construction.Passes.Lift.SemanticGeometry.positions b
          (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b) := by
  rw [qgeom_qgeoOf, qsuffix_source, ← Tile.Construction.Passes.Lift.SemanticGeometry.positions_eq]

/-- The source station cells are distinct (the constructor-level freshness of the source route). -/
private theorem positions_nodup (s : QState) (b : Bool) :
    (Tile.Construction.Passes.Lift.SemanticGeometry.positions b
        (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b)).Nodup := by
  rw [← Tile.Construction.Passes.Lift.SemanticGeometry.station_positions]
  exact Tile.Construction.Prefix.PositiveParent.station_positions_nodup _ _

private theorem pos_0 (x y z : ℤ) : pos x y z 0 = x := rfl
private theorem pos_1 (x y z : ℤ) : pos x y z 1 = y := rfl
private theorem pos_2 (x y z : ℤ) : pos x y z 2 = z := rfl

private theorem pos_ext {q : Position 3} {x y z : ℤ} (h0 : q 0 = x) (h1 : q 1 = y)
    (h2 : q 2 = z) : q = pos x y z := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

/-- The region facts of a cell at or above the working row (`z ≥ 0`), for read bit `b` and
written bit `w`. -/
private abbrev GoodUp (b w : Bool) (x y z : ℤ) : Prop :=
  0 ≤ z → -1 ≤ x ∧ x ≤ 31 ∧ (x = -1 → z ≤ 2 ∧ (y ≠ 1 ∨ z ≠ 0)) ∧
    (x = 31 → (y = 1 ∧ z = 0) ∨ 6 ≤ z) ∧
    (x = 2 → z = 0 → y = 1 ∨ y = Tile.Construction.Prefix.PrefixStructuralReader.branchY b ∨
      y = Tile.Construction.Prefix.Store.sourceStoreY w + 1)

/-- The region facts of a cell below the working row (`z < 0`): it belongs to a tail or trigger
station, and outside the trigger detour it lies at `x ≥ -4` and meets the probe row `z = -14` at
`x = 2` only at the written bit's double store. -/
private abbrev GoodDown (w tail trig : Bool) (x y z : ℤ) : Prop :=
  z < 0 → x ≤ 27 ∧ (tail = true ∨ trig = true) ∧
    (trig = false → -4 ≤ x ∧ (x = 2 → z = -14 → y = Tile.Construction.Prefix.Store.sourceStoreY w +
        1))

private abbrev Good (b w tail trig : Bool) (x y z : ℤ) : Prop :=
  GoodUp b w x y z ∧ GoodDown w tail trig x y z

private theorem goodUp_intro {b w : Bool} {x y z : ℤ}
    (h1 : 0 ≤ z → -1 ≤ x) (h2 : 0 ≤ z → x ≤ 31) (h3 : 0 ≤ z → x = -1 → z ≤ 2)
    (h4 : 0 ≤ z → x = -1 → y ≠ 1 ∨ z ≠ 0) (h5 : 0 ≤ z → x = 31 → (y = 1 ∧ z = 0) ∨ 6 ≤ z)
    (h6 : 0 ≤ z → x = 2 → z = 0 → y = 1 ∨ y =
        Tile.Construction.Prefix.PrefixStructuralReader.branchY b ∨
      y = Tile.Construction.Prefix.Store.sourceStoreY w + 1) :
    GoodUp b w x y z :=
  fun hz => ⟨h1 hz, h2 hz, fun hx => ⟨h3 hz hx, h4 hz hx⟩, h5 hz, h6 hz⟩

private theorem good_of_up {b w tail trig : Bool} {x y z : ℤ} (hz : 0 ≤ z)
    (hu : GoodUp b w x y z) : Good b w tail trig x y z :=
  ⟨hu, fun h => absurd h (by omega)⟩

private theorem good_of_down {b w tail trig : Bool} {x y z : ℤ} (hz : z < 0)
    (hd : GoodDown w tail trig x y z) : Good b w tail trig x y z :=
  ⟨fun h => absurd h (by omega), hd⟩

/-- A cell with `0 ≤ x ≤ 30` other than `x = 2`, or with `3 ≤ x ≤ 30`, at `z ≥ 0`, meets no
boundary clause. -/
private theorem good_of_inner {b w tail trig : Bool} {x y z : ℤ} (hz : 0 ≤ z)
    (hx1 : 3 ≤ x) (hx2 : x ≤ 30) : Good b w tail trig x y z :=
  good_of_up hz (goodUp_intro (fun _ => by omega) (fun _ => by omega) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

/-! ### The pieces of a station -/

private theorem reader_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) :
    Good b w tail trig (q 0) (q 1) (q 2) := by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos, pos_0, pos_1, pos_2] <;>
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

private theorem rawStore_facts (b w : Bool) (r : Position 3)
    (hr : r ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    -1 ≤ r 0 ∧ r 0 ≤ 2 ∧ 0 ≤ r 2 ∧ r 2 ≤ 2 ∧
      (r 0 = -1 → r 2 = 0 → r 1 = Tile.Construction.Prefix.Store.sourceStartY b) ∧
      (r 0 = 2 → r 2 = 0 → r 1 = Tile.Construction.Prefix.Store.sourceStoreY w) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.rawStore at hr
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    List.not_mem_nil, or_false, or_assoc] at hr
  rcases hr with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pos_0, pos_1, pos_2] <;>
    exact ⟨by omega, by omega, by omega, by omega, fun _ _ => by omega, fun _ _ => by omega⟩

private theorem store_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.store b w) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w <;> simp [Tile.Construction.Prefix.Store.sourceStoreY]
  have hS : Tile.Construction.Prefix.Store.sourceStartY b = 3 ∨
      Tile.Construction.Prefix.Store.sourceStartY b = -1 := by
    cases b <;> simp [Tile.Construction.Prefix.Store.sourceStartY]
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.store at hq
  try dsimp only at hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  try dsimp only at hq
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rawStore_facts b w r hr
  have hshift : q = Tile.Construction.Prefix.StationShift.northShift
      (Tile.Construction.Prefix.Store.sourceStoreY w) r ∨
      q = pos (-1) (Tile.Construction.Prefix.Store.sourceStoreY w) 2 := by
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inl (List.mem_singleton.mp hq)
  rcases hshift with rfl | rfl
  · unfold Tile.Construction.Prefix.StationShift.northShift
    simp only [pos_0, pos_1, pos_2]
    by_cases hle : Tile.Construction.Prefix.Store.sourceStoreY w ≤ r 1
    · rw [if_pos hle]
      exact good_of_up r2 (goodUp_intro (fun _ => r0) (fun _ => by omega) (fun _ _ => r3)
        (fun _ hx => by
          by_cases hz0 : r 2 = 0
          · have := r4 hx hz0
            omega
          · omega)
        (fun _ _ => by omega) (fun _ hx hz0 => by have := r5 hx hz0; omega))
    · rw [if_neg hle]
      exact good_of_up r2 (goodUp_intro (fun _ => r0) (fun _ => by omega) (fun _ _ => r3)
        (fun _ hx => by
          by_cases hz0 : r 2 = 0
          · have := r4 hx hz0
            omega
          · omega)
        (fun _ _ => by omega) (fun _ hx hz0 => by have := r5 hx hz0; omega))
  · simp only [pos_0, pos_1, pos_2]
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

private theorem doublePoints_facts (Y : ℤ) (p : Tile.Construction.Prefix.NativeReturn.Pt)
    (hp : p ∈ Tile.Construction.Prefix.Tail.doublePoints Y) :
    p.2.1 = Y ∧ 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ -14 ≤ p.2.2 ∧ p.2.2 ≤ -1 := by
  have hr := Tile.Construction.Prefix.PathGeometry.doublePoints_rectangle Y p hp
  refine ⟨?_, hr⟩
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false, or_assoc] at hp
  rcases hp with ⟨k, -, rfl⟩ | rfl | rfl | ⟨k, -, rfl⟩ | rfl | ⟨k, -, rfl⟩ <;> rfl

private theorem double_good (b w trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.double w) :
        Good b w true trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.double at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) := by
    unfold Tile.Construction.Prefix.Tail.doublePoint
    exact List.getElem_mem _
  change Good b w true trig
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).1
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).2.1
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).2.2
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = p at hp ⊢
  obtain ⟨hy, hx1, hx2, hz1, hz2⟩ := doublePoints_facts _ p hp
  exact good_of_down (by omega) (fun _ => ⟨by omega, Or.inl rfl, fun _ =>
      ⟨by omega, fun _ _ => hy⟩⟩)

private theorem oddReturn_facts (w : Bool) (p : Tile.Construction.Prefix.NativeReturn.Pt)
    (hp : p ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    3 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2.2 := by
  simp only [Tile.Construction.Prefix.NativeReturn.oddReturnPoints, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false, or_assoc] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | ⟨k, -, rfl⟩ | rfl | ⟨k, -, rfl⟩ | rfl | rfl | rfl |
    rfl <;> exact ⟨by simp, by simp, by simp⟩

private theorem returning_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.returning w) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.returning at hq
  try dsimp only at hq
  obtain ⟨i, -, hq⟩ := List.mem_flatMap.mp hq
  try dsimp only at hq
  have hp : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w := by
    unfold Tile.Construction.Prefix.NativeReturn.returnPoint
    exact List.getElem_mem _
  have hq' : q = Tile.Construction.Prefix.StationShift.northShift
      (Tile.Construction.Prefix.Store.sourceStoreY w)
        (pos (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).1
          (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).2.1
          (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).2.2) ∨
      q = pos 5 (Tile.Construction.Prefix.Store.sourceStoreY w) 3 := by
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      exact hq
    · exact Or.inl (List.mem_singleton.mp hq)
  generalize Tile.Construction.Prefix.NativeReturn.returnPoint true w i = p at hp hq'
  obtain ⟨hx1, hx2, hz⟩ := oddReturn_facts w p hp
  rcases hq' with rfl | rfl
  · unfold Tile.Construction.Prefix.StationShift.northShift
    simp only [pos_0, pos_1, pos_2]
    exact good_of_inner hz hx1 (by omega)
  · simp only [pos_0, pos_1, pos_2]
    exact good_of_inner (by omega) (by omega) (by omega)

private theorem lo_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ [Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)]) : Good b w tail trig (q 0) (q 1) (q 2) := by
  rw [List.mem_singleton] at hq
  subst hq
  unfold Tile.Construction.Prefix.StationShift.northShift
  simp only [pos_0, pos_1, pos_2]
  exact good_of_inner (by omega) (by omega) (by omega)

private theorem marker_good (b w trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.marker) :
        Good b w true trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.marker at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Tail.markerPoint i ∈
      Tile.Construction.Prefix.Tail.markerPoints := by
    unfold Tile.Construction.Prefix.Tail.markerPoint
    exact List.getElem_mem _
  change Good b w true trig (Tile.Construction.Prefix.Tail.markerPoint i).1
    (Tile.Construction.Prefix.Tail.markerPoint i).2.1 (Tile.Construction.Prefix.Tail.markerPoint
        i).2.2
  generalize Tile.Construction.Prefix.Tail.markerPoint i = p at hp ⊢
  have hz := Tile.Construction.Prefix.PathGeometry.marker_z_neg p hp
  have hx := Tile.Construction.Prefix.PathGeometry.marker_x_bounds p hp
  have hav := Tile.Construction.Prefix.PathGeometry.marker_avoids_double_rectangle p hp
  exact good_of_down hz (fun _ => ⟨by omega, Or.inl rfl, fun _ => ⟨by omega, fun _ _ => by omega⟩⟩)

private theorem backwrite_good (b w tail : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.backwrite) :
        Good b w tail true (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.backwrite at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint i ∈
      Tile.Construction.Prefix.Backwrite.backwritePoints := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoint
    exact List.getElem_mem _
  change Good b w tail true (Tile.Construction.Prefix.Backwrite.backwritePoint i).1
    (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2
  generalize Tile.Construction.Prefix.Backwrite.backwritePoint i = p at hp ⊢
  have hz := Tile.Construction.Prefix.PathGeometry.backwrite_z_neg p hp
  have hx := Tile.Construction.Prefix.PathGeometry.backwrite_x_le p hp
  exact good_of_down hz (fun _ => ⟨by omega, Or.inr rfl, fun h => absurd h (by decide)⟩)

private theorem getElem_succ_mem_drop_one {α : Type} :
    ∀ (l : List α) (i : Nat) (h : i + 1 < l.length), l[i + 1] ∈ l.drop 1
  | [], _, h => absurd h (by simp)
  | _ :: t, i, h => by
    simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ]
    exact List.getElem_mem _

private theorem guide_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.guide) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.guide at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Guide.thisPoint i ∈
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 :=
    getElem_succ_mem_drop_one Tile.Construction.Prefix.Guide.guidePoints i.val
      (by rw [Tile.Construction.Prefix.Guide.guide_length]; omega)
  change Good b w tail trig (Tile.Construction.Prefix.Guide.thisPoint i).1
    (Tile.Construction.Prefix.Guide.thisPoint i).2.1 (Tile.Construction.Prefix.Guide.thisPoint
        i).2.2
  generalize Tile.Construction.Prefix.Guide.thisPoint i = p at hp ⊢
  obtain ⟨hx8, hz0⟩ := Tile.Construction.Prefix.PathGeometry.guide_bounds p hp
  obtain ⟨hx31, heast⟩ := Tile.Construction.Prefix.PathGeometry.guide_east p hp
  have h31 : p.1 = 31 → (p.2.1 = 1 ∧ p.2.2 = 0) ∨ 6 ≤ p.2.2 := fun hx => (heast hx).symm
  exact good_of_up hz0 (goodUp_intro (fun _ => by omega) (fun _ => hx31) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun _ => h31) (fun _ _ _ => by omega))

/-- **Every cell of a station lies in its region.**  By the station's pieces. -/
private theorem positions_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig) :
    Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions at hq
  simp only [List.mem_append] at hq
  rcases hq with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact reader_good b w tail trig q h
  · exact store_good b w tail trig q h
  · cases tail
    · simp at h
    · exact double_good b w trig q h
  · exact returning_good b w tail trig q h
  · exact lo_good b w tail trig q h
  · cases tail
    · simp at h
    · exact marker_good b w trig q h
  · cases trig
    · simp at h
    · exact backwrite_good b w tail q h
  · exact guide_good b w tail trig q h
  · rw [List.mem_singleton] at h
    subst h
    simp only [pos_0, pos_1, pos_2]
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- Neither exit is a station cell: both lie on the plane `x = 31` below height six, off
the fork. -/
private theorem exits_not_mem (b w tail trig : Bool) :
    pos 31 1 1 ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig ∧
      pos 31 2 0 ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig := by
  constructor
  · intro h
    have hu := (positions_good b w tail trig _ h).1 (by decide)
    rcases hu.2.2.2.1 rfl with ⟨_, h2⟩ | h2 <;> exact absurd h2 (by decide)
  · intro h
    have hu := (positions_good b w tail trig _ h).1 (by decide)
    rcases hu.2.2.2.1 rfl with ⟨h2, _⟩ | h2 <;> exact absurd h2 (by decide)

/-- The template and its next-station exit have distinct positions. -/
theorem qnodup_next (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup := by
  rw [qtemplate_fst, qgeom_positions]
  apply List.Nodup.append (positions_nodup s b) (by simp)
  intro p hp hexit
  have heq := List.mem_singleton.mp hexit
  subst p
  exact (exits_not_mem _ _ _ _).1 hp

/-- The template and its completed-pass exit have distinct positions. -/
theorem qnodup_done (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup := by
  rw [qtemplate_fst, qgeom_positions]
  apply List.Nodup.append (positions_nodup s b) (by simp)
  intro p hp hexit
  have heq := List.mem_singleton.mp hexit
  subst p
  exact (exits_not_mem _ _ _ _).2 hp

/-- The template starts at the LU cell with the LU row of the state. -/
theorem qhead_ok (s : QState) (b : Bool) :
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) := by
  unfold qtemplate
  rw [qgeom_qgeoOf, qidx_eq]
  rfl

/-- The template occupies the decision fork, the last cell of the source station. -/
theorem qmem_ok (s : QState) (b : Bool) :
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst := by
  rw [qtemplate_fst, qgeom_positions]
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem qcellOK_of_good {b w tail trig : Bool} {q : Position 3}
    (hg : Good b w tail trig (q 0) (q 1) (q 2)) :
    qcellOK (if trig = true then 2 else if tail = true then 1 else 0) q = true := by
  obtain ⟨hu, hd⟩ := hg
  unfold qcellOK
  apply decide_eq_true
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hu hz
    refine ⟨h1, h2, fun hx => ⟨(h3 hx).1, fun heq => ?_⟩, fun hx => ?_⟩
    · have ey : q 1 = 1 := congrFun heq 1
      have ez : q 2 = 0 := congrFun heq 2
      rcases (h3 hx).2 with h | h
      · exact h ey
      · exact h ez
    · rcases h4 hx with ⟨hy, hz0⟩ | h
      · exact Or.inl (pos_ext hx hy hz0)
      · exact Or.inr h
  · obtain ⟨h1, h2, h3⟩ := hd hz
    refine ⟨h1, fun hc => ?_, ?_⟩
    · cases trig
      · exact (h3 rfl).1
      · exact (hc rfl).elim
    · cases trig
      · cases tail
        · rcases h2 with h | h <;> exact absurd h (by decide)
        · decide
      · simp

/-- Every cell of the template satisfies the geometry of its class, by the region of each
piece of the source station. -/
theorem qcell_ok (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true := by
  rw [qtemplate_fst,
      qgeom_positions, ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass]
  unfold Tile.Construction.Prefix.Transition.stationClass
  apply List.all_eq_true.mpr
  intro q hq
  exact qcellOK_of_good (positions_good _ _ _ _ q hq)

/-- The store's last cell, shifted north, is the next read guard of the written bit. -/
private theorem store_write (b w : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.store b w := by
  have hraw : pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0 ∈
      Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w := by
    unfold Tile.Construction.Passes.Lift.SemanticGeometry.rawStore
    apply List.mem_append_right
    simp
  have hne : pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0 ≠
      pos (-1) (Tile.Construction.Prefix.Store.sourceStoreY w) 2 := by
    intro heq
    have h : (0 : ℤ) = 2 := congrFun heq (2 : Fin 3)
    omega
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.store
  apply List.mem_flatMap.mpr
  refine ⟨pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0, hraw, ?_⟩
  rw [if_neg hne]
  simp only [List.mem_singleton]
  cases w <;> rfl

private theorem guard_mem (b w tail trig : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact store_write b w

private theorem guard_not_mem (b w tail trig : Bool) :
    nextReadGuard (!w) ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail
        trig := by
  intro h
  have hu := (positions_good b w tail trig _ h).1
  cases w <;> cases b <;> exact absurd ((hu (by decide)).2.2.2.2 rfl rfl) (by decide)

private theorem probe_mem (b w : Bool) :
    probeStore w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w true false := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  change probeStore w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.double w
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.double
  exact List.mem_map.mpr ⟨⟨13, by decide⟩, List.mem_finRange _, by cases w <;> rfl⟩

private theorem probe_not_mem (b w : Bool) :
    probeStore (!w) ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w true false := by
  intro h
  have hd := (positions_good b w true false _ h).2
  cases w <;> exact absurd (((hd (by decide)).2.2 rfl).2 rfl rfl) (by decide)

/-- The station deposits its written bit: the store's last cell is the written bit's read guard,
and a tail station's double store holds its probe cell. -/
theorem qwrite_ok (s : QState) (b : Bool) : qwriteOK s b = true := by
  simp only [qwriteOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [qgeom_positions, ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit,
    ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass]
  unfold Tile.Construction.Prefix.Transition.stationClass
  generalize (Tile.Construction.Prefix.Transition.step (sourceState s) b).1 = w
  generalize Tile.Construction.Prefix.Transition.hasTail (sourceState s) = tail
  generalize Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b = trig
  refine ⟨⟨guard_mem b w tail trig, guard_not_mem b w tail trig⟩, ?_⟩
  cases trig
  · cases tail
    · left; decide
    · right; exact ⟨probe_mem b w, probe_not_mem b w⟩
  · left; simp

end Tile.Construction.Prefix.Q6serGen

#print axioms Tile.Construction.Prefix.Q6serGen.qnodup_next
#print axioms Tile.Construction.Prefix.Q6serGen.qnodup_done
#print axioms Tile.Construction.Prefix.Q6serGen.qcell_ok
#print axioms Tile.Construction.Prefix.Q6serGen.qwrite_ok
#print axioms Tile.Construction.Prefix.Q6serGen.qmem_ok
