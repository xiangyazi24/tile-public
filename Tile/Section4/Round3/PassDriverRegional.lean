/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver
public import Tile.Checker.FiniteSingletonRouteRegional

@[expose] public section


/-!
# A station run with a scoped frontier

The driver obligations, translated route check, and occupancy/vacancy cut are
the same as for `Driver.station_forced`. The entry frontier is asserted only
inside a window. The resulting canonical `WindowRun` records the exact station
schedule and keeps its positions in that window. Its unplaced exit is enabled
and is the only attachment inside the window if its cell lies there.

This theorem constructs one legal chronology. It does not classify arbitrary
interleavings of attachments outside the window.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

/-- The material and local-frontier premises for a station at origin `k`.
The launch is unique only inside `W`; other cells may have enabled moves. -/
structure StationRegionalCut (S : System d Label) (W : Set (Position d))
    (st : S.State) (s : D.State) (b : Bool) (k : ℕ) (final : Bool) : Prop where
  carried : ∀ p ∈ D.carried s b final,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p)
  parent : ∀ p ∈ D.parent s b final,
    ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p)
  vacant : ∀ m ∈ D.placed s b k, Configuration.Vacant st.1 m.1
  exitVacant : Configuration.Vacant st.1
    (translateMove (D.origin k) (D.exit s b final)).1
  frontier : ∀ p ∈ W, ∀ t, S.CanAttach st p t ↔
    (p = (translateMove (D.origin k) (D.first s b)).1 ∧
      t = (translateMove (D.origin k) (D.first s b)).2)

/-- The checked station route gives a canonical window run. Every scheduled
position lies in `W`. The exit is enabled at the endpoint, whether or not its
cell belongs to `W`. Within `W`, the only possible attachment is that exit;
if it lies outside `W`, no attachment in `W` is enabled. -/
theorem station_forced_regional (S : System d Label) (index : PortIndex d Label)
    (O : D.Obligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (W : Set (Position d)) (s : D.State) (b : Bool) (k : ℕ) (final : Bool)
    (st : S.State) (hlive : final = true → D.live s b = true)
    (hcut : D.StationRegionalCut S W st s b k final)
    (hplacedW : ∀ m ∈ D.placed s b k, m.1 ∈ W) :
    ∃ R : WindowRun S W (D.placed s b k).length,
      R.state 0 = st ∧
      List.ofFn (fun i : Fin (D.placed s b k).length =>
        ({ position := R.pos i, tile := R.tile i } : S.Placement)) =
          D.stationSchedule S s b k ∧
      (∀ i, R.pos i ∈ W) ∧
      S.CanAttach (R.state (Fin.last (D.placed s b k).length))
        (translateMove (D.origin k) (D.exit s b final)).1
        (translateMove (D.origin k) (D.exit s b final)).2 ∧
      (∀ p ∈ W, ∀ t,
        S.CanAttach (R.state (Fin.last (D.placed s b k).length)) p t ↔
          (p = (translateMove (D.origin k) (D.exit s b final)).1 ∧
            t = (translateMove (D.origin k) (D.exit s b final)).2)) := by
  have htranslate : D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)] =
      (D.template s b ++ [D.exit s b final]).map (translateMove (D.origin k)) := by
    simp [Driver.placed]
  have hnodup : ((D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]).map
      Prod.fst).Nodup := by
    rw [htranslate]
    have h := (O.nodup s b final hlive).map (Position.translate_injective (D.origin k))
    simpa [List.map_map, translateMove, Function.comp_def] using h
  have hroute : RouteOK S index
      ((D.carried s b final ∪ D.parent s b final).image (Position.translate (D.origin k)))
      (D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]) := by
    rw [htranslate]
    exact RouteOK.translate _ _ (O.route s b final hlive) (D.origin k)
  have hrouteCut : RouteCut S st
      ((D.carried s b final ∪ D.parent s b final).image (Position.translate (D.origin k)))
      (D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]) := by
    constructor
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hq with h | h
      · exact hcut.carried q h
      · exact hcut.parent q h
    · intro m hm
      rcases List.mem_append.mp hm with h | h
      · exact hcut.vacant m h
      · rw [List.mem_singleton] at h
        subst h
        exact hcut.exitVacant
  have hfirstMem : translateMove (D.origin k) (D.first s b) ∈ D.placed s b k := by
    exact List.mem_map.mpr ⟨D.first s b, D.first_mem s b (O.head_first s b), rfl⟩
  have hfirstW : (translateMove (D.origin k) (D.first s b)).1 ∈ W :=
    hplacedW _ hfirstMem
  have hen : S.CanAttach st (translateMove (D.origin k) (D.first s b)).1
      (translateMove (D.origin k) (D.first s b)).2 :=
    (hcut.frontier _ hfirstW _).mpr ⟨rfl, rfl⟩
  have hfirstHead : (D.placed s b k).headD
      (translateMove (D.origin k) (D.exit s b final)) =
        translateMove (D.origin k) (D.first s b) := by
    have hh := O.head_first s b
    cases ht : D.template s b with
    | nil => simp [ht] at hh
    | cons x xs =>
        rw [ht] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst x
        simp [Driver.placed, ht]
  obtain ⟨run, hstart, hplaces, hinside, henExit, hfinish⟩ :=
    route_regional_handoff S index hindex hτ W
      (translateMove (D.origin k) (D.exit s b final)) (D.placed s b k)
      st ((D.carried s b final ∪ D.parent s b final).image
        (Position.translate (D.origin k)))
      hplacedW hnodup hrouteCut
      (by simpa only [hfirstHead] using hcut.frontier)
      (by simpa only [hfirstHead] using hen) hroute
  exact ⟨run, hstart, by simpa only [Driver.stationSchedule] using hplaces,
    hinside, henExit, hfinish⟩

#print axioms station_forced_regional

end Driver
end Tile.Section4.Round3.PassDriver
