/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver

@[expose] public section


/-!
# The generic R1 pass with separation along the driver order only

`PassDriver.Driver.pass_forced` asks the two separation obligations for *every*
pair of templates: a template shifted by `j ≥ 1` pitches must miss every
template, whatever the two states are.  Some passes violate this for pairs that
no row can realise.  The Q6SER restoration pass of R4 §6.3 is the example: its
single trigger station carries the 534-cell BACKWRITE detour, which reaches
back over the three previous stations and writes the head of the Q6 row
exactly where a *tail* station (double store) up to three pitches earlier would
write.  No row has a tail station before the trigger, because tail states never
lead back to the trigger state; the universally quantified obligation cannot
see that.

This module proves the same pass theorem with the separation obligations
restricted to *ordered* pairs: `follows s b t` is a relation, closed under the
driver (`follows_step`, `follows_closed`), that holds whenever a station
entered in `t` can come after the station entered in `s` reading `b`.
Separation is required only for such pairs.  Every other obligation, the pass
cut (`PassDriver.Driver.PassCut`) and the conclusion are those of `PassDriver`:
`pass_forced_follow` has literally the statement of `pass_forced`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

/-- **The finite obligations of a driver with ordered separation.**  The
fields other than `follows*`, `separated` and `exit_separated` are those of
`Obligations`.  `follows s b t` holds for the state entered right after the
station `(s, b)` and is inherited along every later transition.  Separation is
asked only for a station `(s, b)` shifted `j ≥ 1` pitches against a station
entered in a state `s'` with `follows s b s'`, and for the handoff of a live
station entered in such a state. -/
structure FollowObligations (S : System d Label) (index : PortIndex d Label) where
  follows : D.State → Bool → D.State → Prop
  follows_step : ∀ s b, follows s b (D.step s b)
  follows_closed : ∀ s b t b', follows s b t → follows s b (D.step t b')
  head_first : ∀ s b, (D.template s b).head? = some (D.first s b)
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  route : ∀ s b final, (final = true → D.live s b = true) →
    RouteOK S index (D.carried s b final ∪ D.parent s b final)
      (D.template s b ++ [D.exit s b final])
  exit_nonfinal : ∀ s b b', D.first (D.step s b) b' = translateMove D.shift (D.exit s b false)
  parent_produced : ∀ s b b' final, ∀ p ∈ D.parent (D.step s b) b' final,
    ∃ q ∈ D.template s b, p = Position.translate D.shift q.1
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' →
    ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1
  exit_separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' → D.live s' b' = true →
    ∀ q ∈ D.template s b, Position.translate (D.origin j) q.1 ≠ (D.exit s' b' true).1

/-- The ordered separation obligations needed only for distinct pass positions.
No routing or tile-system certificate is needed for this property. -/
structure NodupObligations where
  follows : D.State → Bool → D.State → Prop
  follows_step : ∀ s b, follows s b (D.step s b)
  follows_closed : ∀ s b t b', follows s b t → follows s b (D.step t b')
  nodup : ∀ s b final, (final = true → D.live s b = true) →
    ((D.template s b ++ [D.exit s b final]).map Prod.fst).Nodup
  separated : ∀ j, 1 ≤ j → ∀ s b s' b', follows s b s' →
    ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1

variable {D}

/-- Forget the routing fields when only distinct pass positions are needed. -/
def FollowObligations.toNodup {S : System d Label} {index : PortIndex d Label}
    (O : D.FollowObligations S index) : D.NodupObligations where
  follows := O.follows
  follows_step := O.follows_step
  follows_closed := O.follows_closed
  nodup := O.nodup
  separated := O.separated

/-- Every station of the rest of a row follows `(s, b)` once its entry state does. -/
theorem NodupObligations.follows_stations
    (O : D.NodupObligations) (s : D.State) (b : Bool) :
    ∀ (w : List Bool) (u : D.State), O.follows s b u → ∀ t ∈ D.stations u w, O.follows s b t.1 := by
  intro w
  induction w with
  | nil => intro u _ t ht; simp at ht
  | cons c w ih =>
      intro u hu t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hu
      · exact ih (D.step u c) (O.follows_closed s b u c hu) t ht

/-- Every station of the rest of a row follows `(s, b)` once its entry state does. -/
theorem FollowObligations.follows_stations {S : System d Label} {index : PortIndex d Label}
    (O : D.FollowObligations S index) (s : D.State) (b : Bool) :
    ∀ (w : List Bool) (u : D.State), O.follows s b u → ∀ t ∈ D.stations u w, O.follows s b t.1 := by
  intro w
  induction w with
  | nil => intro u _ t ht; simp at ht
  | cons c w ih =>
      intro u hu t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hu
      · exact ih (D.step u c) (O.follows_closed s b u c hu) t ht

/-- The last station of the rest of a row follows `(s, b)`. -/
theorem FollowObligations.follows_last {S : System d Label} {index : PortIndex d Label}
    (O : D.FollowObligations S index) (s : D.State) (b : Bool) :
    ∀ (w : List Bool) (u : D.State) (c : Bool), O.follows s b u →
      O.follows s b (D.lastStation u c w).1 := by
  intro w
  induction w with
  | nil => intro u c hu; exact hu
  | cons c' w ih =>
      intro u c hu
      rw [lastStation_cons]
      exact ih (D.step u c) c' (O.follows_closed s b u c hu)

variable (D)

/-- **One station is forced** (the `station_forced` of `PassDriver`, from the
ordered obligations; separation is not used here). -/
theorem station_forced_follow (S : System d Label) (index : PortIndex d Label)
    (O : D.FollowObligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (s : D.State) (b : Bool) (k : ℕ) (final : Bool) (st : S.State)
    (hlive : final = true → D.live s b = true)
    (hcarried : ∀ p ∈ D.carried s b final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hparent : ∀ p ∈ D.parent s b final,
      ¬ Configuration.Vacant st.1 (Position.translate (D.origin k) p))
    (hvacant : ∀ m ∈ D.placed s b k, Configuration.Vacant st.1 m.1)
    (hexit : Configuration.Vacant st.1 (translateMove (D.origin k) (D.exit s b final)).1)
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove (D.origin k) (D.first s b)}) :
    ∃ F : ForcedPrefix S (D.placed s b k).length,
      F.state 0 = st ∧
      List.ofFn (fun i : Fin (D.placed s b k).length =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        D.stationSchedule S s b k ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last (D.placed s b k).length)),
        fr.moves = {translateMove (D.origin k) (D.exit s b final)} := by
  obtain ⟨initial, hsingle⟩ := hfront
  have htranslate : D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)] =
      (D.template s b ++ [D.exit s b final]).map (translateMove (D.origin k)) := by
    simp [placed]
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
  have hcut : RouteCut S st
      ((D.carried s b final ∪ D.parent s b final).image (Position.translate (D.origin k)))
      (D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)]) := by
    constructor
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hq with h | h
      · exact hcarried q h
      · exact hparent q h
    · intro m hm
      rcases List.mem_append.mp hm with h | h
      · exact hvacant m h
      · rw [List.mem_singleton] at h
        subst h
        exact hexit
  have hfront : ∀ first rest,
      D.placed s b k ++ [translateMove (D.origin k) (D.exit s b final)] = first :: rest →
      initial.moves = {first} := by
    intro first rest heq
    have hh := O.head_first s b
    cases ht : D.template s b with
    | nil => simp [ht] at hh
    | cons x t =>
        rw [ht] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [placed, ht, List.map_cons, List.cons_append, List.cons.injEq] at heq
        rw [hsingle, ← heq.1, hh]
  obtain ⟨forced, hstart, hplaces, frontier, hfinish⟩ :=
    route_forcedPrefix_handoff S index hindex hτ
      (translateMove (D.origin k) (D.exit s b final)) (D.placed s b k)
      st initial _ hnodup hcut hfront hroute
  exact ⟨forced, hstart, hplaces, frontier, hfinish⟩

/-- **The generic pass theorem with ordered separation.**  Same statement as
`PassDriver.Driver.pass_forced`; the separation obligations are only used for
a station against the stations that follow it in the row. -/
theorem pass_forced_follow (S : System d Label) (index : PortIndex d Label)
    (O : D.FollowObligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1) :
    ∀ (w : List Bool) (s : D.State) (b : Bool) (st : S.State),
      D.live (D.lastStation s b w).1 (D.lastStation s b w).2 = true →
      D.PassCut S st s b w →
      ∃ (L : ℕ) (F : ForcedPrefix S L),
        F.state 0 = st ∧
        List.ofFn (fun i : Fin L =>
          ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
          D.passSchedule S s (b :: w) ∧
        ∃ fr : EnabledFrontier S (F.state (Fin.last L)), fr.moves = {D.finalExit s b w} := by
  intro w
  induction w with
  | nil =>
      intro s b st hlive hcut
      have hcarried := hcut.carried (s, b, []) (by simp)
      have hvacant := hcut.vacant (s, b, []) (by simp)
      obtain ⟨F, hstart, hplaces, fr, hfr⟩ :=
        D.station_forced_follow S index O hindex hτ s b 0 true st (fun _ => hlive)
          hcarried hcut.parent hvacant
          (by rw [translateMove_origin_zero]; exact hcut.finalVacant) hcut.frontier
      refine ⟨_, F, hstart, ?_, fr, ?_⟩
      · rw [hplaces, passSchedule_cons]
        simp [passSchedule]
      · simp only [hfr, translateMove_origin_zero, finalExit, lastStation_nil]
  | cons b' w ih =>
      intro s b st hlive hcut
      have hfirst : D.first (D.step s b) b' ∈ D.template (D.step s b) b' :=
        D.first_mem _ _ (O.head_first _ _)
      have hexitEq : translateMove (D.origin (b' :: w).length) (D.exit s b false) =
          translateMove (D.origin w.length) (D.first (D.step s b) b') := by
        rw [List.length_cons, translateMove_origin_succ, O.exit_nonfinal]
      have hcarried := hcut.carried (s, b, b' :: w) (by simp)
      have hvacant := hcut.vacant (s, b, b' :: w) (by simp)
      have hexit : Configuration.Vacant st.1
          (translateMove (D.origin (b' :: w).length) (D.exit s b false)).1 := by
        rw [hexitEq]
        exact hcut.vacant (D.step s b, b', w) (by simp) _
          (List.mem_map.mpr ⟨_, hfirst, rfl⟩)
      obtain ⟨F₁, hstart, hplaces₁, fr₁, hfr₁⟩ :=
        D.station_forced_follow S index O hindex hτ s b (b' :: w).length false st
          (fun h => absurd h Bool.false_ne_true) hcarried hcut.parent hvacant hexit
          hcut.frontier
      have hfollow := O.follows_stations s b (b' :: w) (D.step s b) (O.follows_step s b)
      -- the cut of the next station at the endpoint of this one
      have hnext : D.PassCut S (F₁.state (Fin.last _)) (D.step s b) b' w := by
        constructor
        · intro t ht p hp
          apply F₁.endpoint_occupied_of_initial
          rw [hstart]
          exact hcut.carried t (List.mem_cons_of_mem _ ht) p hp
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := O.parent_produced s b b' w.isEmpty p hp
          have h := F₁.endpoint_occupied_of_mem _ hplaces₁
            (Move.toPlacement S (translateMove (D.origin (b' :: w).length) q))
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
          simpa only [Move.toPlacement_position, translateMove, List.length_cons,
            translate_origin_succ] using h
        · intro t ht m hm
          apply F₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hcut.vacant t (List.mem_cons_of_mem _ ht) m hm
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [placed, List.mem_map] at hm
            obtain ⟨q', hq', rfl⟩ := hm
            have hlt := D.stations_length_lt _ _ t ht
            obtain ⟨j, hj, hk⟩ : ∃ j, 1 ≤ j ∧ (b' :: w).length = t.2.2.length + j :=
              ⟨(b' :: w).length - t.2.2.length, by omega, by omega⟩
            simp only [Move.toPlacement_position, translateMove]
            rw [hk, translate_origin_add]
            intro heq
            exact O.separated j hj _ _ _ _ (hfollow t ht) q hq q' hq'
              (Position.translate_injective _ heq).symm
        · apply F₁.endpoint_vacant_of_not_mem _ hplaces₁
          · rw [hstart]
            exact hcut.finalVacant
          · intro pl hpl
            simp only [stationSchedule, placed, List.mem_map] at hpl
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hpl
            simp only [Move.toPlacement_position, translateMove, finalExit]
            intro heq
            exact O.exit_separated (b' :: w).length (by simp) s b _ _
              (O.follows_last s b w (D.step s b) b' (O.follows_step s b)) hlive q hq heq.symm
        · refine ⟨fr₁, ?_⟩
          rw [hfr₁, hexitEq]
      obtain ⟨L₂, F₂, hF₂0, hplaces₂, fr₂, hfr₂⟩ :=
        ih (D.step s b) b' (F₁.state (Fin.last _)) hlive hnext
      have hjoin : F₁.state (Fin.last _) = F₂.state 0 := hF₂0.symm
      refine ⟨_, ForcedPrefix.append F₁ F₂ hjoin, ?_, ?_, ?_⟩
      · rw [ForcedPrefix.append_state_zero]
        exact hstart
      · rw [placements_append, hplaces₁, hplaces₂]
        exact (D.passSchedule_cons S s b (b' :: w)).symm
      · rw [ForcedPrefix.append_state_last]
        exact ⟨fr₂, hfr₂⟩

/-! ## Prefixes of a row

A row may be cut after any station: the stations read so far are forced, and
the frontier at the end is the next station's launch.  `continuing D` is the
driver whose every station is treated as nonfinal (its "handoff" is the
next LU); its pass theorem is the prefix theorem of `D`. -/

/-- The driver `D` with every station continuing: the final exit, carried
blockers and liveness of a station are those of a nonfinal station. -/
def continuing : Driver d Label where
  State := D.State
  step := D.step
  shift := D.shift
  template := D.template
  first := D.first
  exit := fun s b _ => D.exit s b false
  carried := fun s b _ => D.carried s b false
  parent := fun s b _ => D.parent s b false
  live := fun _ _ => true

/-! The continuing driver has the stations, origins, schedules and last
station of `D`. -/

theorem continuing_origin (k : ℕ) : D.continuing.origin k = D.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [origin_succ, origin_succ, ih]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem continuing_stations (s : D.State) (w : List Bool) :
    D.continuing.stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => rw [stations_cons, stations_cons, ih]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem continuing_lastStation (s : D.State) (b : Bool) (w : List Bool) :
    D.continuing.lastStation s b w = D.lastStation s b w := by
  induction w generalizing s b with
  | nil => rfl
  | cons b' w ih => rw [lastStation_cons, lastStation_cons, ih]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem continuing_passSchedule (S : System d Label) (s : D.State) (w : List Bool) :
    D.continuing.passSchedule S s w = D.passSchedule S s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      have hst : D.continuing.stationSchedule S s b w.length =
          D.stationSchedule S s b w.length := by
        unfold stationSchedule placed
        rw [continuing_origin]
        rfl
      rw [passSchedule_cons, passSchedule_cons, ih, hst]
      all_goals rfl

variable {D}

/-- The ordered obligations of `D` give those of `continuing D`: a continuing
station owes only the nonfinal obligations, and its handoff (the next LU) is
the first move of the next station, which ordered separation already keeps
apart from every earlier station. -/
def FollowObligations.continuing {S : System d Label} {index : PortIndex d Label}
    (O : D.FollowObligations S index) : D.continuing.FollowObligations S index where
  follows := O.follows
  follows_step := O.follows_step
  follows_closed := O.follows_closed
  head_first := O.head_first
  nodup := fun s b _ _ => O.nodup s b false (fun h => absurd h Bool.false_ne_true)
  route := fun s b _ _ => O.route s b false (fun h => absurd h Bool.false_ne_true)
  exit_nonfinal := O.exit_nonfinal
  parent_produced := fun s b b' _ p hp => O.parent_produced s b b' false p hp
  separated := by
    intro j hj s b s' b' hf q hq q' hq'
    rw [continuing_origin]
    exact O.separated j hj s b s' b' hf q hq q' hq'
  exit_separated := by
    intro j hj s b s' b' hfol _ q hq heq
    rw [continuing_origin] at heq
    have heq' : Position.translate (D.origin j) q.1 = (D.exit s' b' false).1 := heq
    have hfirst := D.first_mem (D.step s' b') false (O.head_first _ _)
    refine O.separated (j + 1) (by omega) s b (D.step s' b') false
      (O.follows_closed s b s' b' hfol) q hq _ hfirst ?_
    rw [O.exit_nonfinal s' b' false, D.translate_origin_succ]
    simp only [translateMove]
    rw [← heq']
    funext a
    simp only [Position.translate_apply]
    ring

variable (D)

/-- **Prefix theorem.**  For every row prefix `b :: w` (the row continues after
it), from a `PassCut` of `continuing D` (the cut of `D` with the nonfinal
guards at the last station and the next LU cell vacant) the system has one
forced prefix placing exactly the stations of `b :: w`, whose endpoint frontier
is exactly the launch of the next station (the nonfinal exit of the last
station).  No liveness of the run is needed. -/
theorem prefix_forced_follow (S : System d Label) (index : PortIndex d Label)
    (O : D.FollowObligations S index)
    (hindex : index.checkB S.tileSet = true) (hτ : S.temperature = 1)
    (w : List Bool) (s : D.State) (b : Bool) (st : S.State)
    (hcut : D.continuing.PassCut S st s b w) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        D.passSchedule S s (b :: w) ∧
      ∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {D.exit (D.lastStation s b w).1 (D.lastStation s b w).2 false} := by
  obtain ⟨L, F, h0, hpl, fr, hfr⟩ :=
    D.continuing.pass_forced_follow S index O.continuing hindex hτ w s b st rfl hcut
  refine ⟨L, F, h0, ?_, fr, ?_⟩
  · rw [hpl, continuing_passSchedule]
  · rw [hfr]
    unfold finalExit
    rw [continuing_lastStation]
    rfl

end Driver

#print axioms Driver.pass_forced_follow
#print axioms Driver.prefix_forced_follow

end Tile.Section4.Round3.PassDriver

#print axioms Tile.Section4.Round3.PassDriver.Driver.FollowObligations.toNodup
#print axioms Tile.Section4.Round3.PassDriver.Driver.NodupObligations.follows_stations
