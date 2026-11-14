/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SpatialBlock
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Section4.Round3.CrossBlock

@[expose] public section


/-!
# Regional pass safety and chronological projection

The CrossBlock locality and block-family theorems supply all attachment
reasoning. This module records the actual joint placement subsequence, scopes
the entry frontier, and adapts a probe pass to its finite physical view.
Projection is a safety statement; reaching the completed phase is separate.
The probe adapter retains an explicit bound on the isolated initial support.
Neither a PassCut nor the joint block invariant supplies that bound.
-/

set_option autoImplicit false
open Tile.ATAM Tile.Geometry

namespace Tile.Section4.Round3.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {U : System d Label} {N : ℕ}

/-- A singleton frontier outside a window makes the endpoint quiet inside it. -/
theorem hquiet_of_singleton_exit {st : U.State} {W : Set (Position d)}
    (fr : EnabledFrontier U st)
    {e : Position d × TileType d (GluePort Label)}
    (hfr : fr.moves = {e}) (hout : e.1 ∉ W) :
    ∀ p ∈ W, ∀ t, ¬ U.CanAttach st p t := by
  intro p hp t hatt
  have hm := (fr.exact p t).mpr hatt
  rw [hfr, Finset.mem_singleton] at hm
  exact hout ((congrArg Prod.fst hm) ▸ hp)

/-- Chronological placements of a window run. -/
def WindowRun.placements {W : Set (Position d)} (R : WindowRun U W N) :
    List U.Placement :=
  List.ofFn fun i => ⟨R.pos i, R.tile i⟩

/-- The actual chronological subsequence of joint placements landing in a view. -/
noncomputable def windowProjection (W : Set (Position d)) (l : List U.Placement) :
    List U.Placement := by
  classical
  exact l.filter (fun pl => decide (pl.position ∈ W))

/-- Refinement of `follows_step` retaining the events of a given PlacementRun.
Starting at phase i, the window subsequence extends the schedule prefix at i.
The only inside step is the recorded one; outside steps leave the phase fixed. -/
private theorem projection_from (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N)
    (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ : U.State}
    (hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U W y.1)
    {y x : U.State} {l : List U.Placement} (run : U.PlacementRun y l x)
    (hy : U.FiniteProduces x₀ y) (i : Fin (N + 1))
    (hagree : ∀ q ∈ W, y.1 q = (R.state i).1 q) :
    ∃ j : Fin (N + 1),
      R.placements.take i.val ++ windowProjection W l = R.placements.take j.val ∧
      ∀ q ∈ W, x.1 q = (R.state j).1 q := by
  classical
  induction run generalizing i with
  | nil => exact ⟨i, by simp [windowProjection], hagree⟩
  | @cons before finish pl rest enabled tail ih =>
      have hnext := hy.trans (Relation.ReflTransGen.single
        (U.canAttach_oneStep before pl.position pl.tile enabled))
      by_cases hp : pl.position ∈ W
      · cases i using Fin.lastCases with
        | last =>
            exact False.elim (hquiet pl.position hp pl.tile
              ((canAttach_iff_of_window hτ hagree (hsupp _) (hrely _ hy)
                hp pl.tile).mp enabled))
        | cast k =>
            have hforced := (forced_in_window hτ R hsupp k hagree
              (hrely _ hy) hp pl.tile).mp enabled
            have hpl : pl = ({position := R.pos k, tile := R.tile k} : U.Placement) := by
              exact System.Placement.ext hforced.1 hforced.2
            have hagree' : ∀ q ∈ W,
                (U.attachState before pl.position pl.tile enabled).1 q =
                  (R.state k.succ).1 q := by
              intro q hq
              rw [U.attachState_val, R.next_raw]
              rw [hforced.1, hforced.2]
              by_cases heq : q = R.pos k
              · subst q
                rw [Configuration.place_same, Configuration.place_same]
              · rw [Configuration.place_of_ne _ _ heq,
                  Configuration.place_of_ne _ _ heq]
                exact hagree q hq
            obtain ⟨j, hj, ha⟩ := ih hnext k.succ hagree'
            have htake : R.placements.take (k.val + 1) =
                R.placements.take k.val ++ [pl] := by
              rw [List.take_add_one]
              congr 1
              rw [List.getElem?_eq_getElem (by simp [WindowRun.placements])]
              simp [WindowRun.placements, hpl]
            refine ⟨j, ?_, ha⟩
            simpa [windowProjection, hp, htake, List.append_assoc] using hj
      · have hagree' : ∀ q ∈ W,
            (U.attachState before pl.position pl.tile enabled).1 q = (R.state i).1 q := by
          intro q hq
          rw [U.attachState_val, Configuration.place_of_ne _ _
            (show q ≠ pl.position from fun h => hp (h ▸ hq))]
          exact hagree q hq
        obtain ⟨j, hj, ha⟩ := ih hnext i hagree'
        exact ⟨j, by simpa [windowProjection, hp] using hj, ha⟩

/-- Every actual joint PlacementRun projects to an exact prefix of the window
schedule. The index also identifies its final window content; this does not
assert that the joint run reaches the last phase. -/
theorem windowRun_projection_prefix (hτ : U.temperature = 1)
    {W : Set (Position d)} (R : WindowRun U W N)
    (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ x : U.State} (h₀ : ∀ q ∈ W, x₀.1 q = (R.state 0).1 q)
    (hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U W y.1)
    {l : List U.Placement} (run : U.PlacementRun x₀ l x) :
    ∃ i : Fin (N + 1), windowProjection W l = R.placements.take i.val ∧
      ∀ q ∈ W, x.1 q = (R.state i).1 q := by
  simpa using projection_from hτ R hsupp hquiet hrely run
    Relation.ReflTransGen.refl 0 h₀

/-- Finite production has an actual placement witness with the prefix property. -/
theorem windowRun_projection_prefix_of_finiteProduces (hτ : U.temperature = 1)
    {W : Set (Position d)} (R : WindowRun U W N)
    (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ x : U.State} (h₀ : ∀ q ∈ W, x₀.1 q = (R.state 0).1 q)
    (hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U W y.1)
    (hx : U.FiniteProduces x₀ x) :
    ∃ l, U.PlacementRun x₀ l x ∧ ∃ i : Fin (N + 1),
      windowProjection W l = R.placements.take i.val ∧
      ∀ q ∈ W, x.1 q = (R.state i).1 q := by
  obtain ⟨l, hl⟩ := System.PlacementRun.exists_of_finiteProduces U hx
  exact ⟨l, hl, windowRun_projection_prefix hτ R hsupp hquiet h₀ hrely hl⟩

/-- Completion requires N actual window placements. Under that additional
hypothesis, the window content is the final isolated state. -/
theorem windowRun_projection_complete (hτ : U.temperature = 1)
    {W : Set (Position d)} (R : WindowRun U W N)
    (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ x : U.State} (h₀ : ∀ q ∈ W, x₀.1 q = (R.state 0).1 q)
    (hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U W y.1)
    {l : List U.Placement} (run : U.PlacementRun x₀ l x)
    (hlen : (windowProjection W l).length = N) :
    windowProjection W l = R.placements ∧
      ∀ q ∈ W, x.1 q = (R.state (Fin.last N)).1 q := by
  obtain ⟨i, hi, ha⟩ := windowRun_projection_prefix hτ R hsupp hquiet h₀ hrely run
  have hlength := congrArg List.length hi
  simp only [hlen, List.length_take, WindowRun.placements, List.length_ofFn] at hlength
  have hiv : i.val = N := by have := i.isLt; omega
  have hilast : i = Fin.last N := Fin.ext hiv
  refine ⟨?_, hilast ▸ ha⟩
  rw [hi, hiv]
  exact List.take_of_length_le (by simp [WindowRun.placements])

end Tile.Section4.Round3.CrossBlock

namespace Tile.ATAM.ForcedPrefix

open Tile.Section4.Round3.CrossBlock
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {U : System d Label} {N : ℕ} {ι : Type*} {blk : ι → Block d Label}

/-- CrossBlock's block-family theorem with the endpoint frontier supplied by a
pass theorem. An exit outside the view supplies the required endpoint silence. -/
theorem regional_blocks (P : ForcedPrefix U N) (hτ : U.temperature = 1)
    (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk) (B : ι)
    (hsupp : ∀ i q, q ∉ (blk B).view → (P.state i).1 q = none)
    (hin : ∀ s ∈ (blk B).input, (P.state 0).1 s ≠ none)
    (fr : EnabledFrontier U (P.state (Fin.last N)))
    {e : Position d × TileType d (GluePort Label)}
    (hfr : fr.moves = {e}) (hout : e.1 ∉ (blk B).view)
    {x₀ : U.State} (hJ₀ : JointInv blk x₀.1)
    (h₀ : ∀ q ∈ (blk B).view, x₀.1 q = (P.state 0).1 q) :
    ∀ x, U.FiniteProduces x₀ x → JointInv blk x.1 ∧ ∃ i : Fin (N + 1),
      (∀ q ∈ (blk B).view, x.1 q = (P.state i).1 q) ∧
      ∀ j : Fin N, i = j.castSucc → ∀ p ∈ (blk B).view, ∀ t,
        U.CanAttach x p t ↔ (p = P.pos j ∧ t = P.tile j) :=
  forcedPrefix_blocks hτ hsound hfam B P hsupp hin
    (hquiet_of_singleton_exit fr hfr hout) hJ₀ h₀

end Tile.ATAM.ForcedPrefix

namespace Tile.Section4.Round3.PassDriver.Driver

open Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3.PassDriverDeclared
variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

/-- The same positional obligations as PassCut, with a frontier assertion only
inside W. Moves elsewhere are left unrestricted. -/
def regionalCut (S : System d Label) (W : Set (Position d))
    (s : D.State) (b : Bool) (w : List Bool) : Cut S :=
  ⟨⟨D.cutOccupied s b w, D.cutVacant s b w⟩,
    ⟨W, {translateMove (D.origin w.length) (D.first s b)}⟩, fun _ => True⟩

/-- Materialization preserves all four positional PassCut requirements and
replaces exactly its global frontier clause with the scoped singleton claim. -/
theorem regional_cut_holds_iff (S : System d Label) (W : Set (Position d))
    (s : D.State) (b : Bool) (w : List Bool) (st : S.State) :
    (D.regionalCut S W s b w).Holds st ↔
      (∀ t ∈ D.stations s (b :: w), ∀ p ∈ D.carried t.1 t.2.1 t.2.2.isEmpty,
        ¬ Configuration.Vacant st.1 (Position.translate (D.origin t.2.2.length) p)) ∧
      (∀ p ∈ D.parent s b w.isEmpty,
        ¬ Configuration.Vacant st.1 (Position.translate (D.origin w.length) p)) ∧
      (∀ t ∈ D.stations s (b :: w), ∀ m ∈ D.placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant st.1 m.1) ∧
      Configuration.Vacant st.1 (D.finalExit s b w).1 ∧
      (∀ p ∈ W, ∀ t, S.CanAttach st p t ↔
        (p, t) ∈ ({translateMove (D.origin w.length) (D.first s b)} : Finset _)) := by
  constructor
  · rintro ⟨⟨hocc, hvac⟩, hfr, -⟩
    refine ⟨?_, ?_, ?_, ?_, hfr⟩
    · intro t ht p hp
      exact hocc _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hp⟩))
    · intro p hp
      exact hocc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · intro t ht m hm
      exact hvac _ (Finset.mem_union_left _
        (mem_listUnion.mpr ⟨t, ht, List.mem_toFinset.mpr (List.mem_map_of_mem hm)⟩))
    · exact hvac _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · rintro ⟨hcarried, hparent, hvacant, hfinal, hfr⟩
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, hfr, trivial⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcarried t ht q hq
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hparent q hq
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨t, ht, hp⟩ := mem_listUnion.mp hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact hvacant t ht m hm
      · rw [Finset.mem_singleton.mp hp]
        exact hfinal

/-- Concrete physical view: all scheduled writes, carried blockers, and parent
blockers. No arbitrary outside cells are added to this finite view. -/
def passView (S : System d Label) (s : D.State) (b : Bool) (w : List Bool) :
    Set (Position d) := ↑(D.passCells S s b w ∪ D.cutOccupied s b w)

/-- Initial support in the concrete view propagates to every prefix phase
because every scheduled placement is already in the view. -/
theorem support_passView (S : System d Label) (s : D.State) (b : Bool) (w : List Bool)
    {N : ℕ} (P : ForcedPrefix S N)
    (hsched : List.ofFn (fun i : Fin N =>
      ({position := P.pos i, tile := P.tile i} : S.Placement)) =
        D.passSchedule S s (b :: w))
    (hstart : ∀ q, q ∉ D.passView S s b w → (P.state 0).1 q = none) :
    ∀ i q, q ∉ D.passView S s b w → (P.state i).1 q = none := by
  intro i q hq
  apply P.vacant_of_no_prior_hit i q (hstart q hq)
  intro j _ heq
  apply hq
  apply Finset.mem_union_left
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨⟨P.pos j, P.tile j⟩, ?_, heq.symm⟩
  rw [← hsched, List.mem_ofFn]
  exact ⟨j, rfl⟩

/-- A legal endpoint exit is outside the concrete pass view: every cell of the
view is occupied at the endpoint, by persistence or a scheduled write. -/
theorem exit_outside_passView (S : System d Label) (s : D.State) (b : Bool) (w : List Bool)
    {N : ℕ} (P : ForcedPrefix S N)
    (hsched : List.ofFn (fun i : Fin N =>
      ({position := P.pos i, tile := P.tile i} : S.Placement)) =
        D.passSchedule S s (b :: w))
    (hcut : D.PassCut S (P.state 0) s b w)
    {e : Position d × TileType d (GluePort Label)}
    (he : S.CanAttach (P.state (Fin.last N)) e.1 e.2) :
    e.1 ∉ D.passView S s b w := by
  intro hm
  rcases Finset.mem_union.mp hm with hw | ho
  · obtain ⟨pl, hpl, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have hv := P.endpoint_occupied_of_mem _ hsched pl hpl
    exact hv (heq.symm ▸ he.2.1)
  · exact P.endpoint_occupied_of_initial _
      (((D.cut_holds_iff S s b w (P.state 0)).mpr hcut).1.1 _ ho) he.2.1

end Tile.Section4.Round3.PassDriver.Driver

namespace Tile.Section4.Round3.PassDriverProbe

open Tile.Section4.Round3.CrossBlock Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.ProbeWord Tile.Checker.TreeStock

/-- A pinned-stock probe pass obeys the regional block safety contract on the
finite view of its scheduled cells and required occupied cells.

The isolated initial support bound is explicit: PassCut specifies occupancy
and vacancy on selected cells, not absence everywhere else. JointInv describes
the joint assembly and cannot constrain isolated tiles outside the shared view.
Sound/Compatible/JointInv certificates for concrete U4 blocks and any required
stock transport remain separate obligations; no whole-U4 completion is claimed.
The input cells must be among the carried/parent blockers so entry occupancy
can be derived from PassCut. All later support bounds and exit exclusion below
are derived, rather than caller-supplied phase invariants. -/
theorem probe_pass_regional (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (w : List Bool) (s : PState) (b : Bool) (st : S.State)
    (hlive : (pHead p (prun s (b :: w)).2).isSome = true)
    (hcut : (probeDriver p).PassCut S st s b w)
    {ι : Type*} {blk : ι → Block 3 Label} (B : ι)
    (hsound : ∀ c, (blk c).Sound S) (hfam : Compatible blk)
    (hview : (blk B).view = (probeDriver p).passView S s b w)
    (hinput : (blk B).input ⊆ ↑((probeDriver p).cutOccupied s b w))
    (hstart : ∀ q, q ∉ (probeDriver p).passView S s b w → st.1 q = none)
    {x₀ : S.State} (hJ₀ : JointInv blk x₀.1)
    (h₀ : ∀ q ∈ (blk B).view, x₀.1 q = st.1 q) :
    ∃ (N : ℕ) (P : ForcedPrefix S N),
      P.state 0 = st ∧
      List.ofFn (fun i : Fin N =>
        ({position := P.pos i, tile := P.tile i} : S.Placement)) =
          (probeDriver p).passSchedule S s (b :: w) ∧
      (∀ i q, q ∉ (blk B).view → (P.state i).1 q = none) ∧
      pos 31 2 0 ∉ (blk B).view ∧
      ∀ x, S.FiniteProduces x₀ x → JointInv blk x.1 ∧ ∃ i : Fin (N + 1),
        (∀ q ∈ (blk B).view, x.1 q = (P.state i).1 q) ∧
        ∀ j : Fin N, i = j.castSucc → ∀ q ∈ (blk B).view, ∀ t,
          S.CanAttach x q t ↔ (q = P.pos j ∧ t = P.tile j) := by
  obtain ⟨N, P, hP0, hsched, fr, hfr⟩ :=
    probe_pass_forced S hstock hphysics hτ p w s b st hlive hcut
  have hcut' : (probeDriver p).PassCut S (P.state 0) s b w := hP0.symm ▸ hcut
  have hsupp : ∀ i q, q ∉ (blk B).view → (P.state i).1 q = none := by
    rw [hview]
    apply (probeDriver p).support_passView S s b w P hsched
    simpa only [hP0] using hstart
  have hexit : S.CanAttach (P.state (Fin.last N))
      (pos 31 2 0) (headTile p (prun s (b :: w)).2) := by
    apply (fr.exact _ _).mp
    rw [hfr]
    exact Finset.mem_singleton_self _
  have hout : pos 31 2 0 ∉ (blk B).view := by
    rw [hview]
    exact (probeDriver p).exit_outside_passView S s b w P hsched hcut'
      (e := (pos 31 2 0, headTile p (prun s (b :: w)).2)) hexit
  have hin : ∀ q ∈ (blk B).input, (P.state 0).1 q ≠ none := by
    intro q hq
    exact (((probeDriver p).cut_holds_iff S s b w (P.state 0)).mpr hcut').1.1 q (hinput hq)
  refine ⟨N, P, hP0, hsched, hsupp, hout, ?_⟩
  exact P.regional_blocks hτ hsound hfam B hsupp hin fr hfr hout hJ₀
    (by simpa only [hP0] using h₀)

end Tile.Section4.Round3.PassDriverProbe

#print axioms Tile.Section4.Round3.CrossBlock.hquiet_of_singleton_exit
#print axioms Tile.ATAM.ForcedPrefix.regional_blocks
#print axioms Tile.Section4.Round3.CrossBlock.windowRun_projection_prefix
#print axioms Tile.Section4.Round3.CrossBlock.windowRun_projection_prefix_of_finiteProduces
#print axioms Tile.Section4.Round3.CrossBlock.windowRun_projection_complete
#print axioms Tile.Section4.Round3.PassDriver.Driver.regional_cut_holds_iff
#print axioms Tile.Section4.Round3.PassDriver.Driver.support_passView
#print axioms Tile.Section4.Round3.PassDriver.Driver.exit_outside_passView
#print axioms Tile.Section4.Round3.PassDriverProbe.probe_pass_regional
