/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowFrame
public import Tile.ATAM.TranslateFrontier

@[expose] public section


/-!
# Translation of probe cuts and forced resets

The legal-state and local attachment predicates depend on the inventory,
glue law and temperature, which lattice translation preserves. Consequently
an arbitrary-state forced prefix can be translated inside the same system.
This does not assert translation invariance of production from its seed.
Reset cuts are expressed in coordinates relative to the row offset.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.ATAM.TranslationDynamics
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeWord Tile.Section4.Round3.ProbeRowFrame

/-- Translate a legal assembly inside the same inventory and glue system.
No claim about reachability from the original seed is part of this operation. -/
def shiftState (S : System 3 Label) (v : Position 3) (st : S.State) : S.State :=
  translateState v S st

/-- Moving a legal assembly and then reversing the move returns the state. -/
@[simp] theorem shiftState_neg (S : System 3 Label) (v : Position 3) (st : S.State) :
    shiftState S (-v) (shiftState S v st) = st := by
  apply Subtype.ext
  simp [shiftState, translateState]

/-- Vacancy is preserved and reflected at translated positions. -/
theorem vacant_shift_iff (S : System 3 Label) (v : Position 3) (st : S.State)
    (q : Position 3) :
    Configuration.Vacant (shiftState S v st).1 (Position.translate v q) ↔
      Configuration.Vacant st.1 q :=
  vacant_translate_iff v st.1 q

/-- Vacancy in row-relative coordinates is vacancy at the absolute position. -/
theorem vacant_unshift_iff (S : System 3 Label) (v : Position 3) (st : S.State)
    (q : Position 3) :
    Configuration.Vacant (shiftState S (-v) st).1 q ↔
      Configuration.Vacant st.1 (Position.translate v q) := by
  simpa using vacant_shift_iff S (-v) st (Position.translate v q)

/-- Move a globally forced prefix inside the fixed physical system. Its
starting state moves as well; this is a local coordinate operation. -/
def shiftPrefix {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) : ForcedPrefix S N where
  state := (F.translate v).state
  pos := (F.translate v).pos
  tile := (F.translate v).tile
  legal := (F.translate v).legal
  next := (F.translate v).next
  unique := (F.translate v).unique

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Exact frontiers translate within the same physical system. -/
def shiftFrontier {S : System 3 Label} {st : S.State} (v : Position 3)
    (fr : EnabledFrontier S st) : EnabledFrontier S (shiftState S v st) where
  moves := (fr.translate v).moves
  exact := (fr.translate v).exact

/-- A singleton launch remains the same tile at the translated position. -/
theorem shiftFrontier_singleton {S : System 3 Label} {st : S.State} (v : Position 3)
    (fr : EnabledFrontier S st) (move : PhysicalMove 3 Label)
    (h : fr.moves = {move}) :
    (shiftFrontier v fr).moves = {translateMove v move} := by
  exact fr.translate_moves_singleton v move.1 move.2 h

/-- Translate one scheduled placement without changing its physical tile. -/
def shiftPlacement (S : System 3 Label) (v : Position 3) (pl : S.Placement) : S.Placement :=
  { position := Position.translate v pl.position, tile := pl.tile }

/-- The placements of a translated forced prefix are the translated schedule. -/
theorem shiftPrefix_placements {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) :
    List.ofFn (fun i : Fin N =>
      ({ position := (shiftPrefix v F).pos i, tile := (shiftPrefix v F).tile i } : S.Placement)) =
      (List.ofFn (fun i : Fin N =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement))).map (shiftPlacement S v) := by
  rw [List.map_ofFn]
  rfl

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Driver.stations_cons, Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- Membership transport with the station element type fixed explicitly.
This avoids simplifying the dependent `Driver.State` projection. -/
theorem mem_offset_stations_iff (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool) :
    t ∈ (D.offset v).stations s w ↔ t ∈ D.stations s w := by
  exact Iff.of_eq (congrArg (fun xs : List (D.State × Bool × List Bool) => t ∈ xs)
    (offset_stations D v s w))

/-- A pass handoff translates together with its templates. -/
theorem offset_finalExit (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).finalExit s b w = translateMove v (D.finalExit s b w) := by
  unfold Driver.finalExit
  rw [offset_lastStation]
  rfl

/-- A pass cut moves with the state, including its complete singleton frontier.
This transports all five cut clauses rather than just the launch position. -/
theorem passCut_shift (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (st : S.State) (s : D.State) (b : Bool) (w : List Bool)
    (hcut : D.PassCut S st s b w) :
    (D.offset v).PassCut S (shiftState S v st) s b w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht q hq
    have ht' : t ∈ D.stations s (b :: w) :=
      (mem_offset_stations_iff D v s (b :: w) t).mp ht
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    rw [Driver.offset_origin, PassDriver.translate_comm]
    exact fun hv => hcut.carried t ht' q0 hq0 ((vacant_shift_iff S v st _).mp hv)
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    rw [Driver.offset_origin, PassDriver.translate_comm]
    exact fun hv => hcut.parent q0 hq0 ((vacant_shift_iff S v st _).mp hv)
  · intro t ht move hmove
    have ht' : t ∈ D.stations s (b :: w) :=
      (mem_offset_stations_iff D v s (b :: w) t).mp ht
    set_option backward.isDefEq.respectTransparency false in
      rw [Driver.offset_placed] at hmove
    obtain ⟨move0, hmove0, rfl⟩ := List.mem_map.mp hmove
    exact (vacant_shift_iff S v st _).mpr (hcut.vacant t ht' move0 hmove0)
  · rw [offset_finalExit]
    exact (vacant_shift_iff S v st _).mpr hcut.finalVacant
  · obtain ⟨fr, hfr⟩ := hcut.frontier
    refine ⟨shiftFrontier v fr, ?_⟩
    rw [shiftFrontier_singleton v fr _ hfr, Driver.offset_origin]
    change {translateMove v (translateMove (D.origin w.length) (D.first s b))} =
      {translateMove (D.origin w.length) (translateMove v (D.first s b))}
    rw [PassDriver.translateMove_comm]

/-- Pull an absolute offset cut into the unshifted driver's coordinates. -/
theorem passCut_unshift (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (st : S.State) (s : D.State) (b : Bool) (w : List Bool)
    (hcut : (D.offset v).PassCut S st s b w) :
    D.PassCut S (shiftState S (-v) st) s b w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht q hq hv
    have ht' : t ∈ (D.offset v).stations s (b :: w) :=
      (mem_offset_stations_iff D v s (b :: w) t).mpr ht
    have h := hcut.carried t ht' (Position.translate v q)
      (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    rw [Driver.offset_origin, PassDriver.translate_comm] at h
    exact h ((vacant_unshift_iff S v st _).mp hv)
  · intro q hq hv
    have h := hcut.parent (Position.translate v q)
      (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    rw [Driver.offset_origin, PassDriver.translate_comm] at h
    exact h ((vacant_unshift_iff S v st _).mp hv)
  · intro t ht move hmove
    have ht' : t ∈ (D.offset v).stations s (b :: w) :=
      (mem_offset_stations_iff D v s (b :: w) t).mpr ht
    have hmove' : translateMove v move ∈ (D.offset v).placed t.1 t.2.1 t.2.2.length := by
      rw [Driver.offset_placed]
      exact List.mem_map.mpr ⟨move, hmove, rfl⟩
    exact (vacant_unshift_iff S v st _).mpr (hcut.vacant t ht' _ hmove')
  · apply (vacant_unshift_iff S v st _).mpr
    have h := hcut.finalVacant
    rw [offset_finalExit] at h
    exact h
  · obtain ⟨fr, hfr⟩ := hcut.frontier
    refine ⟨shiftFrontier (-v) fr, ?_⟩
    rw [shiftFrontier_singleton (-v) fr _ hfr, Driver.offset_origin]
    change {translateMove (-v) (translateMove (D.origin w.length)
      (translateMove v (D.first s b)))} = _
    rw [PassDriver.translateMove_comm (D.origin w.length) v]
    simp [translateMove]

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Driver.stationSchedule, Driver.offset_placed, List.map_map]
        rfl

/-- Two template offsets compose by adding their lattice displacements. -/
theorem offset_offset (D : Driver 3 Label) (u v : Position 3) :
    (D.offset u).offset v = D.offset (Position.translate v u) := by
  have hp (q : Position 3) : Position.translate v (Position.translate u q) =
      Position.translate (Position.translate v u) q :=
    Position.translate_translate v u q
  have hm (move : PhysicalMove 3 Label) : translateMove v (translateMove u move) =
      translateMove (Position.translate v u) move := by
    apply Prod.ext
    · exact hp move.1
    · rfl
  have hpFun : (fun q => Position.translate v (Position.translate u q)) =
      Position.translate (Position.translate v u) := funext hp
  have hmFun : (fun move : PhysicalMove 3 Label => translateMove v (translateMove u move)) =
      translateMove (Position.translate v u) := funext hm
  cases D
  simp only [Driver.offset, List.map_map, Finset.image_image, Function.comp_def,
    hpFun, hmFun, hp, hm]

/-- The local next-row driver at row `k`'s offset is exactly the absolute
driver of row `k + 1`; no separate origin equality is assumed. -/
theorem rowDriver_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowDriver n m ds (k + 1) =
      (ProbeRowChain.nextDriver (rowParity k)).offset (rowOffset n m ds k) := by
  unfold rowDriver ProbeRowChain.nextDriver
  rw [rowParity_succ, rowOffset_succ, offset_offset]

/-- Successive move translations compose pointwise, without transporting
the dependent type of a driver's automaton states. -/
theorem translateMove_comp_offset (u v : Position 3) (move : PhysicalMove 3 Label) :
    translateMove v (translateMove u move) =
      translateMove (Position.translate v u) move := by
  apply Prod.ext
  · exact Position.translate_translate v u move.1
  · rfl

/-- Two assembly translations compose by addition of their offsets. -/
theorem shiftState_comp (S : System 3 Label) (u v : Position 3) (st : S.State) :
    shiftState S u (shiftState S v st) = shiftState S (u + v) st := by
  apply Subtype.ext
  funext q
  change st.1 ((q - u) - v) = st.1 (q - (u + v))
  rw [sub_sub]

/-- Offset cuts are exactly the original cuts in the inverse-translated
state. This equivalence transports all five fields through existing cut lemmas. -/
theorem offset_PassCut_eq (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (st : S.State) (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).PassCut S st s b w =
      D.PassCut S (shiftState S (-v) st) s b w := by
  apply propext
  constructor
  · exact passCut_unshift D S v st s b w
  · intro h
    have h' := passCut_shift D S v (shiftState S (-v) st) s b w h
    have he : shiftState S v (shiftState S (-v) st) = st := by
      simpa using shiftState_neg S (-v) st
    rw [he] at h'
    exact h'

/-- Composition of offsets at the cut level, proved by translating states
instead of rewriting the dependent driver object. -/
theorem offset_offset_PassCut (D : Driver 3 Label) (S : System 3 Label)
    (u v : Position 3) (st : S.State) (s : D.State) (b : Bool) (w : List Bool) :
    ((D.offset u).offset v).PassCut S st s b w =
      (D.offset (Position.translate v u)).PassCut S st s b w := by
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_PassCut_eq, offset_PassCut_eq, offset_PassCut_eq, shiftState_comp]
    have he : (-u) + (-v) = -(Position.translate v u) := by
      funext i
      simp [Position.translate_apply, add_comm]
    rw [he]

/-- Adjacent-frame identity specialized to station lists over `PState`. -/
theorem rowDriver_succ_stations (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (w : List Bool) :
    (rowDriver n m ds (k + 1)).stations s w =
      ((ProbeRowChain.nextDriver (rowParity k)).offset (rowOffset n m ds k)).stations s w := by
  set_option backward.isDefEq.respectTransparency false in
    simp only [rowDriver, ProbeRowChain.nextDriver, offset_stations, rowParity_succ]

/-- Adjacent-frame identity specialized to placed templates over `PState`. -/
theorem rowDriver_succ_placed (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (j : ℕ) :
    (rowDriver n m ds (k + 1)).placed s b j =
      ((ProbeRowChain.nextDriver (rowParity k)).offset (rowOffset n m ds k)).placed s b j := by
  set_option backward.isDefEq.respectTransparency false in
    simp only [rowDriver, ProbeRowChain.nextDriver, rowParity_succ, rowOffset_succ,
      Driver.offset_placed, List.map_map, Function.comp_def, translateMove_comp_offset]

/-- Adjacent-frame identity specialized to complete cuts over `PState`. -/
theorem rowDriver_succ_PassCut (n m : ℕ) (ds : List Bool) (k : ℕ)
    (S : System 3 Label) (st : S.State) (s : PState) (b : Bool) (w : List Bool) :
    (rowDriver n m ds (k + 1)).PassCut S st s b w =
      ((ProbeRowChain.nextDriver (rowParity k)).offset (rowOffset n m ds k)).PassCut S st s b w := by
  set_option backward.isDefEq.respectTransparency false in
    simp only [rowDriver, ProbeRowChain.nextDriver, rowParity_succ, offset_offset_PassCut]
    exact congrArg
      (fun v => ((probeDriver (rowParity k).flip).offset v).PassCut S st s b w)
      (rowOffset_succ n m ds k)

/-- The reset's original cut, viewed in coordinates relative to `v`. This
retains every occupied, vacant and singleton-frontier obligation. -/
def ResetCutAt (S : System 3 Label) (st : S.State) (v : Position 3)
    (p : Parity) (r : ℕ) : Prop :=
  ResetCut S (shiftState S (-v) st) p r

/-- The reset's endpoint writes, viewed in coordinates relative to `v`. -/
def ResetWritesAt (S : System 3 Label) (st : S.State) (v : Position 3)
    (p : Parity) (r : ℕ) : Prop :=
  ResetWrites (shiftState S (-v) st).1 p r

/-- A reset at any row offset is forced in the original system. All cut
requirements remain explicit in `ResetCutAt`; the theorem only transports
the already checked reset through lattice translation. -/
theorem probe_reset_forced_offset (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (v : Position 3) (p : Parity) (r : ℕ) (st : S.State)
    (hcut : ResetCutAt S st v p r) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (resetSchedule S p r).map (shiftPlacement S v) ∧
      (∃ fr : EnabledFrontier S (F.state (Fin.last L)),
        fr.moves = {translateMove v (resetExit p r)}) ∧
      ResetWritesAt S (F.state (Fin.last L)) v p r := by
  obtain ⟨L, F, h0, hpl, ⟨fr, hfr⟩, hW⟩ :=
    probe_reset_forced S hstock hphysics hτ p r (shiftState S (-v) st) hcut
  refine ⟨L, shiftPrefix v F, ?_, ?_, ?_, ?_⟩
  · rw [shiftPrefix_state, h0]
    simpa using shiftState_neg S (-v) st
  · rw [shiftPrefix_placements, hpl]
  · exact ⟨shiftFrontier v fr, shiftFrontier_singleton v fr _ hfr⟩
  · change ResetWrites (shiftState S (-v) (shiftState S v (F.state (Fin.last L)))).1 p r
    rw [shiftState_neg]
    exact hW

/-- A continue row and its reset transport to any absolute lattice frame.
The endpoint has the full next-row cut. The caller still supplies the reset
and next-row vacancies, now stated at their absolute translated positions. -/
theorem probe_pass_chain_offset (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (v : Position 3) (p : Parity) (u : List Bool) (s : PState) (b : Bool) (st : S.State)
    (hdone : (prun s (b :: u)).2 = pDone false)
    (hcut : ((probeDriver p).offset v).PassCut S st s b u)
    (hguard : ¬ Configuration.Vacant st.1
      (Position.translate v (Position.translate ((probeDriver p).origin u.length) (pos (-1) 8 4))))
    (hvac : ∀ pl ∈ resetSchedule S p u.length,
      Configuration.Vacant st.1 (Position.translate v pl.position))
    (hexit : Configuration.Vacant st.1 (Position.translate v (resetExit p u.length).1))
    (hnext : ∀ t ∈ (ProbeRowChain.nextDriver p).stations pInitial (prun s (b :: u)).1,
      ∀ move ∈ (ProbeRowChain.nextDriver p).placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant st.1 (Position.translate v move.1))
    (hfinal : Configuration.Vacant st.1 (Position.translate v (pos 31 19 0))) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        ((probeDriver p).offset v).passSchedule S s (b :: u) ++
          (resetSchedule S p u.length).map (shiftPlacement S v) ∧
      ((ProbeRowChain.nextDriver p).offset v).PassCut S (F.state (Fin.last L))
        pInitial (pdelta s b).1 (prun (pdelta s b).2 u).1 := by
  have hcut0 := passCut_unshift (probeDriver p) S v st s b u hcut
  have hguard0 : ¬ Configuration.Vacant (shiftState S (-v) st).1
      (Position.translate ((probeDriver p).origin u.length) (pos (-1) 8 4)) :=
    fun hv => hguard ((vacant_unshift_iff S v st _).mp hv)
  have hvac0 : ∀ pl ∈ resetSchedule S p u.length,
      Configuration.Vacant (shiftState S (-v) st).1 pl.position :=
    fun pl hpl => (vacant_unshift_iff S v st _).mpr (hvac pl hpl)
  have hexit0 := (vacant_unshift_iff S v st _).mpr hexit
  have hnext0 : ∀ t ∈ (ProbeRowChain.nextDriver p).stations pInitial (prun s (b :: u)).1,
      ∀ move ∈ (ProbeRowChain.nextDriver p).placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant (shiftState S (-v) st).1 move.1 :=
    fun t ht move hm => (vacant_unshift_iff S v st _).mpr (hnext t ht move hm)
  have hfinal0 := (vacant_unshift_iff S v st _).mpr hfinal
  obtain ⟨L, F, h0, hpl, hnextCut⟩ := ProbeRowChain.probe_pass_chain S hstock hphysics hτ
    p u s b (shiftState S (-v) st) hdone hcut0 hguard0 hvac0 hexit0 hnext0 hfinal0
  refine ⟨L, shiftPrefix v F, ?_, ?_, ?_⟩
  · rw [shiftPrefix_state, h0]
    simpa using shiftState_neg S (-v) st
  · set_option backward.isDefEq.respectTransparency false in
      rw [shiftPrefix_placements, hpl, List.map_append, ← offset_passSchedule]
  · exact passCut_shift (ProbeRowChain.nextDriver p) S v (F.state (Fin.last L))
      pInitial (pdelta s b).1 (prun (pdelta s b).2 u).1 hnextCut

/-- The generation step in the absolute row frames. Every geometric premise
is stated at the actual absolute position; history-dependent vacancy remains
the caller's obligation. This conditional step itself needs no width coupling,
which is required separately when the chain is used to supply its first cut. -/
theorem probe_row_chain_offset (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (ds : List Bool) (hds : ds ≠ []) (k : ℕ) (hk : k < val ds)
    (st : S.State)
    (hcut : (rowDriver n m ds k).PassCut S st pInitial true (probeTail ds k))
    (hguard : ¬ Configuration.Vacant st.1 (Position.translate (rowOffset n m ds k)
      (Position.translate ((probeDriver (rowParity k)).origin (probeTail ds k).length)
        (pos (-1) 8 4))))
    (hvac : ∀ pl ∈ resetSchedule S (rowParity k) (probeTail ds k).length,
      Configuration.Vacant st.1 (Position.translate (rowOffset n m ds k) pl.position))
    (hexit : Configuration.Vacant st.1 (Position.translate (rowOffset n m ds k)
      (resetExit (rowParity k) (probeTail ds k).length).1))
    (hnext : ∀ t ∈ (rowDriver n m ds (k + 1)).stations pInitial (probeWord (rowWord ds (k + 1))),
      ∀ move ∈ (rowDriver n m ds (k + 1)).placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant st.1 move.1)
    (hfinal : Configuration.Vacant st.1
      (Position.translate (rowOffset n m ds k) (pos 31 19 0))) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (rowDriver n m ds k).passSchedule S pInitial (probeWord (rowWord ds k)) ++
          (resetSchedule S (rowParity k) (probeTail ds k).length).map
            (shiftPlacement S (rowOffset n m ds k)) ∧
      (rowDriver n m ds (k + 1)).PassCut S (F.state (Fin.last L))
        pInitial true (probeTail ds (k + 1)) := by
  have hword := probeWord_eq_cons_tail ds k
  have hword' := probeWord_eq_cons_tail ds (k + 1)
  have hdone := ProbeRowReset.probe_row_done ds hds k hk
  have hw := (probe_rows ds hds k (le_of_lt hk)).1
  have hnext' : ∀ t ∈ (ProbeRowChain.nextDriver (rowParity k)).stations pInitial
      (probeWord (rowWord ds (k + 1))),
      ∀ move ∈ (ProbeRowChain.nextDriver (rowParity k)).placed t.1 t.2.1 t.2.2.length,
        Configuration.Vacant st.1 (Position.translate (rowOffset n m ds k) move.1) := by
    intro t ht move hm
    have ht' : t ∈ (rowDriver n m ds (k + 1)).stations pInitial
        (probeWord (rowWord ds (k + 1))) := by
      rw [rowDriver_succ_stations]
      exact (mem_offset_stations_iff (ProbeRowChain.nextDriver (rowParity k))
        (rowOffset n m ds k) pInitial _ t).mpr ht
    apply hnext t ht' (translateMove (rowOffset n m ds k) move)
    set_option backward.isDefEq.respectTransparency false in
      rw [rowDriver_succ_placed, Driver.offset_placed]
    exact List.mem_map.mpr ⟨move, hm, rfl⟩
  rw [hword] at hdone hw
  rw [← hw] at hnext'
  have h := probe_pass_chain_offset S hstock hphysics hτ (rowOffset n m ds k)
    (rowParity k) (probeTail ds k) pInitial true st hdone hcut hguard hvac hexit hnext' hfinal
  have hcons : (pdelta pInitial true).1 :: (prun (pdelta pInitial true).2
      (probeTail ds k)).1 = true :: probeTail ds (k + 1) := by
    rw [← hword']
    exact hw
  obtain ⟨h1, h2⟩ := List.cons.inj hcons
  rw [h1, h2, ← hword] at h
  obtain ⟨L, F, h0, hpl, hcutNext⟩ := h
  refine ⟨L, F, h0, hpl, ?_⟩
  rw [rowDriver_succ_PassCut]
  exact hcutNext

end Tile.Section4.Round3.ProbeRowTransport

#print axioms Tile.Section4.Round3.ProbeRowTransport.probe_reset_forced_offset
#print axioms Tile.Section4.Round3.ProbeRowTransport.probe_pass_chain_offset
#print axioms Tile.Section4.Round3.ProbeRowTransport.rowDriver_succ
#print axioms Tile.Section4.Round3.ProbeRowTransport.probe_row_chain_offset
