/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FupFanJForm
public import Tile.Section4.Round3.PassDriverFupFanTables
public import Tile.Section4.Round3.PassDriverFupStage

@[expose] public section


/-!
# Checked FAN pieces in a joint system, and the whole FAN pass (BOARD §0a)

`R5FupFanJForm` ported the FAN station row to a joint system `U` under the
FAN receiver law `FanLaw f U X` and stopped at the release route: past the
stations, `PassDriverFanPass.fan_pass_main` is composed by hand from
`PassDriverFan.checked_piece_forced` (kernel-checked integer routes),
`pending_piece` (a checked route beside pending gates) and `fork_step` (a
checked fork with declared outputs), ending in the three-gate frontier
`endGates`.  This file supplies the missing engine pieces and the composition.

## Engine (any system, any labels)

* `LF U V st M`: inside the window `V`, the attachments at `st` are exactly
  the moves of `M` (`M` may list moves outside `V`; they are not tested).
  This is the regional form of `EnabledFrontier.moves = M`.
* `LF.advance`: the regional form of `EnabledFrontier.advance`.
* `route_pendingR`, `step_pendingR`: the regional forms of
  `PendingRoute.route_pending` / `step_pending` — the run is a window run in
  `W`, the frontier is carried exactly on a larger window `V ⊇ W`, and the
  pending moves `P` sit in `V \ W`.  With `P = ∅` and `W = V` the first is
  `route_regional_handoff` with a `Finset` frontier.

## FAN pieces in `U`

* `checked_piece_forcedJ`: **the J-form of `checked_piece_forced`** — a
  kernel-checked FAN route, translated by `v` and renamed by `f`, is a global
  forced prefix of `U` from a global singleton frontier of `U`
  (`routeOK_transportX`, then `route_forcedPrefix_handoff` in `U`).
* `checked_piece_pendingJ`: the same route as a window run of `U` beside
  pending moves, frontier carried on `V` (the form the composition uses: in a
  joint system a global singleton frontier is not available, so the pass
  runs under the regional law, as `TravelTdnJ.tdnj_pass_regional` does).
* `newMoves_fanJ`, `fork_stepJ`: a checked fork (`outsCheck`) creates in `U`
  exactly its renamed, translated outputs; placing it is a one-step window run.

## The FAN pass in `U`

* `FanXSafe`, `FanCutJ`: the exception-face safety of every FAN piece, and
  the J-form of `FanCut` (station regional cut on `V`, the same positional
  clauses).
* `fan_pass_mainJ`: **the whole FAN pass in `U`**: one window run in `W`
  placing exactly the renamed `fanSched`, at whose end the attachments inside
  `V` are exactly the three renamed gates (combined, as in `fan_pass_main`,
  from three single-exit facts by `Finset` extensionality), the gate and
  launcher cells vacant and the three forks placed.

## The FUP stage and its handoff to FAN in `U` (namespace `Fup`)

* `Fup.fup_piece_regionalJ`: a kernel-checked FUP route (`rawRouteCheck`)
  in `U`, regionally (every FUP piece is a forced singleton route: no fork,
  no pending move).
* `Fup.fup_pass_to_headJ`, `Fup.fup_pass_handoffJ`, `Fup.fup_seamJ`,
  `Fup.fup_seamsJ`, `Fup.fup_fan_handoffJ`: the J-forms of
  `fup_pass_to_head`, `fup_pass_handoff`, `fup_seam`, `fup_seams`,
  `fup_fan_handoff`, with `FullCutJ`, `VacJ`, `StageEntryJ` the J-forms of
  `FullCut`, `Vac`, `StageEntry` (the positional clauses unchanged, the
  station cut regional on `W`).
* `Fup.fup_stage_to_fanJ`: **the whole FUP stage in `U`, handing off to
  FAN**: from `StageEntryJ`, one window run placing the nine renamed passes,
  ending with FAN's renamed launch the only attachment inside `W` and its
  parent placed — the `station` frontier clause of the FAN station cut
  (`FanCutJ.station`) at FAN's first frame.

## Non-vacuity of the laws

`fanLaw_ref`, `fupLaw_ref`: each reference system obeys its own law with
`f = id` and no exception faces, and `fanXSafe_bot`, `Fup.fupXSafe_bot` make
the safety hypotheses vacuous there; so the hypotheses on `U` are satisfiable,
and in the joint system they are exactly the face-fibre statements a family
supplies (as for `TravelTdnJ.Cert`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5CheckedPieceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.TravelTdnTransport
open Tile.Section4.U4.TravelTdnJ (plMap passSchedule_mapTiles finalExit_mapTiles
  mapTiles_lastStation RRunJ mapTiles_regionalCut_of mapTiles_stations
  placed_mapTiles)

/-! ## The regional frontier engine -/

section General

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- **A regional frontier**: inside the window `V`, the attachments at `st`
are exactly the moves of `M`.  The regional form of
`EnabledFrontier.moves = M`; moves of `M` outside `V` are not tested. -/
def LF (U : System 3 L') (V : Set (Position 3)) (st : U.State)
    (M : Finset (Position 3 × TileType 3 (GluePort L'))) : Prop :=
  ∀ q ∈ V, ∀ t, U.CanAttach st q t ↔ (q, t) ∈ M

/-- **The regional frontier advances** as the global one does
(`EnabledFrontier.advance`): the placed cell leaves, the new moves of the
placement join. -/
theorem LF.advance (hτ : U.temperature = 1) {V : Set (Position 3)} {st : U.State}
    {M : Finset (Position 3 × TileType 3 (GluePort L'))} (h : LF U V st M)
    (cur : Position 3 × TileType 3 (GluePort L')) (hen : U.CanAttach st cur.1 cur.2) :
    LF U V (U.attachState st cur.1 cur.2 hen)
      ((M.filter fun m => m.1 ≠ cur.1) ∪ newMoves U st.1 cur.1 cur.2) := by
  intro q hq t
  rw [canAttach_attachState_iff U hτ st hen q t, Finset.mem_union, Finset.mem_filter, h q hq t,
    mem_newMoves]
  constructor
  · rintro ⟨hne, hold | hgain⟩
    · exact Or.inl ⟨hold, hne⟩
    · exact Or.inr hgain
  · rintro (⟨hold, hne⟩ | hgain)
    · exact ⟨hne, Or.inl hold⟩
    · refine ⟨?_, Or.inr hgain⟩
      intro hqc
      obtain ⟨e, he, -⟩ := hgain.2.2
      rw [hqc] at he
      exact nbr_ne_self cur.1 e he

/-- A singleton regional frontier in the `Finset` form is the pointwise form. -/
theorem LF_singleton_iff {V : Set (Position 3)} {st : U.State}
    (m : Position 3 × TileType 3 (GluePort L')) :
    LF U V st {m} ↔ ∀ q ∈ V, ∀ t, U.CanAttach st q t ↔ (q = m.1 ∧ t = m.2) := by
  unfold LF
  constructor
  · intro h q hq t
    rw [h q hq t, Finset.mem_singleton, Prod.ext_iff]
  · intro h q hq t
    rw [h q hq t, Finset.mem_singleton, Prod.ext_iff]

/-- A frontier inside `V` restricts to any smaller window. -/
theorem LF.mono {V V' : Set (Position 3)} {st : U.State}
    {M : Finset (Position 3 × TileType 3 (GluePort L'))} (h : LF U V st M) (hV : V' ⊆ V) :
    LF U V' st M := fun q hq t => h q (hV hq) t

/-- A window run in `V` is a window run in any `W ⊆ V` (uniqueness only
weakens). -/
def WindowRun.restrict {V W : Set (Position 3)} {N : ℕ} (hWV : W ⊆ V)
    (R : WindowRun U V N) : WindowRun U W N where
  state := R.state
  pos := R.pos
  tile := R.tile
  legal := R.legal
  next_raw := R.next_raw
  unique j q hq t := R.unique j q (hWV hq) t

/-- A window run in `V ⊇ W` whose placements all lie in `W` is an `RRunJ` in `W`. -/
theorem RRunJ.of_run {V W : Set (Position 3)} (hWV : W ⊆ V) {N : ℕ} (R : WindowRun U V N)
    {st : U.State} {P : List U.Placement} (h0 : R.state 0 = st) (hpl : R.placements = P)
    (hP : ∀ pl ∈ P, pl.position ∈ W) : RRunJ U W st (R.state (Fin.last N)) P := by
  refine ⟨N, WindowRun.restrict hWV R, h0, rfl, hpl, ?_⟩
  intro i
  have hmem : (⟨R.pos i, R.tile i⟩ : U.Placement) ∈ P := by
    rw [← hpl, WindowRun.placements, List.mem_ofFn]
    exact ⟨i, rfl⟩
  exact hP _ hmem

/-- A renamed placement occupies its cell at the end of the run (any source
labels). -/
theorem _root_.Tile.Section4.U4.TravelTdnJ.RRunJ.occ_of' {La : Type} [DecidableEq La] {W : Set (Position 3)}
    (f : TileType 3 (GluePort La) → TileType 3 (GluePort L')) {S : System 3 La}
    {st st' : U.State} {P : List S.Placement}
    (h : RRunJ U W st st' (P.map (plMap f S U))) {pl : S.Placement} (hpl : pl ∈ P) :
    ¬ Configuration.Vacant st'.1 pl.position :=
  h.occ_mem (List.mem_map_of_mem hpl)

/-- A cell missed by the (unrenamed) placements stays vacant (any source
labels). -/
theorem _root_.Tile.Section4.U4.TravelTdnJ.RRunJ.vac_of' {La : Type} [DecidableEq La] {W : Set (Position 3)}
    (f : TileType 3 (GluePort La) → TileType 3 (GluePort L')) {S : System 3 La}
    {st st' : U.State} {P : List S.Placement}
    (h : RRunJ U W st st' (P.map (plMap f S U))) {q : Position 3}
    (hq : Configuration.Vacant st.1 q) (hmiss : ∀ pl ∈ P, q ≠ pl.position) :
    Configuration.Vacant st'.1 q := by
  refine h.vac hq ?_
  intro pl hpl
  obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpl
  exact hmiss pl0 hpl0

/-- Exception safety survives translation (any source labels; the
`TravelTdnJ.offset_xsafe` statement for a general stock). -/
theorem offset_xsafe' {La : Type} [DecidableEq La]
    (X : TileType 3 (GluePort La) → Direction 3 → Prop) {D : Driver 3 La} (v : Position 3)
    (h : ∀ s b final, ∀ m ∈ D.template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ D.carried s b final ∪ D.parent s b final) :
    ∀ s b final, ∀ m ∈ (D.offset v).template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ (D.offset v).carried s b final ∪ (D.offset v).parent s b final := by
  intro s b final m hm e hx
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  have h0 := h s b final m0 hm0 e hx
  show nbr (Position.translate v m0.1) e ∈
    (D.carried s b final).image (Position.translate v) ∪
      (D.parent s b final).image (Position.translate v)
  rw [route_nbr_translate, ← Finset.image_union]
  exact Finset.mem_image_of_mem _ h0

/-- **A checked route beside pending moves, regionally.**  The regional form
of `PendingRoute.route_pending`: if inside `V ⊇ W` the attachments are
exactly the route's first move and pending moves `P` (cells outside `W`, off
the route), the route runs as a window run in `W` placing exactly its moves,
and at its end the attachments inside `V` are exactly the exit and `P`. -/
theorem route_pendingR (index : PortIndex 3 L') (hindex : index.checkB U.tileSet = true)
    (hτ : U.temperature = 1) (W V : Set (Position 3)) (hWV : W ⊆ V)
    (P : Finset (Position 3 × TileType 3 (GluePort L')))
    (exit : PhysicalMove 3 L') (route : List (PhysicalMove 3 L')) :
    ∀ (start : U.State) (occupied : Finset (Position 3)),
      (∀ move ∈ route, move.1 ∈ W) →
      (∀ m ∈ P, m.1 ∉ W) →
      (∀ m ∈ P, m.1 ∉ (route ++ [exit]).map Prod.fst) →
      ((route ++ [exit]).map Prod.fst).Nodup →
      RouteCut U start occupied (route ++ [exit]) →
      RouteOK U index occupied (route ++ [exit]) →
      LF U V start (insert (route.headD exit) P) →
      ∃ run : WindowRun U W route.length,
        run.state 0 = start ∧
        List.ofFn (fun i : Fin route.length =>
          ({ position := run.pos i, tile := run.tile i } : U.Placement)) =
            route.map (Move.toPlacement U) ∧
        LF U V (run.state (Fin.last route.length)) (insert exit P) := by
  classical
  induction route with
  | nil =>
      intro start occupied _ _ _ _ _ _ hlf
      exact ⟨WindowRun.nil start, rfl, rfl, hlf⟩
  | cons current rest ih =>
      intro start occupied hinside hPW hPoff hnodup hcut hroute hlf
      have hcurrent : current.1 ∈ W := hinside current (by simp)
      have hPcur : ∀ m ∈ P, m.1 ≠ current.1 := by
        intro m hm h
        exact hPoff m hm (List.mem_map.mpr ⟨current, by simp, h.symm⟩)
      have enabled : U.CanAttach start current.1 current.2 := by
        rw [hlf current.1 (hWV hcurrent) current.2]
        simp
      have hunique : ∀ q ∈ W, ∀ t,
          U.CanAttach start q t ↔ (q = current.1 ∧ t = current.2) := by
        intro q hq t
        rw [hlf q (hWV hq) t]
        simp only [List.headD_cons, Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact Prod.mk.inj h
          · exact absurd hq (by simpa using hPW _ h)
        · rintro ⟨rfl, rfl⟩
          exact Or.inl rfl
      have hn : current.1 ∉ (rest ++ [exit]).map Prod.fst ∧
          ((rest ++ [exit]).map Prod.fst).Nodup := List.nodup_cons.mp hnodup
      have hcutNext := hcut.after_attach hn.1 enabled
      obtain ⟨next, remaining, hrest⟩ : ∃ next remaining,
          rest ++ [exit] = next :: remaining := by
        cases rest with
        | nil => exact ⟨exit, [], rfl⟩
        | cons next remaining => exact ⟨next, remaining ++ [exit], rfl⟩
      have hhead : rest.headD exit = next := by
        cases rest with
        | nil => exact (List.cons.inj hrest).1
        | cons move tail => exact (List.cons.inj hrest).1
      have hparts : (∃ out, LocalStepOK U index occupied ⟨current, out, next⟩) ∧
          RouteOK U index (insert current.1 occupied) (rest ++ [exit]) := by
        simpa only [List.cons_append, hrest, RouteOK] using hroute
      obtain ⟨out, hlocal⟩ := hparts.1
      have hdelta := (localNewMovesSingleton_of_localStep U index hindex
        start occupied ⟨current, out, next⟩ hlocal hcut.1
        (hcut.2 next (by simp only [List.cons_append, hrest]; simp))).newMoves_eq_singleton
      have hlf1 := LF.advance hτ hlf current enabled
      have hM : ((insert ((current :: rest).headD exit) P).filter fun m => m.1 ≠ current.1) ∪
          newMoves U start.1 current.1 current.2 = insert (rest.headD exit) P := by
        rw [hdelta, hhead]
        ext m
        simp only [List.headD_cons, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨rfl | hm, hne⟩ | rfl)
          · exact absurd rfl hne
          · exact Or.inr hm
          · exact Or.inl rfl
        · rintro (rfl | hm)
          · exact Or.inr rfl
          · exact Or.inl ⟨Or.inr hm, hPcur m hm⟩
      rw [hM] at hlf1
      obtain ⟨tail, htailStart, htailPlaces, hlf'⟩ :=
        ih (U.attachState start current.1 current.2 enabled) (insert current.1 occupied)
          (fun move hm => hinside move (List.mem_cons_of_mem _ hm)) hPW
          (by
            intro m hm hmem
            exact hPoff m hm (by
              rw [List.cons_append, List.map_cons]
              exact List.mem_cons_of_mem _ hmem))
          hn.2 hcutNext hparts.2 hlf1
      let run := WindowRun.prepend tail start current.1 current.2
        enabled hunique htailStart.symm
      refine ⟨run, rfl, ?_, ?_⟩
      · rw [List.ofFn_succ]
        simpa [run, WindowRun.prepend, Move.toPlacement] using
          congrArg (List.cons (Move.toPlacement U current)) htailPlaces
      · have hlast : run.state (Fin.last (rest.length + 1)) =
            tail.state (Fin.last rest.length) := by
          simp [run, WindowRun.prepend, ← Fin.succ_last]
        show LF U V (run.state (Fin.last (rest.length + 1))) (insert exit P)
        rw [hlast]
        exact hlf'

/-- **One placement beside pending moves, regionally** (the regional form of
`PendingRoute.step_pending`): from the frontier `insert cur P` inside `V`
(the cells of `P` outside `W`), placing `cur`, whose new moves are `O`, is a
one-step window run in `W`, after which the attachments inside `V` are
exactly `P ∪ O`. -/
theorem step_pendingR (hτ : U.temperature = 1) (W V : Set (Position 3)) (hWV : W ⊆ V)
    (P O : Finset (Position 3 × TileType 3 (GluePort L')))
    (cur : Position 3 × TileType 3 (GluePort L')) (start : U.State) (hcur : cur.1 ∈ W)
    (hPW : ∀ m ∈ P, m.1 ∉ W) (hlf : LF U V start (insert cur P))
    (hnew : newMoves U start.1 cur.1 cur.2 = O) :
    ∃ run : WindowRun U W 1,
      run.state 0 = start ∧
      List.ofFn (fun i : Fin 1 =>
        ({ position := run.pos i, tile := run.tile i } : U.Placement)) =
          [Move.toPlacement U cur] ∧
      LF U V (run.state (Fin.last 1)) (P ∪ O) := by
  classical
  have hPcur : ∀ m ∈ P, m.1 ≠ cur.1 := by
    intro m hm h
    exact hPW m hm (h ▸ hcur)
  have enabled : U.CanAttach start cur.1 cur.2 := by
    rw [hlf cur.1 (hWV hcur) cur.2]
    simp
  have hunique : ∀ q ∈ W, ∀ t, U.CanAttach start q t ↔ (q = cur.1 ∧ t = cur.2) := by
    intro q hq t
    rw [hlf q (hWV hq) t, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Prod.mk.inj h
      · exact absurd hq (by simpa using hPW _ h)
    · rintro ⟨rfl, rfl⟩
      exact Or.inl rfl
  have hlf1 := LF.advance hτ hlf cur enabled
  have hM : ((insert cur P).filter fun m => m.1 ≠ cur.1) ∪ newMoves U start.1 cur.1 cur.2 =
      P ∪ O := by
    rw [hnew]
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro (⟨rfl | hm, hne⟩ | hm)
      · exact absurd rfl hne
      · exact Or.inl hm
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl ⟨Or.inr hm, hPcur m hm⟩
      · exact Or.inr hm
  rw [hM] at hlf1
  let run := WindowRun.prepend (WindowRun.nil (W := W) (U.attachState start cur.1 cur.2 enabled))
    start cur.1 cur.2 enabled hunique rfl
  refine ⟨run, rfl, ?_, ?_⟩
  · simp [run, WindowRun.prepend, Move.toPlacement]
  · have hlast : run.state (Fin.last 1) = U.attachState start cur.1 cur.2 enabled := by
      simp [run, WindowRun.prepend, WindowRun.nil, ← Fin.succ_last]
    rw [hlast]
    exact hlf1

end General
open Tile.Checker.TreeStock
open Tile.Checker.TreeStock

end Tile.Section4.Round3.R5CheckedPieceJ

#print axioms Tile.Section4.Round3.R5CheckedPieceJ.route_pendingR
#print axioms Tile.Section4.Round3.R5CheckedPieceJ.step_pendingR
