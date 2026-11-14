/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5OutLaunchBridge2
public import Tile.Section4.U4.FanStructuralMiddleForkStep
public import Tile.Section4.U4.FanStructuralSegmentSeparation
public import Tile.Section4.U4.FanStructuralDriverRoute

@[expose] public section


/-!
# The structural FAN in a joint system (J-form)

The native world installs the **structural** FAN (`R5PartialCatalog.lean:101`), but the only
joint-system FAN run so far is over the generated alphabet (`R5CheckedPieceJ.fan_pass_mainJ`),
which is what forced the alphabet map `g`.  This file ports the structural FAN pass
(`FanStructuralSourceEntryConsumer.source_fan_pass_main`) to the J-form, piece by piece, along
the leaf mechanisms of its proof: driver obligations, `RouteOK` certificates, local fork steps.

## Done (proved)

* §1 `refFanS` (structural stock, unit glues, temperature one), `FanLawS f U X` (receiver law off
  exception faces), `fanLawS_ref` (non-vacuity at the reference system).
* §2 **`fanS_stations_regionalU`**: the structural station row in `U` at any offset and row
  (`fan_obligations` → `Obligations.offset` → `Obligations.mapTiles` → `pass_forced_regional`).
* §3 **`routeS_pendingJ`**: every structural route certified by `RouteOK` in the reference system
  (all of `FanStructural*`'s `…_route`/`…_ok` theorems are stated for every system with the
  structural stock) runs in `U` beside pending moves (`routeOK_transportX`, `route_pendingR`).
* §7 **`localStepS_J`**: every structural single-output fork step (`LocalStepOK` certificate)
  runs in `U` (`localStepOK_transportX`, `localNewMovesSingleton_of_localStep`, `step_pendingR`).
* §6 `releaseJ`, `lowerWestJ` and **`stage1J`**: station row → release prefix → lower/west route in
  `U` at base `u`, from the J-form station cut and the vacancy of the release and lower/west cells,
  ending with the middle fork the only attachment in `Vg` — the first half of
  `source_entry_to_first_fork`, with all its bookkeeping re-derived in `U`
  (`offset_passSchedule`, `offset_finalExit`, `release_nodup`, `lowerOccupied_one`).
* §4 **`lu_tile_structural`**: `renderSelect side q tO = fanRenderS side (bfLauncherTile q)` — the
  launcher tile identity **without `g`** (`fanRenderS` is the installed FAN renderer on the
  structural alphabet).
* §5 the port target `FanPassJS` (`source_fan_pass_main` in J-form, with `SourceFanEntryCutJ`),
  the dispatch FAN piece over the structural alphabet `fanSegJS` (run = the target), and its final
  quiet `fanS_quiet`: the new form of `DispData`'s FAN fields is
  `(fA : PhysicalTile 3 FanStructuralCore.Label → …, lawA : FanLawS fA U XA, p, s, b, w, u,
  fanPass : FanPassJS fA U p s b w u V Vg)`, with `fanSegJS` in place of `fanSegJ`.

## Remaining to discharge `FanPassJS` (each a J-form of a reference-system lemma, same leaves)

1. the first middle fork step (`source_first_fork_step`, :204) — `localStepS_J` with
   `middleFork_next_segment_localStep` and the blockers `translated_fork_blockers_after_prefix`;
2. the middle-segment recursion (`translated_middle_segments_to_head`, `…Recursion.lean:29`, over
   `translated_middle_segment_iteration`, `…Iteration.lean:31`) — `routeS_pendingJ` with
   `middleWestRouteAt_ok` per segment, `localStepS_J` per fork, the future/guide/head/gate
   vacancy bookkeeping re-derived in `U` (pure position lemmas such as
   `translated_segment_positions_disjoint` exist and take any system);
3. `translated_final_segment_to_head` (`…FinalHeadEntry.lean:65`);
4. the head (`translated_head_pass_main` over `head_pass_main`, `FanStructuralHeadConsumer.lean:368`):
   `routeS_pendingJ` with pending gates for `headA/B/C_route`, and the three forks — two-output
   steps (head continuation and gate), the structural analogue of `R5CheckedPieceJ.fork_stepJ`;
5. the composition into `FanPassJS`, then `DispData` rebuilt on `fanSegJS`.

The X-safety facts (exception faces read only blockers) are hypotheses of each piece, as for the
generated FAN (`FanXSafe`); at `X = ⊥` (receivers agree on every face) they are vacuous.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5FanStructuralJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.TravelTdnTransport
open Tile.Section4.U4.TravelTdnJ (oneTileSystem plMap passSchedule_mapTiles
  finalExit_mapTiles mapTiles_lastStation RRunJ)
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralCanonicalInventory (canonicalFanFamily)

noncomputable section

/-! ## 1. The structural reference system and the receiver law -/

/-- Every glue of strength one. -/
def unitGlueS : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the structural FAN stock (the BF launcher). -/
def refTile : PhysicalTile 3 Label := bfLauncherTile false

theorem refTile_mem : refTile ∈ canonicalFanFamily.stock :=
  Tile.Section4.U4.Family.mem_stock.2 ⟨Sum.inr false, rfl⟩

/-- **The structural FAN reference system**: the structural FAN stock (`canonicalFanFamily`,
the family the native inventory installs spelled, `R5PartialCatalog.lean:101`), every glue of
strength one, temperature one, one-tile seed (only receivers are used). -/
def refFanS : System 3 Label :=
  oneTileSystem unitGlueS canonicalFanFamily.stock refTile refTile_mem

theorem refFanS_tileSet : refFanS.tileSet = canonicalFanFamily.stock := rfl

theorem refFanS_pos : ∀ g, 0 < refFanS.glue.strength g := fun _ => Nat.one_pos

theorem refFanS_temp : refFanS.temperature = 1 := rfl

variable {L' : Type} [DecidableEq L']

/-- **The structural FAN law in a joint system `U`**: temperature one and, off the exception
faces `X`, the receivers in `U` of a renamed structural FAN tile are the renamed structural
receivers. -/
structure FanLawS (f : PhysicalTile 3 Label → PhysicalTile 3 L') (U : System 3 L')
    (X : PhysicalTile 3 Label → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refFanS t e).image f

/-- **Non-vacuity**: the reference system obeys the law at the identity. -/
theorem fanLawS_ref : FanLawS id refFanS (fun _ _ => False) :=
  ⟨rfl, fun t e _ => by rw [Finset.image_id]; rfl⟩

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-! ## 2. The station row -/

open Tile.Section4.U4.FanStructuralDriver (fanDriver)

/-- **The obligations of the renamed, offset structural FAN driver in `U`**
(`FanStructuralDriverRoute.fan_obligations` at the reference system, `Obligations.offset`,
`Obligations.mapTiles`). -/
theorem fanS_obligationsJ (hC : FanLawS f U X) (p : Parity) (v : Position 3)
    (hX : ∀ s b final, ∀ m ∈ ((fanDriver p).offset v).template s b, ∀ e, X m.2 e →
      nbr m.1 e ∈ ((fanDriver p).offset v).carried s b final ∪
        ((fanDriver p).offset v).parent s b final) :
    (((fanDriver p).offset v).mapTiles f).Obligations U (canonicalIndex U.tileSet) :=
  Obligations.mapTiles
    ((Tile.Section4.U4.FanStructuralDriverRoute.fan_obligations refFanS refFanS_tileSet
      refFanS_pos p).offset v)
    (canonicalIndex_checkB refFanS.tileSet) U f X (fun _ _ m _ e hx => hC.recv m.2 e hx) hX

/-! ## 3. Any structural route certificate in `U` -/
open Tile.Section4.Round3.R5CheckedPieceJ (LF route_pendingR)


/-- **A structural FAN route in `U`, beside pending moves, regionally** (the structural analogue
of `R5CheckedPieceJ.checked_piece_pendingJ`): every route proved by a `RouteOK` certificate in
the structural reference system (`FanStructuralRouteOK`, `FanStructuralDriverRoute`, … — they are
stated for every `S` with the structural stock and positive glues) transports to `U`
(`routeOK_transportX`) and runs as a window run of `U` in `W` (`route_pendingR`). -/
theorem routeS_pendingJ (hC : FanLawS f U X)
    (route : List (PhysicalMove 3 Label)) (ex : PhysicalMove 3 Label)
    (occ : Finset (Position 3))
    (hok : RouteOK refFanS (canonicalIndex refFanS.tileSet) occ (route ++ [ex]))
    (hnodup : ((route ++ [ex]).map Prod.fst).Nodup)
    (hXr : ∀ m ∈ (route ++ [ex]).dropLast, ∀ e, X m.2 e → nbr m.1 e ∈ occ)
    (W V : Set (Position 3)) (hWV : W ⊆ V)
    (P : Finset (Position 3 × TileType 3 (GluePort L'))) (st : U.State)
    (hcut : RouteCut U st occ ((route ++ [ex]).map (mapMove f)))
    (hin : ∀ m ∈ route, m.1 ∈ W)
    (hPW : ∀ m ∈ P, m.1 ∉ W)
    (hPoff : ∀ m ∈ P, m.1 ∉ (route ++ [ex]).map Prod.fst)
    (hlf : LF U V st (insert (mapMove f ((route ++ [ex]).headD ex)) P)) :
    ∃ st' : U.State,
      RRunJ U W st st' ((route.map (Move.toPlacement refFanS)).map (plMap f refFanS U)) ∧
      LF U V st' (insert (mapMove f ex) P) := by
  have hokU := routeOK_transportX refFanS (canonicalIndex refFanS.tileSet)
    (canonicalIndex_checkB refFanS.tileSet) U f X (route ++ [ex]) occ
    (fun m _ e hx => hC.recv m.2 e hx) hXr hok
  rw [List.map_append, List.map_singleton] at hokU hcut
  have hhd : (route.map (mapMove f)).headD (mapMove f ex) = mapMove f ((route ++ [ex]).headD ex) := by
    cases route <;> rfl
  obtain ⟨run, h0, hpl, hlf'⟩ :=
    route_pendingR (canonicalIndex U.tileSet) (canonicalIndex_checkB U.tileSet) hC.temp W V hWV P
      (mapMove f ex) (route.map (mapMove f)) st occ
      (by
        intro m hm
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        exact hin m0 hm0)
      hPW
      (by
        intro m hm hmem
        apply hPoff m hm
        have : ((route.map (mapMove f) ++ [mapMove f ex]).map Prod.fst) =
            (route ++ [ex]).map Prod.fst := by
          simp [mapMove, List.map_map, Function.comp_def]
        rw [this] at hmem
        exact hmem)
      (by
        have : ((route.map (mapMove f) ++ [mapMove f ex]).map Prod.fst) =
            (route ++ [ex]).map Prod.fst := by
          simp [mapMove, List.map_map, Function.comp_def]
        rw [this]
        exact hnodup)
      hcut hokU (by rw [hhd]; exact hlf)
  refine ⟨_, Tile.Section4.Round3.R5CheckedPieceJ.RRunJ.of_run (fun _ h => h) run h0 ?_ ?_, hlf'⟩
  · rw [WindowRun.placements]
    rw [hpl]
    simp [Move.toPlacement, plMap, mapMove, List.map_map, Function.comp_def]
  · intro pl hpl0
    obtain ⟨pl1, hpl1, rfl⟩ := List.mem_map.mp hpl0
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl1
    exact hin m hm

/-! ## 4. The launcher tile without the alphabet map -/

section Launcher

open Tile.Section4.U4

/-- **The installed FAN renderer on the structural alphabet** (no generated-to-structural map):
`FanString.family side` is the image of the structural stock under it. -/
def fanRenderS (side : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  FrozenFrames.tile (FanString.outerFrame side) (GlueLift.liftTile (FanString.labelName side) t)

/-- **`lu_tile` at the native renderings, without `g`**: with the structural FAN the launcher
tile is `bfLauncherTile q` itself, so `R5OutLaunchBridge2.lu_tile_native`'s `hg` disappears.
Carried: OUT's LU tile faces (`(5, [1])` on `zm`, a reader-start label on `xp`, none elsewhere). -/
theorem lu_tile_structural (side : Fin 4) (q : Bool) (tO : Tile.Section4.Round3.PassDriverSelect.PTile)
    (ℓr : Tile.Section4.Round3.PassDriverSelect.Label)
    (hzm : tO Tile.Checker.TreeStock.zm = some (5, [1]))
    (hxp : tO Tile.Checker.TreeStock.xp = some ℓr)
    (hr : FamilySelectSpelling.nativeSpell? q ℓr =
      some (FanStructuralSpelling.spell (.bfReaderStart q)))
    (hnone : ∀ e, e ≠ Tile.Checker.TreeStock.zm → e ≠ Tile.Checker.TreeStock.xp → tO e = none) :
    R5NativeSelectClassifier.renderSelect side q tO = fanRenderS side (bfLauncherTile q) := by
  have hlift : GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (q, l)) tO =
      GlueLift.liftTile (FanString.labelName side) (bfLauncherTile q) := by
    funext e
    simp only [GlueLift.liftTile_apply]
    by_cases h1 : e = Tile.Checker.TreeStock.zm
    · subst h1
      rw [hzm]
      simp only [bfLauncherTile, Option.map_some]
      exact congrArg some (FanOutLauncherSpelling.labelName_launch side q).symm
    · by_cases h2 : e = Tile.Checker.TreeStock.xp
      · subst h2
        rw [hxp]
        have hne : Tile.Checker.TreeStock.xp ≠ Tile.Checker.TreeStock.zm := by decide
        simp only [bfLauncherTile, if_neg hne, if_true, Option.map_some]
        rw [R5OutLaunchBridge2.labelName_readerStart]
        simp only [FamilySelectSpelling.spell, hr, Option.getD_some]
      · rw [hnone e h1 h2]
        simp [bfLauncherTile, h1, h2]
  unfold R5NativeSelectClassifier.renderSelect fanRenderS
  rw [R5OutLaunchBridge2.frame_eq, hlift]

end Launcher

/-! ## 5. The target of the port and the dispatch data over the structural alphabet -/

section Target

open Tile.Section4.U4.FanStructuralDriver (fanDriver)
open Tile.Section4.U4.FanStructuralReleaseCut (releasePrefix)
open Tile.Section4.U4.FanStructuralLowerWestRoute (lowerWestRoute)
open Tile.Section4.U4.FanStructuralRoute (segmentPiece headPoints)
open Tile.Section4.U4.FanStructuralHeadSegments (headPositionNat headPosition)
open Tile.Section4.U4.FanStructuralHeadForkSteps (gatePosition)
open Tile.Section4.U4.FanStructuralHeadConsumer (headSchedule endGates)
open Tile.Section4.U4.FanStructuralHeadBays (bayForkIndex)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Checker.TreeStock (pos)

variable {L' : Type} [DecidableEq L']

/-- A structural move placed at base `u`, renamed by `f`. -/
def placeAt (f : PhysicalTile 3 Label → PhysicalTile 3 L') (u : Position 3)
    (m : PhysicalMove 3 Label) : Position 3 × TileType 3 (GluePort L') :=
  mapMove f (translateMove u m)

end Target

/-! ## 6. Stage 1 in `U`: station row, release prefix, lower/west route -/

section Stage1

open Tile.Section4.U4.FanStructuralDriver (fanDriver)
open Tile.Section4.U4.FanStructuralReleaseCut (releasePrefix releasePrefix_head releasePrefix_nodup)
open Tile.Section4.U4.FanStructuralReleaseLowerHandoff (lowerSecond release_lowerSecond_route)
open Tile.Section4.U4.FanStructuralReleaseTailPrefix (tailMove)
open Tile.Section4.U4.FanStructuralReleaseHandoff (tailIndex0)
open Tile.Section4.U4.FanStructuralReleasePassHandoff (finalExit_tail0)
open Tile.Section4.U4.FanStructuralLowerWestRoute (lowerWestRoute lowerWestRoute_ok)
open Tile.Section4.U4.FanStructuralLowerWestConsumer (lowerWestPrefix lowerWestPrefix_exit
  lowerWestPrefix_first)
open Tile.Section4.U4.FanStructuralLowerPolyline (lowerOccupied)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.U4.FanStructuralMiddleWestForkJoint (middleMove)
open Tile.Checker.TreeStock (pos)

variable {L' : Type} [DecidableEq L'] {f : PhysicalTile 3 Label → PhysicalTile 3 L'}
  {U : System 3 L'} {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-- A placement translated by `u`. -/
def tpl {S : System 3 Label} (u : Position 3) (pl : S.Placement) : S.Placement :=
  ⟨Position.translate u pl.position, pl.tile⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The offset driver's row is the row translated.** -/
theorem offset_passSchedule (D : Driver 3 Label) (u : Position 3) (S : System 3 Label) :
    ∀ (s : D.State) (w : List Bool),
      (D.offset u).passSchedule S s w = (D.passSchedule S s w).map (tpl u)
  | _, [] => rfl
  | s, b :: w => by
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append]
      congr 1
      · show ((D.offset u).placed s b w.length).map (Move.toPlacement S) =
          ((D.placed s b w.length).map (Move.toPlacement S)).map (tpl u)
        rw [Driver.offset_placed, List.map_map, List.map_map]
        rfl
      · exact offset_passSchedule D u S (D.step s b) w

theorem nodup_map_translate (u : Position 3) (l : List (PhysicalMove 3 Label))
    (h : (l.map Prod.fst).Nodup) : ((l.map (translateMove u)).map Prod.fst).Nodup := by
  rw [List.map_map]
  have : (Prod.fst ∘ translateMove u) = (Position.translate u) ∘ (Prod.fst : PhysicalMove 3 Label → _) := rfl
  rw [this, ← List.map_map]
  exact h.map (fun a b hab => by
    funext i
    have := congrFun hab i
    simp only [Position.translate_apply] at this
    linarith)

end Stage1

/-! ### Stage 1 composed -/

section Stage1C

open Tile.Section4.U4.FanStructuralDriver (fanDriver)
open Tile.Section4.U4.FanStructuralReleaseCut (releasePrefix resetParent_mem_passSchedule)
open Tile.Section4.U4.FanStructuralReleaseGuideBlocker (guideBlocker_mem_passSchedule)
open Tile.Section4.U4.FanStructuralReleaseLowerHandoff (lowerSecond)
open Tile.Section4.U4.FanStructuralReleaseTailPrefix (tailMove)
open Tile.Section4.U4.FanStructuralReleaseHandoff (tailIndex0)
open Tile.Section4.U4.FanStructuralReleasePassHandoff (finalExit_tail0)
open Tile.Section4.U4.FanStructuralLowerWestRoute (lowerWestRoute)
open Tile.Section4.U4.FanStructuralLowerWestConsumer (lowerWestPrefix lowerWestPrefix_exit)
open Tile.Section4.U4.FanStructuralLowerPolyline (lowerOccupied lowerPositionNat lowerPosition
  lowerPoints_eq_segments)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.U4.FanStructuralMiddleWestForkJoint (middleMove)
open Tile.Checker.TreeStock (pos)

variable {L' : Type} [DecidableEq L'] {f : PhysicalTile 3 Label → PhysicalTile 3 L'}
  {U : System 3 L'} {X : PhysicalTile 3 Label → Direction 3 → Prop}

theorem translate_inj (u : Position 3) {a b : Position 3}
    (h : Position.translate u a = Position.translate u b) : a = b := by
  funext i
  have := congrFun h i
  simp only [Position.translate_apply] at this
  linarith

end Stage1C

/-! ## 7. Any structural local fork step in `U` -/

section LocalStep
open Tile.Section4.Round3.R5CheckedPieceJ (LF step_pendingR)


variable {L' : Type} [DecidableEq L'] {f : PhysicalTile 3 Label → PhysicalTile 3 L'}
  {U : System 3 L'} {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-- **A structural single-output step in `U`** (the J-form of the pattern
`*_localStep` + `localNewMovesSingleton_of_localStep` + `PendingRoute.step_pending` used by every
structural middle fork step, e.g. `FanStructuralTranslatedForkHandoff.translated_continuing_fork_step`):
a `LocalStepOK` certificate of the reference system for the row `cur → next` transports to `U`
(`localStepOK_transportX`); with its blockers occupied and `next` vacant, placing `cur` is a one-step
window run after which `next` is the only attachment inside `V`. -/
theorem localStepS_J (hC : FanLawS f U X) (cur next : PhysicalMove 3 Label) (out : Direction 3)
    (occ : Finset (Position 3))
    (hok : LocalStepOK refFanS (canonicalIndex refFanS.tileSet) occ ⟨cur, out, next⟩)
    (hXc : ∀ e, X cur.2 e → nbr cur.1 e ∈ occ)
    (W V : Set (Position 3)) (hWV : W ⊆ V) (st : U.State) (hW : cur.1 ∈ W)
    (hocc : ∀ q ∈ occ, ¬ Configuration.Vacant st.1 q)
    (hnext : Configuration.Vacant st.1 next.1)
    (hlf : LF U V st {mapMove f cur}) :
    ∃ st' : U.State,
      RRunJ U W st st' [Move.toPlacement U (mapMove f cur)] ∧ LF U V st' {mapMove f next} := by
  have hU := localStepOK_transportX refFanS (canonicalIndex refFanS.tileSet)
    (canonicalIndex_checkB refFanS.tileSet) U f X occ ⟨cur, out, next⟩
    (fun e hx => hC.recv cur.2 e hx) hXc hok
  have hd := localNewMovesSingleton_of_localStep U (canonicalIndex U.tileSet)
    (canonicalIndex_checkB U.tileSet) st occ ⟨mapMove f cur, out, mapMove f next⟩ hU hocc hnext
  obtain ⟨run, h0, hpl, hlf'⟩ := step_pendingR hC.temp W V hWV ∅ {mapMove f next} (mapMove f cur) st
    hW (by simp) (by simpa using hlf) hd.newMoves_eq_singleton
  refine ⟨_, Tile.Section4.Round3.R5CheckedPieceJ.RRunJ.of_run (fun _ h => h) run h0 hpl ?_,
    by simpa using hlf'⟩
  intro pl hpl0
  rw [List.mem_singleton] at hpl0
  subst hpl0
  exact hW

end LocalStep

end

end Tile.Section4.Round3.R5FanStructuralJ

#print axioms Tile.Section4.Round3.R5FanStructuralJ.fanLawS_ref
#print axioms Tile.Section4.Round3.R5FanStructuralJ.fanS_obligationsJ
#print axioms Tile.Section4.Round3.R5FanStructuralJ.routeS_pendingJ
#print axioms Tile.Section4.Round3.R5FanStructuralJ.lu_tile_structural
#print axioms Tile.Section4.Round3.R5FanStructuralJ.offset_passSchedule
#print axioms Tile.Section4.Round3.R5FanStructuralJ.localStepS_J
