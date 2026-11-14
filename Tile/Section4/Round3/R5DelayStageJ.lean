/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverDelayStage
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.U4.DelayStructuralGateTerminal
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency
public import Tile.Section4.U4.DelayStructuralPrefixReceivers
public import Tile.Section4.U4.DelayStructuralTailForkReceivers
public import Tile.Section4.U4.TravelTdnJ
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Section4.Round3.DelayStageForced
public import Tile.Section4.Round3.PassDriverRegionalPass

@[expose] public section


/-!
# The structural DELAY stage in a joint system (J-form)

`PassDriverDelayStage.delay_stage_forced` (`DelayStageForced.lean:1109`) forces a whole DELAY
stage in a system whose stock *is* the typed DELAY stock.  This file runs the same stage in an
arbitrary joint system `U` (for the native world `D.simulator`, `U` over `String` with the frame
map of the DELAY spelling), as **window runs** (`RRunJ`, uniqueness only inside the window `V`),
following the J-form pattern of `TravelTdnJ.tdnj_pass_regional` and `R5FanStructuralJ`:

* §1 the reference system `refDly` (typed DELAY stock, unit glues, temperature one) and the
  receiver law **`DlyCert f U X`**: off the exception faces `X`, the receivers in `U` of a renamed
  DELAY tile are the renamed reference receivers.  The map `f` is **uniform** (one map for every
  DELAY tile: the typed stock contains its own routes, so there is no per-pass stand-in to patch,
  unlike `R5TdnSeam.fnD`; cf. `R5UniformPatch.tdnLawR_fnD_false`).  Non-vacuity: `dlyCert_ref`.
* §1 **`DlyXSafe X μ`**: the exception faces are read only against blockers/parents (the X of
  `Obligations.mapTiles` / `routeOK_transportX`): a foreign tile may bond there.
* §2 the driver obligations in `U` (`passObligationsJ`, `segObligationsJ`) and a checked source
  route in `U` (`routeJ`), all by transport from the reference certificates
  (`delay_obligations`, `route_obligations`, `continuing_route_ok`, `head_route_ok`,
  `prefix_route_ok`).
* §3 the four phases of a round (`pass_phaseJ`, `prefix_phaseJ`, `seg_phaseJ`, `head_phaseJ`)
  and the next cut (`next_cutJ`), ported from `DelayStageForced` with `Run` replaced by `RRunJ`
  and the global frontier by the window frontier `Front`.
* §4 the last round **stops before the gate** (`last_phaseJ`): the stage's exit is the gate move
  `gateJ`, the only attachment in `V`.  The source `last_forced` places the gate and proves the
  frontier empty (`final_terminal`); in a world where the gate's `zp` face launches the next leg
  that terminality is false, so the gate is handed to the seam (`R5DelayTdmSeams`).
* §5 **`delay_stage_forcedJ`**: from `RoundCutJ … 0` the whole stage up to the gate is one window
  run of `U` in `V`, ending with the renamed gate the only attachment in `V`.

No `sorry`, `axiom` or `native_decide`; no `decide` (all geometry is the source lemmas').
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverDelayStage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.PassDriverDelay Tile.Section4.Round3.PassDriverDelayRoute
open Tile.Section4.Round3.PassDriverDelay
open Tile.Section4.U4 Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStageGeometry Tile.Section4.U4.DelayStructuralSegmentGeometry
open Tile.Section4.U4.DelayStructuralRouteContinuation
open Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralWord (run passStart stageRow passKey)
open Tile.Section4.U4.DelayStructuralInventory (delayFamily)
open Tile.Section4.U4.TravelTdnJ (oneTileSystem plMap RRunJ)

noncomputable section

/-! ## 1. The reference system, the receiver law and exception safety -/

/-- Every glue of strength one. -/
def unitGlue : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the DELAY stock (the first LU of the initial state). -/
def refTile : PhysicalTile 3 Label := DelayStructuralReader.readerTile .D .even initial false .lu

theorem refTile_mem : refTile ∈ delayFamily.stock := by
  apply (DelayStructuralInventory.mem_delayFamily_stock_iff refTile).mpr
  left
  apply (DelayStructuralStation.mem_stationFamily_stock_iff refTile).mpr
  refine ⟨.D, .even, initial, false, DelayStructuralReader.readerPos false .lu, ?_⟩
  simp [DelayStructuralStation.stationPiece, DelayStructuralStation.nativeStationPiece,
    DelayStructuralReader.readerPiece, refTile]

/-- **The DELAY reference system**: the typed DELAY stock (`delayFamily`), every glue of
strength one, temperature one, one-tile seed (only receivers are used). -/
def refDly : System 3 Label :=
  oneTileSystem unitGlue delayFamily.stock refTile refTile_mem

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

/-- **The DELAY receiver law in a joint system `U`**: temperature one and, off the exception
faces `X`, the receivers in `U` of a renamed DELAY tile are the renamed reference receivers. -/
structure DlyCert (f : PhysicalTile 3 Label → PhysicalTile 3 L') (U : System 3 L')
    (X : PhysicalTile 3 Label → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refDly t e).image f

/-- **Non-vacuity**: the reference system obeys the law at the identity. -/
theorem dlyCert_ref : DlyCert id refDly (fun _ _ => False) :=
  ⟨rfl, fun t e _ => by simp⟩

/-- **The exception faces are read only against blockers** (`Obligations.mapTiles`'s `X`): a
station, segment or route tile carrying an exception face has that neighbour among the piece's
carried/parent cells (zero-origin frames). -/
structure DlyXSafe (X : PhysicalTile 3 Label → Direction 3 → Prop) (μ : Mode) : Prop where
  /-- Stations. -/
  st : ∀ p s b final, ∀ m ∈ (delayDriver μ p).template s b, ∀ e, X m.2 e →
    nbr m.1 e ∈ (delayDriver μ p).carried s b final ∪ (delayDriver μ p).parent s b final
  /-- Return segments (continuing keys: the only ones the stage reads). -/
  rt : ∀ p s, DelayStructuralWest.continuing (keyOf s) = true →
    ∀ (q : (routeDriver μ p s).State) b final, ∀ m ∈ (routeDriver μ p s).template q b,
    ∀ e, X m.2 e →
      nbr m.1 e ∈ (routeDriver μ p s).carried q b final ∪ (routeDriver μ p s).parent q b final
  /-- The continuing prefix (reset prefix, fork, lower start), continuing keys. -/
  pre : ∀ p s, DelayStructuralWest.continuing (keyOf s) = true →
    ∀ m ∈ (DelayStructuralContinuingIndexed.sourceMoves μ p s).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos 31 1 0, pos 31 8 6} : Finset (Position 3))
  /-- The head, continuing keys. -/
  hd : ∀ p s, DelayStructuralWest.continuing (keyOf s) = true →
    ∀ m ∈ (DelayStructuralHeadIndexed.sourceMoves μ p s).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos (-1) 8 5} : Finset (Position 3))
  /-- The gate route (gate excluded: it is the stage's exit), final keys. -/
  z : ∀ p s, (keyOf s).final = true → ∀ m ∈ (prefixPiece μ p (keyOf s) 31 0).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos 31 1 0} : Finset (Position 3))

/-- **Non-vacuity**: no exception face, nothing to check. -/
theorem dlyXSafe_bot (μ : Mode) : DlyXSafe (fun _ _ => False) μ :=
  ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩

/-! ## 2. Obligations and routes in `U` -/

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-- Exception safety survives translation. -/
theorem offset_xsafe' {D : Driver 3 Label} (v : Position 3)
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

/-- **The obligations of a renamed, offset DELAY return-segment driver in `U`.** -/
theorem segObligationsJ (hC : DlyCert f U X) {μ : Mode} (hXs : DlyXSafe X μ) (p : Parity)
    (s : DState) (hs : DelayStructuralWest.continuing (keyOf s) = true) (v : Position 3) :
    (((routeDriver μ p s).offset v).mapTiles f).Obligations U (canonicalIndex U.tileSet) :=
  Tile.Section4.U4.TravelTdnTransport.Obligations.mapTiles
    ((route_obligations refDly refDly_tileSet refDly_pos μ p s hs).offset v)
    (canonicalIndex_checkB _) U f X (fun _ _ m _ e hx => hC.recv m.2 e hx)
    (offset_xsafe' v (hXs.rt p s hs))

/-- **The window frontier**: `m` can attach and is the only attachment inside `W`. -/
def Front (U : System 3 L') (W : Set (Position 3)) (st : U.State) (m : PhysicalMove 3 L') :
    Prop :=
  U.CanAttach st m.1 m.2 ∧ ∀ q ∈ W, ∀ t, U.CanAttach st q t ↔ (q = m.1 ∧ t = m.2)

theorem mapMove_headD' (l : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label) :
    (l.map (mapMove f)).headD (mapMove f m) = mapMove f (l.headD m) := by
  cases l <;> rfl

/-- **A checked DELAY source route runs in `U`** at offset `v`, inside any window containing
its cells: reference certificate, translation, transport by the law (`routeOK_transportX`),
`route_regional_handoff` in `U`. -/
theorem routeJ (hC : DlyCert f U X) (W : Set (Position 3))
    (route : List (PhysicalMove 3 Label)) (ex : PhysicalMove 3 Label) (occ : Finset (Position 3))
    (hok : RouteOK refDly (canonicalIndex refDly.tileSet) occ (route ++ [ex]))
    (hnodup : ((route ++ [ex]).map Prod.fst).Nodup)
    (hXr : ∀ m ∈ route, ∀ e, X m.2 e → nbr m.1 e ∈ occ)
    (v : Position 3) (st : U.State)
    (hocc : ∀ q ∈ occ, ¬ Configuration.Vacant st.1 (Position.translate v q))
    (hvac : ∀ m ∈ route ++ [ex], Configuration.Vacant st.1 (Position.translate v m.1))
    (hW : ∀ m ∈ route, Position.translate v m.1 ∈ W)
    (hfront : Front U W st (mapMove f (translateMove v ((route ++ [ex]).headD ex)))) :
    ∃ st', RRunJ U W st st'
        (((piece v route).map (Move.toPlacement refDly)).map (plMap f refDly U)) ∧
      Front U W st' (mapMove f (translateMove v ex)) := by
  have hroute := RouteOK.translate _ _ hok v
  have hmap : (route ++ [ex]).map (translateMove v) = piece v route ++ [translateMove v ex] := by
    simp [piece, List.map_append]
  rw [hmap] at hroute
  have hrouteU := Tile.Section4.U4.TravelTdnTransport.routeOK_transportX refDly
    (canonicalIndex refDly.tileSet) (canonicalIndex_checkB _) U f X _ _
    (fun m _ e hx => hC.recv m.2 e hx)
    (by
      intro m hm e hx
      rw [List.dropLast_concat, piece, List.mem_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := hm
      have h0 := hXr m0 hm0 e hx
      show nbr (Position.translate v m0.1) e ∈ _
      rw [route_nbr_translate]
      exact Finset.mem_image_of_mem _ h0)
    hroute
  rw [List.map_append, List.map_singleton] at hrouteU
  have hhead : ((piece v route).map (mapMove f)).headD (mapMove f (translateMove v ex)) =
      mapMove f (translateMove v ((route ++ [ex]).headD ex)) := by
    rw [mapMove_headD']
    cases route <;> rfl
  rw [← hhead] at hfront
  obtain ⟨R, h0, hpl, hin, hen', hfin⟩ :=
    route_regional_handoff U _ (canonicalIndex_checkB U.tileSet) hC.temp W
      (mapMove f (translateMove v ex)) ((piece v route).map (mapMove f)) st
      (occ.image (Position.translate v))
      (by
        intro m hm
        rw [piece, List.map_map, List.mem_map] at hm
        obtain ⟨e, he, rfl⟩ := hm
        exact hW e he)
      (by
        have h1 := hnodup.map (Position.translate_injective v)
        have heq : ((piece v route).map (mapMove f) ++ [mapMove f (translateMove v ex)]).map
            Prod.fst = ((route ++ [ex]).map Prod.fst).map (Position.translate v) := by
          simp [piece, List.map_map, Function.comp_def, translateMove, mapMove]
        rw [heq]; exact h1)
      (by
        constructor
        · intro q hq
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
          exact hocc q0 hq0
        · intro m hm
          rw [List.mem_append, piece, List.map_map, List.mem_map, List.mem_singleton] at hm
          rcases hm with ⟨e, he, rfl⟩ | rfl
          · exact hvac e (List.mem_append_left _ he)
          · exact hvac ex (by simp))
      hfront.2 hfront.1 hrouteU
  refine ⟨_, ⟨_, R, h0, rfl, ?_, hin⟩, hen', hfin⟩
  rw [WindowRun.placements, hpl]
  simp [piece, List.map_map, Function.comp_def, plMap, Move.toPlacement, mapMove, translateMove]

/-! ## 3. The rounds -/

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

/-- The renamed placements of the pass of generation `g`. -/
def passJ (g : ℕ) : List U.Placement := (passSched refDly μ p0 w g).map (plMap f refDly U)
/-- The renamed placements of the continuing prefix of generation `g`. -/
def preJ (g : ℕ) : List U.Placement := (preSched refDly μ p0 w g).map (plMap f refDly U)
/-- The renamed placements of the return segments of generation `g`. -/
def segJ (g : ℕ) : List U.Placement := (segSched refDly μ p0 w g).map (plMap f refDly U)
/-- The renamed placements of the head of generation `g`. -/
def hdJ (g : ℕ) : List U.Placement := (hdSched refDly μ p0 w g).map (plMap f refDly U)
/-- The renamed placements of the gate route of generation `g`, the gate itself excluded. -/
def zJ (g : ℕ) : List U.Placement :=
  ((piece (ofs 0 (17 * (g : ℤ))) (zTemplate μ (par p0 g) (passKey w g)).dropLast).map
    (Move.toPlacement refDly)).map (plMap f refDly U)

/-- The renamed placements of round `g < p_{L-1}`. -/
def roundJ (g : ℕ) : List U.Placement :=
  passJ f U μ p0 w g ++ preJ f U μ p0 w g ++ segJ f U μ p0 w g ++ hdJ f U μ p0 w g

/-- The renamed placements of rounds `g, …, g + d`, the last one ending before the gate. -/
def schedFromJ : ℕ → ℕ → List U.Placement
  | 0, g => passJ f U μ p0 w g ++ zJ f U μ p0 w g
  | d + 1, g => roundJ f U μ p0 w g ++ schedFromJ d (g + 1)

/-- **The renamed placements of the whole stage, up to the gate.** -/
def stageJ : List U.Placement := schedFromJ f U μ p0 w (lastPass w) 0

/-- The first LU of round `g`, renamed. -/
def luJ (g : ℕ) : PhysicalMove 3 L' :=
  mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
    (pos (-1) 1 1, luTile μ (par p0 g) (passStart g)))

/-- **The J-form round invariant**: the positional clauses of `RoundCut` and the window
frontier at the round's first LU. -/
structure RoundCutJ (V : Set (Position 3)) (g : ℕ) (st : U.State) : Prop where
  read : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (readGuard (rowBit w g k)))
  exitG : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (exitGuard (decide (k = 0))))
  parent : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 1 0))
  headG : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 8 4))
  vacant : ∀ g', g ≤ g' → g' ≤ lastPass w → ∀ c, RoundCell p0 w g' c →
    Configuration.Vacant st.1 c
  frontier : Front U V st (luJ f μ p0 w g)

/-- **The window contains the stage**: every cell of every round. -/
def StageIn (V : Set (Position 3)) : Prop :=
  ∀ g ≤ lastPass w, ∀ c, RoundCell p0 w g c → c ∈ V

variable {f U μ p0 w}

theorem mem_plMap {S : System 3 Label} {l : List S.Placement} {pl : U.Placement}
    (h : pl ∈ l.map (plMap f S U)) : ∃ pl0 ∈ l, pl.position = pl0.position := by
  obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp h
  exact ⟨pl0, hpl0, rfl⟩

theorem occJ {V : Set (Position 3)} {S : System 3 Label} {l : List S.Placement} {st st' : U.State}
    (h : RRunJ U V st st' (l.map (plMap f S U))) {pl : S.Placement} (hpl : pl ∈ l) :
    ¬ Configuration.Vacant st'.1 pl.position :=
  h.occ_mem (List.mem_map_of_mem hpl)

theorem vacJ {V : Set (Position 3)} {S : System 3 Label} {l : List S.Placement} {st st' : U.State}
    (h : RRunJ U V st st' (l.map (plMap f S U))) {q : Position 3}
    (hq : Configuration.Vacant st.1 q) (hmiss : ∀ pl ∈ l, q ≠ pl.position) :
    Configuration.Vacant st'.1 q :=
  h.vac hq (fun pl hpl => by
    obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpl
    exact hmiss pl0 hpl0)

theorem passJ_pos (g : ℕ) : ∀ pl ∈ passJ f U μ p0 w g, StCell p0 w g pl.position := by
  intro pl hpl
  obtain ⟨pl0, hpl0, he⟩ := mem_plMap hpl
  rw [he]; exact PassDriverDelayStage.passSched_pos g pl0 hpl0

theorem preJ_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ preJ f U μ p0 w g, PreCell w g pl.position := by
  intro pl hpl
  obtain ⟨pl0, hpl0, he⟩ := mem_plMap hpl
  rw [he]; exact PassDriverDelayStage.preSched_pos g hk pl0 hpl0

theorem segJ_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ segJ f U μ p0 w g, SegCell w g pl.position := by
  intro pl hpl
  obtain ⟨pl0, hpl0, he⟩ := mem_plMap hpl
  rw [he]; exact PassDriverDelayStage.segSched_pos g hk pl0 hpl0

theorem hdJ_pos (g : ℕ) (hk : DelayStructuralWest.continuing (passKey w g) = true) :
    ∀ pl ∈ hdJ f U μ p0 w g, HeadCell w g pl.position := by
  intro pl hpl
  obtain ⟨pl0, hpl0, he⟩ := mem_plMap hpl
  rw [he]; exact PassDriverDelayStage.hdSched_pos g hk pl0 hpl0

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

/-- **Phase 2 in `U`: the continuing prefix.** -/
theorem prefix_phaseJ (hC : DlyCert f U X) (hXs : DlyXSafe X μ) (V : Set (Position 3))
    (hV : StageIn p0 w V) (g : ℕ) (hg : g < lastPass w) (st st1 : U.State)
    (hcut : RoundCutJ f U μ p0 w V g st) (h1 : RRunJ U V st st1 (passJ f U μ p0 w g))
    (hfr1 : Front U V st1 (mapMove f (translateMove (ofs 0 (17 * (g : ℤ)))
        (pos 31 2 0, headTile μ (par p0 g) (run (passStart g) (stageRow w g)).2)))) :
    ∃ st2, RRunJ U V st1 st2 (preJ f U μ p0 w g) ∧
      Front U V st2 (mapMove f (translateMove (ofs 0 (17 * (g : ℤ)))
        (DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
          (DelayStructuralSegmentStarts.lowerZero true)))) := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  let ex := DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
    (DelayStructuralSegmentStarts.lowerZero true)
  have hsource : prefixTemplate μ (par p0 g) (passKey w g) ++ [ex] =
      DelayStructuralContinuingIndexed.sourceMoves μ (par p0 g) (passState w g) := by
    simp only [prefixTemplate,hk,↓reduceIte,DelayStructuralContinuingIndexed.sourceMoves,
      DelayStructuralContinuingIndexed.forkMove,DelayStructuralContinuingIndexed.lowerMove,
      List.append_assoc]
    rfl
  have hchk := DelayStructuralContinuingConsumer.continuing_route_ok refDly refDly_tileSet
    refDly_pos μ (par p0 g) (passState w g) hk
  have hnd := DelayStructuralContinuingIndexed.source_nodup μ (par p0 g) (passState w g) hk
  have hpre : ∀ c, PreCell w g c → ∀ pl ∈ passSched refDly μ p0 w g, c ≠ pl.position :=
    fun c hc pl hpl heq => apart_st_pre hw hL hg le_rfl
      (PassDriverDelayStage.passSched_pos g pl hpl) (heq ▸ hc)
  have hseg : ∀ c, SegCell w g c → ∀ pl ∈ passSched refDly μ p0 w g, c ≠ pl.position :=
    fun c hc pl hpl heq => apart_st_seg le_rfl
      (PassDriverDelayStage.passSched_pos g pl hpl) (heq ▸ hc)
  have hhead : (prefixTemplate μ (par p0 g) (passKey w g) ++ [ex]).headD ex =
      (pos 31 2 0, headTile μ (par p0 g) (run (passStart g) (stageRow w g)).2) := by
    rw [hsource, DelayStructuralContinuingIndexed.source_head μ (par p0 g) (passState w g)
      hlive ex, headTile_eq g hlive]
    rfl
  obtain ⟨st2, hr, hfr⟩ := routeJ hC V (prefixTemplate μ (par p0 g) (passKey w g)) ex
    {pos 31 1 0, pos 31 8 6} (by rw [hsource]; exact hchk) (by rw [hsource]; exact hnd)
    (fun m hm e hx => hXs.pre (par p0 g) (passState w g) hk m
      (by rw [← hsource, List.dropLast_concat]; exact hm) e hx)
    (ofs 0 (17 * (g : ℤ))) st1
    (by
      intro q hq
      obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.pass_places (S := refDly) (μ := μ)
        (p0 := p0) (w := w) g 0 (by omega) q
        (by
          intro p b bp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact (st_marks p b bp).1
          · exact (st_marks p b bp).2.1)
      have := occJ h1 hpl
      rw [hpos, ofs0] at this
      exact this)
    (by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have hc : PreCell w g (Position.translate (ofs 0 (17 * (g : ℤ))) m.1) := by
          refine ⟨m.1, ?_, by rw [ofs0]⟩
          rw [← prefixTemplate_fst μ (par p0 g)]
          exact List.mem_map_of_mem (f := Prod.fst) hm
        exact vacJ h1 (hcut.vacant g le_rfl hg.le _ (Or.inr (Or.inl ⟨hg, Or.inl hc⟩)))
          (hpre _ hc)
      · rw [List.mem_singleton] at hm
        subst hm
        have hc : SegCell w g (Position.translate (ofs 0 (17 * (g : ℤ))) (pos 31 8 4)) :=
          ⟨0, by omega, pos 31 8 4, by simpa using route_marks.2.2.1, by rw [ofs0]⟩
        exact vacJ h1 (hcut.vacant g le_rfl hg.le _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inl hc)⟩)))
          (hseg _ hc))
    (by
      intro m hm
      have hc : PreCell w g (Position.translate (ofs 0 (17 * (g : ℤ))) m.1) := by
        refine ⟨m.1, ?_, by rw [ofs0]⟩
        rw [← prefixTemplate_fst μ (par p0 g)]
        exact List.mem_map_of_mem (f := Prod.fst) hm
      exact hV g hg.le _ (Or.inr (Or.inl ⟨hg, Or.inl hc⟩)))
    (by rw [hhead]; exact hfr1)
  exact ⟨st2, hr, hfr⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Phase 3 in `U`: the return segments.** -/
theorem seg_phaseJ (hC : DlyCert f U X) (hXs : DlyXSafe X μ) (V : Set (Position 3))
    (hV : StageIn p0 w V) (g : ℕ) (hg : g < lastPass w) (st st1 st2 : U.State)
    (hcut : RoundCutJ f U μ p0 w V g st) (h1 : RRunJ U V st st1 (passJ f U μ p0 w g))
    (h2 : RRunJ U V st1 st2 (preJ f U μ p0 w g))
    (hfr2 : Front U V st2 (mapMove f (translateMove (ofs 0 (17 * (g : ℤ)))
        (DelayStructuralSegmentRoute.lowerMove μ (par p0 g) (passKey w g) true
          (DelayStructuralSegmentStarts.lowerZero true))))) :
    ∃ st3, RRunJ U V st2 st3 (segJ f U μ p0 w g) ∧
      Front U V st3 (mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
        (DelayStructuralSegmentIndexed.segmentExitMove μ (par p0 g) (passState w g) true))) := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  have hnf : (passKey w g).final = false := by
    cases h : (passKey w g).final
    · rfl
    · exact absurd ((passKey_final_iff hw hL g hg.le).mp h) (by omega)
  have hlen := stageRow_length w g
  obtain ⟨b, rest, hu⟩ : ∃ b rest, stageRow w g = b :: rest := by
    cases h : stageRow w g with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hrest : rest.length = w.length - 1 := by
    rw [hu] at hlen; simp only [List.length_cons] at hlen; omega
  have hmiss : ∀ c, (SegCell w g c ∨ HeadCell w g c) → Configuration.Vacant st2.1 c := by
    intro c hc
    have hv : Configuration.Vacant st.1 c := by
      apply hcut.vacant g le_rfl hg.le
      rcases hc with hc | hc
      · exact Or.inr (Or.inl ⟨hg, Or.inr (Or.inl hc)⟩)
      · exact Or.inr (Or.inl ⟨hg, Or.inr (Or.inr hc)⟩)
    refine h2.vac (h1.vac hv ?_) ?_
    · intro pl hpl heq
      rcases hc with hc | hc
      · exact apart_st_seg le_rfl (passJ_pos g pl hpl) (heq ▸ hc)
      · exact apart_st_hd le_rfl (passJ_pos g pl hpl) (heq ▸ hc)
    · intro pl hpl heq
      rcases hc with hc | hc
      · exact apart_pre_seg hw hL hg le_rfl (preJ_pos g hk pl hpl) (heq ▸ hc)
      · exact apart_pre_hd hw hL hg le_rfl (preJ_pos g hk pl hpl) (heq ▸ hc)
  have hfirst : translateMove ((segD μ p0 w g).origin rest.length) ((segD μ p0 w g).first true b) =
      translateMove (ofs 0 (17 * (g : ℤ))) (DelayStructuralSegmentRoute.lowerMove μ (par p0 g)
        (passKey w g) true (DelayStructuralSegmentStarts.lowerZero true)) := by
    rw [Driver.offset_origin, route_origin, hrest]
    exact tm_ofs (by omega) (by omega) _
  have hcutR : (((segD μ p0 w g).mapTiles f).regionalCut U V true b rest).Holds st2 := by
    apply Tile.Section4.U4.TravelTdnJ.mapTiles_regionalCut_of
    · intro t ht q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      have hlt := Driver.stations_length_lt _ _ _ t ht
      simp only [List.length_cons] at hlt
      simp only [routeDriver, DelayStructuralRouteDriver.routeDriver, Finset.mem_singleton] at hq0
      subst hq0
      rw [Driver.offset_origin, route_origin, translate_ofs_ofs]
      cases hE : t.2.2.isEmpty
      · rw [if_neg Bool.false_ne_true]
        have hne : t.2.2.length ≠ 0 := by rw [isEmpty_eq] at hE; simpa using hE
        obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.pass_places (S := refDly) (μ := μ)
          (p0 := p0) (w := w) g (w.length - t.2.2.length) (by omega) (pos 31 8 6)
          (fun p b bp => (st_marks p b bp).2.1)
        have := h2.occ (occJ h1 hpl)
        rw [hpos] at this
        convert this using 2
        funext i
        fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
      · rw [if_pos rfl]
        have h0 : t.2.2.length = 0 := by rw [isEmpty_eq] at hE; simpa using hE
        have := h2.occ (h1.occ hcut.headG)
        convert this using 2
        funext i
        fin_cases i <;> simp [Position.translate_apply, pos, h0] <;> omega
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
      simp only [routeDriver, DelayStructuralRouteDriver.routeDriver, Finset.mem_singleton] at hq0
      subst hq0
      rw [Driver.offset_origin, route_origin, hrest, translate_ofs_ofs]
      have hmem : pos 31 8 5 ∈ prefixGeom (passKey w g) := ((key_marks _ hlive).1 hnf).2
      rw [← prefixTemplate_fst μ (par p0 g)] at hmem
      obtain ⟨e, he, hee⟩ := mem_template rfl hmem
      obtain ⟨pl, hpl, hpos⟩ := mem_piece refDly (ofs 0 (17 * (g : ℤ))) he
      have := occJ h2 hpl
      rw [hpos, hee] at this
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
    · intro t ht m hm
      rw [Driver.placed] at hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have ht' : t ∈ (segD μ p0 w g).stations true (stageRow w g) := by rw [hu]; exact ht
      exact hmiss _ (Or.inl (seg_cell g hk t ht' q hq))
    · apply hmiss
      right
      exact ⟨pos (-1) 8 6, route_marks.2.2.2.2.2, rfl⟩
    · intro q hq t
      rw [hfr2.2 q hq t, hfirst, Prod.ext_iff]
  have hwrite : ∀ pl ∈ ((segD μ p0 w g).mapTiles f).passSchedule U true (b :: rest),
      pl.position ∈ V := by
    rw [Tile.Section4.U4.TravelTdnJ.passSchedule_mapTiles _ f refDly U]
    intro pl hpl
    obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpl
    have hp : pl0 ∈ segSched refDly μ p0 w g := by rw [segSched, hu]; exact hpl0
    exact hV g hg.le _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inl
      (PassDriverDelayStage.segSched_pos g hk pl0 hp))⟩))
  obtain ⟨N, R, h0, hpl, hin, hen, hfin⟩ :=
    ((segD μ p0 w g).mapTiles f).pass_forced_regional U (canonicalIndex U.tileSet)
      (segObligationsJ hC hXs (par p0 g) (passState w g) hk _)
      (canonicalIndex_checkB _) hC.temp V rest true b st2 rfl hcutR hwrite
  rw [Tile.Section4.U4.TravelTdnJ.finalExit_mapTiles] at hen hfin
  refine ⟨_, ⟨N, R, h0, rfl, ?_, hin⟩, hen, hfin⟩
  rw [hpl, Tile.Section4.U4.TravelTdnJ.passSchedule_mapTiles _ f refDly U, segJ, segSched, hu]

/-- **Phase 4 in `U`: the head**, handing off to the next generation's first LU. -/
theorem head_phaseJ (hC : DlyCert f U X) (hXs : DlyXSafe X μ) (V : Set (Position 3))
    (hV : StageIn p0 w V) (g : ℕ) (hg : g < lastPass w) (st st1 st2 st3 : U.State)
    (hcut : RoundCutJ f U μ p0 w V g st) (h1 : RRunJ U V st st1 (passJ f U μ p0 w g))
    (h2 : RRunJ U V st1 st2 (preJ f U μ p0 w g)) (h3 : RRunJ U V st2 st3 (segJ f U μ p0 w g))
    (hfr3 : Front U V st3 (mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
        (DelayStructuralSegmentIndexed.segmentExitMove μ (par p0 g) (passState w g) true)))) :
    ∃ st4, RRunJ U V st3 st4 (hdJ f U μ p0 w g) ∧
      Front U V st4 (mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
        (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g)))) := by
  have hk := key_cont hw hL g hg
  obtain ⟨st4, hr, hfr⟩ := routeJ hC V (headTemplate μ (par p0 g) (passKey w g))
    (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g)) {pos (-1) 8 5}
    (DelayStructuralHeadConsumer.head_route_ok refDly refDly_tileSet refDly_pos μ (par p0 g)
      (passState w g) hk)
    (DelayStructuralHeadIndexed.sourceMoves_nodup μ (par p0 g) (passState w g))
    (fun m hm e hx => hXs.hd (par p0 g) (passState w g) hk m
      (by
        show m ∈ (headTemplate μ (par p0 g) (passKey w g) ++
          [DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g)]).dropLast
        rw [List.dropLast_concat]; exact hm) e hx)
    (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) st3
    (by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.seg_places (S := refDly) (μ := μ)
        (p0 := p0) g hk (w.length - 1) (by omega) (pos (-1) 8 5)
        (by
          by_cases h0 : w.length - 1 = 0
          · rw [if_pos h0]; exact fork_mem.1
          · rw [if_neg h0]; exact fork_mem.2)
      have := occJ h3 hpl
      rw [hpos] at this
      exact this)
    (by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have hc : HeadCell w g (Position.translate
            (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) m.1) := by
          refine ⟨m.1, ?_, rfl⟩
          rw [← headTemplate_fst μ (par p0 g)]
          exact List.mem_map_of_mem (f := Prod.fst) hm
        refine h3.vac (h2.vac (h1.vac (hcut.vacant g le_rfl hg.le _
          (Or.inr (Or.inl ⟨hg, Or.inr (Or.inr hc)⟩))) ?_) ?_) ?_
        · intro pl hpl heq
          exact apart_st_hd le_rfl (passJ_pos g pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_pre_hd hw hL hg le_rfl (preJ_pos g hk pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_seg_hd le_rfl (segJ_pos g hk pl hpl) (heq ▸ hc)
      · rw [List.mem_singleton] at hm
        subst hm
        have hc : StCell p0 w (g + 1) (Position.translate
            (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 18 1)) := by
          refine ⟨w.length - 1, by omega, pos (-1) 1 1, (st_marks _ _ _).2.2, ?_⟩
          funext i
          fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
        refine h3.vac (h2.vac (h1.vac (hcut.vacant (g + 1) (by omega) hg _ (Or.inl hc)) ?_) ?_) ?_
        · intro pl hpl heq
          exact apart_st_st (Nat.lt_succ_self g) (passJ_pos g pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_pre_st hw hL hg (Nat.lt_succ_self g) (preJ_pos g hk pl hpl) (heq ▸ hc)
        · intro pl hpl heq
          exact apart_seg_st (Nat.lt_succ_self g) (segJ_pos g hk pl hpl) (heq ▸ hc))
    (by
      intro m hm
      have hc : HeadCell w g (Position.translate
          (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) m.1) := by
        refine ⟨m.1, ?_, rfl⟩
        rw [← headTemplate_fst μ (par p0 g)]
        exact List.mem_map_of_mem (f := Prod.fst) hm
      exact hV g hg.le _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inr hc)⟩)))
    hfr3
  exact ⟨st4, hr, hfr⟩

/-- **The next cut in `U`**: a round rebuilds the round invariant of its successor. -/
theorem next_cutJ (V : Set (Position 3)) (g : ℕ) (hg : g < lastPass w)
    (st st1 st2 st3 st4 : U.State)
    (hcut : RoundCutJ f U μ p0 w V g st) (h1 : RRunJ U V st st1 (passJ f U μ p0 w g))
    (h2 : RRunJ U V st1 st2 (preJ f U μ p0 w g)) (h3 : RRunJ U V st2 st3 (segJ f U μ p0 w g))
    (h4 : RRunJ U V st3 st4 (hdJ f U μ p0 w g))
    (hfr4 : Front U V st4 (mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
        (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g))))) :
    RoundCutJ f U μ p0 w V (g + 1) st4 := by
  have hk := key_cont hw hL g hg
  have hlive := passKey_live hw hL g hg.le
  have hnf : (passKey w g).final = false := by
    cases h : (passKey w g).final
    · rfl
    · exact absurd ((passKey_final_iff hw hL g hg.le).mp h) (by omega)
  have hsh : ∀ (a : ℤ) (q : Position 3),
      Position.translate (ofs a (17 * ((g + 1 : ℕ) : ℤ))) q =
        Position.translate (ofs a (17 * (g : ℤ))) (Position.translate (pos 0 17 0) q) := by
    intro a q
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring
  have hhead : ∀ q ∈ headGeom, ¬ Configuration.Vacant st4.1
      (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) q) := by
    intro q hq
    have hmem : q ∈ (headTemplate μ (par p0 g) (passKey w g)).map Prod.fst := by
      rw [headTemplate_fst]
      exact hq
    obtain ⟨e, he, hee⟩ := mem_template rfl hmem
    obtain ⟨pl, hpl, hpos⟩ := mem_piece refDly
      (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) he
    have := occJ h4 hpl
    rw [hpos, hee] at this
    exact this
  constructor
  · intro k hk'
    obtain ⟨t, ht, htk⟩ := stations_cover (delayDriver μ (par p0 g)) (passStart g)
      (stageRow w g) k (by rw [stageRow_length]; exact hk')
    obtain ⟨-, hb2⟩ := station_bits g t ht
    have hw1 := (stationWrites μ (par p0 g) t.1 t.2.1).1
    obtain ⟨e, he, hee⟩ := mem_template rfl hw1
    obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.station_placed (S := refDly) g t ht e he
    have := h4.occ (h3.occ (h2.occ (occJ h1 hpl)))
    rw [hpos, hee] at this
    rw [hsh, ← htk, hb2]
    exact this
  · intro k hk'
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.seg_places (S := refDly) (μ := μ) (p0 := p0)
        g hk 0 (by omega) (pos 31 18 1) (by simpa using route_marks.1)
      have := h4.occ (occJ h3 hpl)
      rw [hpos] at this
      rw [hsh]
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos, exitGuard,
        DelayStructuralPassDriver.exitGuard] <;> omega
    · obtain ⟨pl, hpl, hpos⟩ := PassDriverDelayStage.seg_places (S := refDly) (μ := μ)
        (p0 := p0) g hk k hk' (pos 31 19 0) (by rw [if_neg h0]; exact route_marks.2.1)
      have := h4.occ (occJ h3 hpl)
      rw [hpos] at this
      rw [hsh]
      convert this using 2
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos, exitGuard,
        DelayStructuralPassDriver.exitGuard, h0] <;> omega
  · have := hhead _ route_marks.2.2.2.1
    rw [hsh]
    convert this using 2
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
  · have := hhead _ route_marks.2.2.2.2.1
    rw [hsh]
    convert this using 2
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
  · intro g' hg' hg'G c hc
    have hv := hcut.vacant g' (by omega) hg'G c hc
    have hne : ∀ c', RoundCell p0 w g c' → c ≠ c' := by
      intro c' hc' heq
      subst heq
      exact round_apart hw hL (by omega : g < g') hg'G hc' hc
    refine h4.vac (h3.vac (h2.vac (h1.vac hv ?_) ?_) ?_) ?_
    · intro pl hpl; exact hne _ (Or.inl (passJ_pos g pl hpl))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inl (preJ_pos g hk pl hpl)⟩))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inl (segJ_pos g hk pl hpl))⟩))
    · intro pl hpl
      exact hne _ (Or.inr (Or.inl ⟨hg, Or.inr (Or.inr (hdJ_pos g hk pl hpl))⟩))
  · have hmv : translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
        (DelayStructuralHeadIndexed.headExit μ (par p0 g) (passState w g)) =
        translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * ((g + 1 : ℕ) : ℤ)))
          (pos (-1) 1 1, luTile μ (par p0 (g + 1)) (passStart (g + 1))) := by
      have hph := passKey_phase hw hL g hg.le
      have hns := nextStart_live _ hlive hnf
      have hps : passStart (g + 1) = startOf ((g + 1) % 32) false := by
        simp [DelayStructuralWord.passStart]
      change translateMove _ (pos (-1) 18 1, luTile μ (par p0 g).flip
        (nextState (passKey w g))) = _
      rw [par_succ, hps, hns, hph, show (g % 32 + 1) % 32 = (g + 1) % 32 by omega]
      simp only [translateMove]
      congr 1
      funext i
      fin_cases i <;> simp [Position.translate_apply, pos] <;> omega
    show Front U V st4 (mapMove f _)
    rw [← hmv]
    exact hfr4

/-- The renamed gate move of the last round: the last tile of the gate route, whose `zp` face
carries the typed gate label `.gate μ p0` (`gate_eq`). -/
def gateJ (e : PhysicalMove 3 Label) : PhysicalMove 3 L' :=
  mapMove f (translateMove (ofs 0 (17 * ((lastPass w : ℕ) : ℤ))) e)

end

end Tile.Section4.Round3.PassDriverDelayStage.J

#print axioms Tile.Section4.Round3.PassDriverDelayStage.J.routeJ