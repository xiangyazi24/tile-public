/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5Lift1RouteJ
public import Tile.Section4.Round3.R5TdnStructJ
public import Tile.Section4.Round3.R5FamNativeIntake

@[expose] public section


/-!
# The TDN keyed return route, the whole TDN pass, and the native receipt (every side)

`R5TdnStructJ` certified the structural TDN station pass and stopped at the
keyed route (role tiles in `TdnStructuralRoute`, no positions, no J-form) and
at side `0` (a same-direction law).  This file supplies both.

## Source data

The route tiles are the structural TDN route roles
(`TdnStructuralRoute.shearedRoleTile j p r`, every pass and parity) in the
source order `TdmStructuralRouteOrder.shearedRoleOrder`.  The geometry is the
serial route geometry shared with LIFT_1 (`DelayStructuralRouteGeometry`:
tail, lower paths, west chain, forks, head; the LIFT_1 local pieces
`R5Lift1RouteJ.tailPieceR` …, with the same label constructors `LR`), sheared
by the TDN `dz = -7` cut (§2, `shearMovesT`: the `-7` twin of
`LiftLft1R5Shear.shearMoves`).  No generated stock or table is read.

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Fixed blocks** (§3, §7): the five sheared blocks; the face grammar and
   the route steps are kernel-checked once (`facesOK_true`, `routeOK_true`).
2. **Reference system, induction over segments, geometry** (§8–12): the
   `R5Lift1RouteJ` engine, verbatim with the TDN blocks and context
   `(pass, parity)`: `good_routeM`, `cellsR_nodup`, `cellsR_off`,
   `routeOK_routeJ` (`RouteLaw`, `routeLaw_ref`).
3. **Source identification** (§13, §15): `roleTileL_spell` (local role tiles
   spelled are `shearedRoleTile j p r`, symbolic), `blocks_roles` (each fixed
   block is its role block; checked on the five fixed blocks),
   `routeBody_roles` (the route over `n` stations is, tile for tile,
   `shearedRoleOrder (n - 1)`).
4. **Marker and gate** (§14): head role 33 at local `(-1,25,-3)` and the last
   head role (the gate) at `(-1,18,-7)`, the last route entry.
5. **Every side** (§16): `TdnLawR`, `RouteLawR` (receiver laws on every face,
   directions turned by `σ`; `tdnLawR_ref`, `routeLawR_ref`), the framed
   station driver `DR` (`R5RotationJ.Driver.mapRot` of the structural driver;
   `DR_obligations` by `Obligations.mapRot`), the framed route (`routeOK_R`
   by `routeOK_mapTilesRX`), station/route disjointness
   (`station_route_disjoint`, four fixed station shapes), and
   **`tdn_pass_routeR`**: stations then route as one window run in `V`, ending
   with the next LU stand-in the only attachment in `V`.
6. **Pieces** (§17): `tdnPassSegR` (an `R5FamNativeOut.SegJ`), `SegJ.comp`,
   `toChain_P`, `quiet_of_exit`.
7. **Native receipt** (§18): the native frame `FrE nz e` (lane frame of `e`
   after the shift to the consumer frame) and tile maps `fn`, `fRn`;
   `key_placed`, `marker_placed`, `gate_last` (literal installed cells and
   tiles, every side); `gateLast_native`; **`nativeKeyReceipt_gate`**:
   `NativeKeyReceiptTransport` at the `TDN.12` gate cursor for all four sides,
   for chains of `NativeShape`; `nativeShape_of_pieces`: chains assembled from
   `OutChainPieces` whose TDN piece ends with `tdn12SegN` have native shape.

## Carried (named hypotheses, not proved here)

* `TdnLawR (fn e.2 p) (FrE nz e).σ U`, `RouteLawR (fRn e.2) (FrE nz e).σ U`:
  the receiver laws of the native world system on the framed TDN tiles
  (satisfiable: the reference systems obey them, `tdnLawR_ref`,
  `routeLawR_ref`; their truth for the installed platform is a face-fibre
  fact of the platform, not checked here).
* The entry of the TDN piece: the regional cut of the framed station driver,
  the head guard `(-1,8,4)` occupied, the route cells vacant; the window
  memberships `hinS`, `hinR`; the seam `s₁.post → pre` from the preceding
  passes (`TDN.(j+1) … TDN.11`, each a `tdnPassSegR` of its pass) and the other
  eight chain pieces.

No `sorry`, `axiom` or `native_decide`; `decide` only on the five fixed route
blocks, the four fixed station shapes and the five fixed role blocks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TdnRouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Section4.Round3.R5Lift1J (Pt relabel relabelMove)
open Tile.Section4.Round3.R5Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR
  lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

/-! ## 1. The TDN spelling of the route labels

The TDN keyed return has the same serial geometry and the same label
constructors as the LIFT_1 keyed return (`R5Lift1RouteJ.LR`); only the
spelling (`TdnStructuralRoute`, context pass `j` and parity `p`) and the
shear (`dz = -7`, `fam_tag = "tdn"`) differ. -/

/-- The TDN source spelling of a route label of pass `j`, parity `p`. -/
def spellT (j : Pass) (p : Bool) : LR → String
  | .resetStart => TdnStructuralCore.resetStart j p
  | .tailEdge i => TdnStructuralRoute.tailEdge j p i
  | .tailFork => TdnStructuralRoute.tailFork j p
  | .lowerStart f => TdnStructuralRoute.lowerStart j p f
  | .lowerEdge f i => TdnStructuralRoute.lowerEdge j p f i
  | .westIn => TdnStructuralRoute.westIn j p
  | .westEdge i => TdnStructuralRoute.westEdge j p i
  | .westArrive => TdnStructuralRoute.westArrive j p
  | .upperStart => TdnStructuralRoute.upperStart j p
  | .headEdge i => TdnStructuralRoute.headEdge j p i
  | .launch => TdnStructuralCore.nextLaunch j p
  | .shear l k => TdnStructuralCore.shearSpelling (spellT j p l) k
  | .missing => "<missing-crossing>"

/-! ## 2. The `dz = -7` shear on local route moves

The TDN cut is the same `y = 13` plane as LIFT_1's, but cells at `y ≥ 13` move
by `-7` in `z` (`TdnStructuralStation.outerShift`), so a crossing's bridge
chain runs downward (upward crossing) or upward (downward crossing), and the
shifted endpoint receives the bridge on `zp` (`zm`):
`TdnStructuralRoute.baseTile` / `bridgeTile` (`clearAndSet … ym zp`,
`shearBridgeTile … ym zm`, …). -/

section Shear

def shiftedT (m : MoveR) : MoveR :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then -7 else 0), m.2)

def crossesUpT (a b : MoveR) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)
def crossesDownT (a b : MoveR) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)
def crossedGlueT (a : MoveR) (up : Bool) : LR := (a.2 (if up then yp else ym)).getD .missing

/-- One of the seven `-7` bridge tiles (`TdnStructuralRoute.bridgeTile`). -/
def bridgeTileT (crossed : LR) (up : Bool) (k : Fin 7) : PhysicalTile 3 LR :=
  let incoming := if up then (if k.val = 0 then ym else zp)
                  else (if k.val = 0 then yp else zm)
  let outgoing := if up then zm else zp
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

/-- The bridge cells: at the shifted endpoint's `(x, y)`, from the previous
(placed) cell's `z` downward (upward crossing) or upward (downward crossing). -/
def bridgeMovesT (a b : MoveR) (crossed : LR) (up : Bool) : List MoveR :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then -(k.val : Int) else (k.val : Int)),
      bridgeTileT crossed up k)

def beforeBridgeT (a : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (a.1, setFaceR a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeT (b : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (b.1, setFaceR (setFaceR b.2 (if up then ym else yp) none) (if up then zp else zm)
    (some (.shear crossed 7)))

/-- The `-7` twin of `LiftLft1R5Shear.shearGo`. -/
def shearGoT (oldPrev shiftedPrev : MoveR) : List MoveR → List MoveR
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedT cur
      if crossesUpT oldPrev cur then
        let g := crossedGlueT oldPrev true
        beforeBridgeT shiftedPrev g true ::
          bridgeMovesT shiftedPrev next g true ++
          shearGoT cur (afterBridgeT next g true) rest
      else if crossesDownT oldPrev cur then
        let g := crossedGlueT oldPrev false
        beforeBridgeT shiftedPrev g false ::
          bridgeMovesT shiftedPrev next g false ++
          shearGoT cur (afterBridgeT next g false) rest
      else
        shiftedPrev :: shearGoT cur next rest

/-- The `-7` shear of a positioned serial block. -/
def shearMovesT : List MoveR → List MoveR
  | [] => []
  | first :: rest => shearGoT first (shiftedT first) rest

end Shear

/-! ## 3. The route blocks

The same five blocks as `R5Lift1RouteJ` (tail and tail fork; first and middle
lower paths; west chain and middle fork; head), each sheared by `-7`. -/

def TR : List MoveR := shearMovesT (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)])
def LoR (first : Bool) : List MoveR := shearMovesT (lowerPieceR first 31)
def WR : List MoveR := westPieceR 31 ++ [(pos (-1) 8 5, middleForkTileR)]
def HR : List MoveR := shearMovesT headPieceR

/-! ## 7. The local structure of the route blocks

Each block is annotated with its cells and receiving faces behind its
predecessor cell (tail: the last station's fork `(31,1,0)`; lower path: the
fork above it `(31,8,5)`; west chain: the lower path's end `(30,8,5)`; head:
the last middle fork `(-1,8,5)`).  `luE` is the stand-in of LIFT_2's first LU,
receiving the launch at `(-1,18,-6)`. -/

section LocalCheck

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)
open Tile.Section4.Round3.R5Lift1J (P3 dirTo P_P3)

/-- An annotated route entry: cell, local tile, receiving face. -/
structure EntR where
  c : Pt
  t : PhysicalTile 3 LR
  ind : Direction 3

/-- Annotate a local move list behind the cell `pr`. -/
def annotateR : Pt → List MoveR → List EntR
  | _, [] => []
  | pr, m :: rest => ⟨P3 m.1, m.2, dirTo (P3 m.1) pr⟩ :: annotateR (P3 m.1) rest

def eT : List EntR := annotateR (31, 1, 0) TR
def eLo (first : Bool) : List EntR := annotateR (31, 8, 5) (LoR first)
def eW : List EntR := annotateR (30, 8, 5) WR
def eH : List EntR := annotateR (-1, 8, 5) HR


/-- The stand-in for LIFT_2's first LU: its `zm` face is the launch. -/
def luTileR : PhysicalTile 3 LR := fun e => if e = zm then some .launch else none
def luE : EntR := ⟨(-1, 18, -6), luTileR, zm⟩

/-- Every entry of the route reference stock. -/
def allE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]

/-- The label an entry receives. -/
def inLabR (en : EntR) : LR := (en.t en.ind).getD .missing

def headE (L : List EntR) : EntR := L.headD luE

/-- Every face: blank, receiving, or producing the label of one of the
successors `nx` against that successor's receiving face. -/
def faceOKR (en : EntR) (nx : List EntR) (e : Direction 3) : Bool :=
  match en.t e with
  | none => true
  | some l => e == en.ind || nx.any fun n => e == n.ind.opposite && l == inLabR n

/-- The face grammar of a block whose last entry has the successors `last`. -/
def facesCk (last : List EntR) : List EntR → Bool
  | [] => true
  | [en] => (en.t en.ind).isSome && dirs.all (faceOKR en last)
  | en :: en' :: rest =>
      (en.t en.ind).isSome && dirs.all (faceOKR en [en']) && facesCk last (en' :: rest)

/-- **The face grammar of all route blocks**: the tail fork produces the
first lower path and the head; a lower path the west chain; a middle fork the
next lower path and the head; the head LIFT_2's LU. -/
def facesOK : Bool :=
  facesCk [headE (eLo true), headE eH] eT && facesCk [headE eW] (eLo true) &&
    facesCk [headE eW] (eLo false) && facesCk [headE (eLo false), headE eH] eW &&
    facesCk [luE] eH && facesCk [] [luE] &&
    decide ((allE.map inLabR).Nodup)

/-- One route step (as `R5Lift1J.stepOK`, for route entries). -/
def stepR (Bl : List Pt) (pred : Pt) (en : EntR) (out : Direction 3) (nextC : Pt)
    (lab : LR) : Bool :=
  mv en.c out == nextC && en.t out == some lab && out != en.ind &&
    dirs.all fun e => e == out || (e == en.ind && mv en.c e == pred) ||
      (e != en.ind && (en.t e).isNone) || Bl.contains (mv en.c e)

/-- The route check of a block against blockers `Bl`, ending with the step
into the entry `nx`. -/
def blockCk (Bl : List Pt) (nx : EntR) : Pt → List EntR → Bool
  | _, [] => true
  | pred, [en] => stepR Bl pred en nx.ind.opposite nx.c (inLabR nx)
  | pred, en :: en' :: rest =>
      stepR Bl pred en en'.ind.opposite en'.c (inLabR en') && blockCk Bl nx en.c (en' :: rest)

/-- Shift an entry along `x`. -/
def shE (d : ℤ) (en : EntR) : EntR := ⟨(en.c.1 + d, en.c.2.1, en.c.2.2), en.t, en.ind⟩

/-- **The route checks of the blocks**: the tail fork's upper face is blocked
by the last station's guide cell `(31,8,6)`; a continuing middle fork's upper
face by the guide cell `(-1,8,6)` of the station before, the last middle
fork's lower face by the head guard `(-1,8,4)`. -/
def routeOK : Bool :=
  blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT &&
  blockCk [] (headE eW) (31, 8, 5) (eLo true) &&
  blockCk [] (headE eW) (31, 8, 5) (eLo false) &&
  blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW &&
  blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW &&
  blockCk [] luE (-1, 8, 5) eH

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

/-- The block route checks, kernel-checked on the five fixed blocks. -/
theorem routeOK_true : routeOK = true := by decide +kernel

end LocalCheck

/-! ## 8. The route reference system and its receivers -/

section RouteRef

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs)
open Tile.Section4.Round3.R5Lift1J (tileEqB)

/-- Global route labels: the context `(j, p)` and a local label. -/
abbrev GR := Pass × Bool × LR

/-- Tag a local route label with its context. -/
def tagR (j : Pass) (p : Bool) (l : LR) : GR := (j, p, l)

def searchR (l : LR) : Option EntR := allE.find? fun en => inLabR en == l

/-- The receiver of a route label: the (tagged) entry receiving it. -/
def recvR : GR → Option (PhysicalTile 3 GR)
  | (j, p, l) => (searchR l).map fun en => relabel (tagR j p) en.t

/-- The receiving face of a route label. -/
def dirR : GR → Direction 3
  | (_, _, l) => ((searchR l).map EntR.ind).getD xp

/-- **The route reference stock**: every entry of every block in every
context `(j, p)`, and the next pass's LU stand-in. -/
def stockR : Finset (PhysicalTile 3 GR) :=
  (Finset.univ : Finset (Pass × Bool)).biUnion fun pk =>
    (allE.map fun en => relabel (tagR pk.1 pk.2) en.t).toFinset

theorem luE_mem : luE ∈ allE := by simp [allE]

theorem mem_stockR (j : Pass) (p : Bool) (en : EntR) (h : en ∈ allE) :
    relabel (tagR j p) en.t ∈ stockR :=
  Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

/-- Unit-strength glue on the route labels. -/
def refPhR : GluePhysics GR := ⟨fun _ => 1⟩

/-- **The route reference system** (one-tile seed; only its receivers are used). -/
def routeSys : System 3 GR :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem refPhR stockR
    (relabel (tagR 0 false) luE.t) (mem_stockR _ _ _ luE_mem)

theorem routeSys_tileSet : routeSys.tileSet = stockR := rfl

theorem bondR_pos_iff (a : GluePort GR) (g : GR) :
    0 < routeSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [routeSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [routeSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhR]
    · simp [routeSys, Tile.Section4.U4.TravelTdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

theorem recvR_blank (t : PhysicalTile 3 GR) (d : Direction 3) (ht : t d = none) :
    incomingTiles routeSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < routeSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

/-- The face grammar of a route entry, as a proposition. -/
def FaceR (en : EntR) (e : Direction 3) : Prop :=
  en.t e = none ∨ e = en.ind ∨ ∃ n ∈ allE, e = n.ind.opposite ∧ en.t e = some (inLabR n)

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR j p (inLabR en)) = some (relabel (tagR j p) en.t) ∧
      dirR (tagR j p (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

theorem face_specR (u : PhysicalTile 3 GR) (hu : u ∈ stockR) (e : Direction 3) (γ : GR)
    (h : u e = some γ) : (recvR γ = some u ∧ e = dirR γ) ∨ e = (dirR γ).opposite := by
  obtain ⟨⟨j, p⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hin, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he, hl⟩
    · rw [ht] at hb; exact absurd hb (by simp)
    · subst hind
      have hl : l = inLabR en := by rw [inFaceR en hin] at ht; exact (Option.some.inj ht).symm
      subst hl
      obtain ⟨h1, h2⟩ := recvR_in j p en hen
      exact Or.inl ⟨h1, h2.symm⟩
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      right
      rw [(recvR_in j p n hn).2]
      exact he

/-- **The receivers of a producing route face** are exactly the next entry. -/
theorem recvR_next (j : Pass) (p : Bool) (en n : EntR) (hn : n ∈ allE)
    (hout : en.t n.ind.opposite = some (inLabR n)) :
    incomingTiles routeSys (relabel (tagR j p) en.t) n.ind.opposite =
      {relabel (tagR j p) n.t} := by
  obtain ⟨h1, h2⟩ := recvR_in j p n hn
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, show relabel (tagR j p) en.t n.ind.opposite =
    some (tagR j p (inLabR n)) by simp [relabel, hout], bondR_pos_iff, routeSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_specR w hw _ _ hf with ⟨hr, -⟩ | h
    · rw [h1] at hr; exact (Option.some.inj hr).symm
    · rw [h2, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨mem_stockR j p n hn, ?_⟩
    rw [Direction.opposite_opposite]
    simp [relabel, inFaceR n (faces_all n hn).1]

end RouteRef

/-! ## 9. Blocks are good routes at any shift -/

section BlockGood

open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- A move of a route entry at shift `s`, its tile renamed by `M`. -/
def mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (en : EntR) : PhysicalMove 3 L' :=
  (P (en.c + s), M en.t)

/-- **A checked block is a good route at every shift** in any system whose
receivers on the route entries are the next entries. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ allE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

end BlockGood

/-! ## 10. The whole route over `n` stations -/

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Section4.Round3.R5OutBtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

/-- The shift of station/segment `i` along `x`. -/
def sh32 (i : ℤ) : Pt := (32 * i, 0, 0)

/-- Segments `m - 1, …, 0` of a route over `n` stations (segment `n - 1` is the
first), for blocks `lo` (lower paths) and `w` (west chain and middle fork). -/
def segG (lo : Bool → List EntR) (w : List EntR) (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n m : ℕ) : List (PhysicalMove 3 L') :=
  (List.range m).reverse.flatMap fun i =>
    (lo (decide (i + 1 = n)) ++ w).map (mvS M (sh32 (i : ℤ)))

/-- The guide cell `(31,8,6)` of station `i`. -/
def guideC (i : ℕ) : Pt := (32 * (i : ℤ) + 31, 8, 6)

/-- The blockers of the route: the guide cells of the stations, and the head guard. -/
def blockersR (n : ℕ) : List Pt := (List.range n).map guideC ++ [(-1, 8, 4)]

def BR (n : ℕ) : Finset (Position 3) := ((blockersR n).map P).toFinset

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem eq_head_cons {L : List EntR} (h : L ≠ []) : L = headE L :: L.tail := by
  cases L with
  | nil => exact absurd rfl h
  | cons x L => rfl

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

/-! The assembly is proved for abstract blocks (no block is evaluated here). -/

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0)) (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0)) (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])
include hLo hWc hWl hH eLo eWl nW nH nLo

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- The head path and LIFT_2's LU, for the actual blocks. -/
def headM (M : PhysicalTile 3 LR → PhysicalTile 3 L') : List (PhysicalMove 3 L') :=
  (eH ++ [luE]).map (mvS M (sh32 0))

/-- **The keyed route over `n` stations, ending with LIFT_2's LU** (source
frame: station `i` at `x = 32 i`). -/
def routeM (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ headM M)

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The keyed route is a good route** of any system with the route receivers,
behind the last station's fork, against the guide cells and the head guard. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW sW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW sW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH sH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT sT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Assemble



/-! ## 11. Geometry of the route over `n` stations -/

section Geometry

open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective)

/-- Cells of the tail block, of segment blocks, of the head and LU. -/
def cT : List Pt := eT.map EntR.c
def cS (f : Bool) : List Pt := (eLo f ++ eW).map EntR.c
def cH : List Pt := (eH ++ [luE]).map EntR.c

/-- All cells of the route over `n` stations (source frame). -/
def cellsR (n : ℕ) : List Pt :=
  cT.map (· + sh32 ((n : ℤ) - 1)) ++
    ((List.range n).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ))) ++
      cH.map (· + sh32 0))

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel
theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel
theorem geo_nH : cH.Nodup := by decide +kernel
theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel
theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel
theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

/-- Bounded facts about the five fixed blocks. -/
structure Geo : Prop where
  nT : cT.Nodup
  nS : ∀ f, (cS f).Nodup
  nH : cH.Nodup
  T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6)
  S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6)
  H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧ c ≠ (-1, 8, 4)

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

/-- The predecessor of the route: the last station's fork cell. -/
def predR (n : ℕ) : Pt := (31, 1, 0) + sh32 ((n : ℤ) - 1)

/-- **The route cells are off the blockers and the predecessor.** -/
theorem cellsR_off (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ cellsR n, c ∉ blockersR n ∧ c ≠ predR n := by
  have G := geo
  intro r hr
  have hgu : ∀ (c0 : Pt) (s : ℤ) (i : ℕ), c0 + sh32 s = guideC i → c0.1 + 32 * s = 32 * i + 31 ∧
      c0.2 = (8, 6) := by
    intro c0 s i he
    have := shift_eq c0 (31, 8, 6) s i (by rw [he]; simp [guideC, sh32]; ring)
    exact ⟨by simpa [add_comm] using this.1, this.2⟩
  simp only [blockersR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    not_or, not_exists, not_and, predR]
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y2⟩, -, hne⟩ := G.T c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      have : c = (31, 8, 6) := Prod.ext (by push_cast at h1 ⊢; omega) h2
      exact hne this
    · have := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at *; omega
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨⟨x1, x2, xl, xh, y8⟩, hne⟩ := G.S _ c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      by_cases hij : (i : ℤ) = j
      · exact hne (Prod.ext (by omega) h2)
      · have : c.1 ≤ 0 := by omega
        rw [xl this] at h2; simp at h2
    · have hs := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hx : c.1 ≤ 0 := by simp at hs; omega
      have h2 := hs.2
      rw [xl hx] at h2; simp at h2
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y8⟩, -, hne⟩ := G.H c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, -⟩ := hgu c _ i he.symm
      have : (0 : ℤ) ≤ i := by positivity
      simp at h1; omega
    · exact hne (by simpa [sh32_zero] using he)
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega

end Geometry

/-! ## 12. The checked route, its law, and its J-form -/

section RouteJ

open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective routeOK_of_good)

variable {L' : Type} [DecidableEq L']

/-- The occupied cells the route reads: the guide cells, the head guard, and
the last station's fork. -/
def occR (n : ℕ) : Finset (Position 3) := BR n ∪ {P (predR n)}

/-- **A good keyed route is a checked route** (`RouteOK` for the canonical
index), in any system with the route receivers. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

/-- **The receiver law of the keyed route in a joint system `U`**: temperature
one, and every non-receiving face of every renamed route tile (every context
`(j, p)`) has, in `U`, exactly the renamed reference receivers. -/
structure RouteLaw (F : PhysicalTile 3 GR → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the route tiles. -/
  recv : ∀ (j : Pass) (p : Bool), ∀ en ∈ allE, ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tagR j p) en.t)) e =
      (incomingTiles routeSys (relabel (tagR j p) en.t) e).image F

/-- **Non-vacuity**: the route reference system obeys its own law. -/
theorem routeLaw_ref : RouteLaw id routeSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The checked keyed route in `U`**, over any number `n ≥ 1` of stations. -/
theorem routeOK_routeJ {F : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'}
    (hR : RouteLaw F U) (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK U (canonicalIndex U.tileSet) (occR n)
      (routeM (fun t => F (relabel (tagR j p) t)) n) :=
  routeOK_route U _
    (fun en hen n' hn' hne hlab => by
      rw [hR.recv j p en hen _ hne, recvR_next j p en n' hn' hlab, Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hR.recv j p en hen e he, recvR_blank _ _ (by simp [relabel, hb]), Finset.image_empty])
    n hn

/-- The route in the reference system itself. -/
theorem routeOK_routeRef (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK routeSys (canonicalIndex routeSys.tileSet) (occR n)
      (routeM (fun t => relabel (tagR j p) t) n) :=
  routeOK_routeJ routeLaw_ref j p n hn

end RouteJ



/-! ## 13. The route blocks are the structural TDN route roles, in source order

`TdnStructuralRoute` gives the sheared keyed route as role tiles
(`shearedRoleTile j p r`) in the source order `TdmStructuralRouteOrder.shearedRoleOrder`
(each Fin-7 bridge chain inserted before the shifted endpoint role), without
positions.  `roleTileL` mirrors `shearedRoleTile` with local labels
(`roleTileL_spell`: symbolic, every pass and parity); each fixed block's tiles
are the local role tiles of the corresponding role block (a check on the five
fixed local blocks, `blocks_roles`); hence the tiles of the whole route over
`n` stations are, in order, `shearedRoleOrder (n - 1)` (`routeBody_roles`). -/

section Roles

open Tile.Section4.U4.DelayStructuralRouteGeometry (tailPoints lowerPoints headPoints)
open Tile.Section4.U4.TdmStructuralRouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles
  headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)
open Tile.Section4.U4.TdmStructuralRouteFamily (Role)
open Tile.Section4.U4.TdmStructuralRouteShear (ShearedRole Crossing)
open Tile.Section4.Round3.R5OutBtermLiftJ (dirs mem_dirs)

/-- The crossed edge label of a crossing (`TdnStructuralRoute.crossed`). -/
def crossedL : Crossing → LR
  | .lowerFirstUp => .lowerEdge true 10
  | .lowerFirstDown => .lowerEdge true 35
  | .lowerMiddleUp => .lowerEdge false 10
  | .lowerMiddleDown => .lowerEdge false 35
  | .headUp => .headEdge 11

def tailTileL (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 LR :=
  serialTileR (tailPoints 31 0 false) (31, 1, 0) .resetStart .tailEdge (some (xm, .tailFork)) i

def lowerTileL (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 LR :=
  serialTileR (lowerPoints 31 0 first) (31, 8, 5) (.lowerStart first) (.lowerEdge first)
    (some (xm, .westIn)) i

def headTileL (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 LR :=
  serialTileR (headPoints (-1) 0) (-1, 8, 5) .upperStart .headEdge (some (zp, .launch)) i

/-- Mirror of `TdnStructuralRoute.roleTile`. -/
def roleTileU : Role → PhysicalTile 3 LR
  | .tail i => tailTileL i
  | .tailFork => tailForkTileR
  | .lowerFirst i => lowerTileL true i
  | .lowerMiddle i => lowerTileL false i
  | .west i => westTileR i
  | .middleFork => middleForkTileR
  | .head i => headTileL i

def clearAndSetL (t : PhysicalTile 3 LR) (old bridge : Direction 3) (g : LR) : PhysicalTile 3 LR :=
  setFaceR (setFaceR t old none) bridge (some g)

/-- Mirror of `TdnStructuralRoute.baseTile` (the five pairs of cut endpoints edited). -/
def baseTileL : Role → PhysicalTile 3 LR
  | .lowerFirst i =>
      if i.val = 10 then setFaceR (lowerTileL true i) yp (some (.shear (crossedL .lowerFirstUp) 0))
      else if i.val = 11 then
        clearAndSetL (lowerTileL true i) ym zp (.shear (crossedL .lowerFirstUp) 7)
      else if i.val = 35 then
        setFaceR (lowerTileL true i) ym (some (.shear (crossedL .lowerFirstDown) 0))
      else if i.val = 36 then
        clearAndSetL (lowerTileL true i) yp zm (.shear (crossedL .lowerFirstDown) 7)
      else lowerTileL true i
  | .lowerMiddle i =>
      if i.val = 10 then
        setFaceR (lowerTileL false i) yp (some (.shear (crossedL .lowerMiddleUp) 0))
      else if i.val = 11 then
        clearAndSetL (lowerTileL false i) ym zp (.shear (crossedL .lowerMiddleUp) 7)
      else if i.val = 35 then
        setFaceR (lowerTileL false i) ym (some (.shear (crossedL .lowerMiddleDown) 0))
      else if i.val = 36 then
        clearAndSetL (lowerTileL false i) yp zm (.shear (crossedL .lowerMiddleDown) 7)
      else lowerTileL false i
  | .head i =>
      if i.val = 11 then setFaceR (headTileL i) yp (some (.shear (crossedL .headUp) 0))
      else if i.val = 12 then clearAndSetL (headTileL i) ym zp (.shear (crossedL .headUp) 7)
      else headTileL i
  | r => roleTileU r

def tile2R (d₁ : Direction 3) (g₁ : LR) (d₂ : Direction 3) (g₂ : LR) : PhysicalTile 3 LR :=
  fun d => if d = d₁ then some g₁ else if d = d₂ then some g₂ else none

/-- Mirror of `TdnStructuralRoute.bridgeTile`. -/
def bridgeRoleL (c : Crossing) (k : Fin 7) : PhysicalTile 3 LR :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then tile2R ym (.shear (crossedL c) 0) zm (.shear (crossedL c) 1)
      else tile2R zp (.shear (crossedL c) k.val) zm (.shear (crossedL c) (k.val + 1))
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then tile2R yp (.shear (crossedL c) 0) zp (.shear (crossedL c) 1)
      else tile2R zm (.shear (crossedL c) k.val) zp (.shear (crossedL c) (k.val + 1))

/-- **Mirror of `TdnStructuralRoute.shearedRoleTile`** with local labels. -/
def roleTileL : ShearedRole → PhysicalTile 3 LR
  | .base r => baseTileL r
  | .bridge c k => bridgeRoleL c k

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = FamilyF0TdmStructural.withFace (relabel g t) d (o.map g) := by
  funext e
  simp only [relabel, setFaceR, FamilyF0TdmStructural.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      TdmStructuralRouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [TdmStructuralRouteFamily.serialTile, serialTileR, relabel,
    Tile.Section4.U4.LiftLft1R5Route.point, Tile.Section4.U4.LiftLft1R5Route.prior,
    TdmStructuralRouteFamily.point, TdmStructuralRouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem roleTileU_spell (j : Pass) (p : Bool) (r : Role) :
    relabel (spellT j p) (roleTileU r) = TdnStructuralRoute.roleTile j p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR, TdnStructuralRoute.roleTile,
      TdnStructuralRoute.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR, TdnStructuralRoute.roleTile,
      TdnStructuralRoute.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR, TdnStructuralRoute.roleTile,
      TdnStructuralRoute.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

/-- **The local role tiles spelled are the TDN source role tiles**, every pass
and parity. -/
theorem roleTileL_spell (j : Pass) (p : Bool) (r : ShearedRole) :
    relabel (spellT j p) (roleTileL r) = TdnStructuralRoute.shearedRoleTile j p r := by
  cases r with
  | base r =>
    have hb := roleTileU_spell j p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, TdnStructuralRoute.shearedRoleTile, TdnStructuralRoute.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, TdnStructuralRoute.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdnStructuralRoute.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, TdnStructuralRoute.shearedRoleTile, TdnStructuralRoute.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, TdnStructuralRoute.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdnStructuralRoute.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, TdnStructuralRoute.shearedRoleTile, TdnStructuralRoute.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, TdnStructuralRoute.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdnStructuralRoute.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, TdnStructuralRoute.shearedRoleTile,
      TdnStructuralRoute.bridgeTile, TdnStructuralStation.shearBridgeTile,
      TdmStructuralNorth.tile2] <;>
    split_ifs <;> simp only [relabel, tile2R, TdmStructuralNorth.tile2] <;> split_ifs <;> rfl

/-! The fixed blocks are role blocks (checked on the five fixed local blocks). -/

def tileEqR (t t' : PhysicalTile 3 LR) : Bool := dirs.all fun e => t e == t' e

def tilesEqR : List (PhysicalTile 3 LR) → List (PhysicalTile 3 LR) → Bool
  | [], [] => true
  | a :: A, b :: B => tileEqR a b && tilesEqR A B
  | _, _ => false

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem tilesEqR_sound : ∀ {A B : List (PhysicalTile 3 LR)}, tilesEqR A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [tilesEqR, Bool.and_eq_true] at h
    rw [tileEqR_sound h.1, tilesEqR_sound h.2]
  | [], _ :: _, h => by simp [tilesEqR] at h
  | _ :: _, [], h => by simp [tilesEqR] at h

/-- The role blocks. -/
def rT : List ShearedRole := (tailRoles ++ ([.tailFork] : List Role)).flatMap expandRole
def rLo (first : Bool) : List ShearedRole :=
  (if first then lowerFirstRoles else lowerMiddleRoles).flatMap expandRole
def rW : List ShearedRole := (westRoles ++ ([.middleFork] : List Role)).flatMap expandRole
def rH : List ShearedRole := headRoles.flatMap expandRole

theorem blk_T : tilesEqR (eT.map EntR.t) (rT.map roleTileL) = true := by decide +kernel
theorem blk_Lt : tilesEqR ((eLo true).map EntR.t) ((rLo true).map roleTileL) = true := by
  decide +kernel
theorem blk_Lf : tilesEqR ((eLo false).map EntR.t) ((rLo false).map roleTileL) = true := by
  decide +kernel
theorem blk_W : tilesEqR (eW.map EntR.t) (rW.map roleTileL) = true := by decide +kernel
theorem blk_H : tilesEqR (eH.map EntR.t) (rH.map roleTileL) = true := by decide +kernel

/-- **The five fixed blocks are the role blocks.** -/
theorem blocks_roles : eT.map EntR.t = rT.map roleTileL ∧
    (∀ f, (eLo f).map EntR.t = (rLo f).map roleTileL) ∧
    eW.map EntR.t = rW.map roleTileL ∧ eH.map EntR.t = rH.map roleTileL :=
  ⟨tilesEqR_sound blk_T, fun f => match f with
    | true => tilesEqR_sound blk_Lt
    | false => tilesEqR_sound blk_Lf, tilesEqR_sound blk_W, tilesEqR_sound blk_H⟩

theorem flatMap_replicate_flatten {α β : Type} (f : α → List β) (l : List α) :
    ∀ n : ℕ, (List.replicate n l).flatten.flatMap f = (List.replicate n (l.flatMap f)).flatten
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append,
      flatMap_replicate_flatten f l n]

/-- **The source role order, by blocks.** -/
theorem shearedRoleOrder_blocks (n0 : ℕ) :
    shearedRoleOrder n0 = rT ++ rLo true ++ rW ++
      (List.replicate n0 (rLo false ++ rW)).flatten ++ rH := by
  simp only [shearedRoleOrder, routeRoleOrder, firstBlock, middleBlock, List.flatMap_append,
    flatMap_replicate_flatten, rT, rLo, rW, rH, if_true, Bool.false_eq_true, if_false,
    List.append_assoc]

end Roles

/-! ## 14. Marker and gate on the head block -/

section HeadCells

open Tile.Section4.Round3.R5NativeKeyParams (markerIdx)
open Tile.Section4.Round3.R5NativeKeyData (gateIdx)

def markerB : Bool :=
  eH.any fun en => en.c == (-1, 25, -3) && tileEqR en.t (roleTileL (.base (.head markerIdx)))

def gateB : Bool :=
  match eH.getLast? with
  | some en => en.c == (-1, 18, -7) && tileEqR en.t (roleTileL (.base (.head gateIdx)))
  | none => false

theorem markerB_true : markerB = true := by decide +kernel
theorem gateB_true : gateB = true := by decide +kernel

/-- **The head marker (head role 33) is an entry of the head block** at the
local cell `(-1, 25, -3)`. -/
theorem marker_ent : ∃ en ∈ eH, en.c = (-1, 25, -3) ∧
    en.t = roleTileL (.base (.head markerIdx)) := by
  obtain ⟨en, hen, h⟩ := List.any_eq_true.mp markerB_true
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨en, hen, h.1, tileEqR_sound h.2⟩

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

/-! ## 15. The whole route's tiles are `shearedRoleOrder`, in order -/

section RouteRoles

open Tile.Section4.U4.TdmStructuralRouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

/-- The route without its exit (the next pass's LU stand-in). -/
def routeBody (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ eH.map (mvS M (sh32 0)))

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

omit [DecidableEq L'] in
theorem map_snd_mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (L : List EntR) :
    (L.map (mvS M s)).map Prod.snd = (L.map EntR.t).map M := by
  simp [mvS, List.map_map, Function.comp_def]

omit [DecidableEq L'] in
theorem segG_snd (M : PhysicalTile 3 LR → PhysicalTile 3 L') :
    ∀ m n : ℕ, m ≤ n → (segG eLo eW M n m).map Prod.snd =
      ((if m = n ∧ 1 ≤ n then
          (Tile.Section4.Round3.R5TdnRouteJ.rLo true ++ rW) ++
            (List.replicate (m - 1) (rLo false ++ rW)).flatten
        else (List.replicate m (rLo false ++ rW)).flatten).map roleTileL).map M
  | 0, n, _ => by
    have h0 : ¬ (0 = n ∧ 1 ≤ n) := by omega
    rw [if_neg h0]; simp [segG]
  | m + 1, n, hm => by
    rw [segG_succ, List.map_append, segG_snd M m n (by omega)]
    obtain ⟨-, hLo, hW, -⟩ := blocks_roles
    simp only [List.map_append, map_snd_mvS, hLo, hW]
    have h2 : ¬ (m = n ∧ 1 ≤ n) := by omega
    rw [if_neg h2]
    by_cases h : m + 1 = n
    · rw [show decide (m + 1 = n) = true by simp [h], if_pos ⟨h, by omega⟩]
      simp only [Nat.add_sub_cancel, List.map_append, List.append_assoc]
    · rw [show decide (m + 1 = n) = false by simp [h], if_neg (by omega)]
      simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.append_assoc]

/-- **The tiles of the route over `n` stations, in order, are the source
roles `shearedRoleOrder (n - 1)`** (one first and `n - 1` middle segments). -/
theorem routeBody_roles (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) (hn : 1 ≤ n) :
    (routeBody M n).map Prod.snd = ((shearedRoleOrder (n - 1)).map roleTileL).map M := by
  obtain ⟨hT, -, -, hH⟩ := blocks_roles
  rw [routeBody, List.map_append, List.map_append, map_snd_mvS, map_snd_mvS, hT, hH,
    segG_snd M n n le_rfl, if_pos ⟨rfl, hn⟩, shearedRoleOrder_blocks]
  simp only [List.map_append, List.append_assoc]

end RouteRoles

/-! ## 16. The TDN pass and its keyed route in an affine frame (every side)

The native placement of edge `e` turns by the quarter turn of its side; as in
`R5OutRotated`, both the station driver and the route are carried by an
`R5FamNativeIntake.AffineFrame` `Fr` (position map `ρ`, direction map `σ`,
linear part `L`) and renamed by tile maps `f` (stations) and `fR` (route),
under receiver laws on **every** face with directions turned by `σ`
(`TdnLawR`, `RouteLawR`; `tdnLawR_ref`, `routeLawR_ref` non-vacuity).

Frame of this section (the route frame): the first (westmost) station of a
word of `n` symbols at the origin, station `i` at `x = 32 i`; the station
driver is `R5TdnStructJ.tdnDriverS id j p (vN n)`. -/

section Frame

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5TdnStructJ (GLab tag entsN tdnDriverS allShapesN
  tdnLaw_ref globSys t0Tile exitTile)
open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective)
open Tile.Section4.Round3.PassDriver (Driver)
open Tile.Section4.Round3.R5CheckedPieceJ (LF route_pendingR)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)
open Tile.Section4.U4.TravelTdnJ (RRunJ)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- The route-frame offset of the station driver of a word of `n` symbols:
its last station (suffix `0`) is station `n - 1`. -/
def vN (n : ℕ) : Position 3 := P (32 * ((n : ℤ) - 1), 0, 0)

/-- The reference station driver of pass `j`, parity `p`, in the route frame. -/
abbrev Dref (j : Pass) (p : Bool) (n : ℕ) : Driver 3 GLab := tdnDriverS id j p (vN n)

/-- **The TDN station receiver law with turned faces**, on every face of every
station tile of every context. -/
structure TdnLawR (f : PhysicalTile 3 GLab → PhysicalTile 3 L') (σ : Direction 3 → Direction 3)
    (U : System 3 L') : Prop where
  temp : U.temperature = 1
  recv : ∀ (j : Pass) (p b : Bool), ∀ en ∈ entsN p b, ∀ e,
    incomingTiles U (f (relabel (tag j p b) en.t)) (σ e) =
      (incomingTiles globSys (relabel (tag j p b) en.t) e).image f

/-- Non-vacuity of the station law. -/
theorem tdnLawR_ref : TdnLawR id id globSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The route receiver law with turned faces**, on every face of every route
entry of every context. -/
structure RouteLawR (fR : PhysicalTile 3 GR → PhysicalTile 3 L') (σ : Direction 3 → Direction 3)
    (U : System 3 L') : Prop where
  recv : ∀ (j : Pass) (p : Bool), ∀ en ∈ allE, ∀ e,
    incomingTiles U (fR (relabel (tagR j p) en.t)) (σ e) =
      (incomingTiles routeSys (relabel (tagR j p) en.t) e).image fR

/-- Non-vacuity of the route law. -/
theorem routeLawR_ref : RouteLawR id id routeSys := ⟨fun _ _ _ _ _ => by simp⟩

/-- Every route move is a renamed route entry. -/
theorem routeM_tiles (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    ∀ mv ∈ routeM M n, ∃ en ∈ allE, mv.2 = M en.t := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro mv hmv
  simp only [routeM, headM, segG, List.mem_append, List.mem_map, List.mem_flatMap] at hmv
  rcases hmv with ⟨en, hen, rfl⟩ | ⟨i, -, ⟨en, hen, rfl⟩⟩ | ⟨en, hen, rfl⟩
  · exact ⟨en, sT en hen, rfl⟩
  · refine ⟨en, ?_, rfl⟩
    rcases hen with h | h
    · cases hd : decide (i + 1 = n) <;> rw [hd] at h
      · exact sLf en h
      · exact sLt en h
    · exact sW en h
  · rcases hen with h | h
    · exact ⟨en, sH en h, rfl⟩
    · have he : en = luE := by simpa using h
      subst he; exact ⟨luE, luE_mem, rfl⟩

/-! ### Station cells versus route cells -/

/-- Every cell of the route blocks, in the frame of a station, and the segment
blocks one pitch to either side. -/
def cRoute : List Pt :=
  (eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]).map EntR.c ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 - 32, en.c.2)) ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 + 32, en.c.2))

/-- Station cells avoid the route-block cells, and each station has its guide
cell `(31,8,6)`. -/
def offN (p b : Bool) : Bool :=
  ((entsN p b).all fun en => !(cRoute.contains en.c)) && (entsN p b).any fun en => en.c == (31, 8, 6)

theorem offN_ff : offN false false = true := by decide +kernel
theorem offN_ft : offN false true = true := by decide +kernel
theorem offN_tf : offN true false = true := by decide +kernel
theorem offN_tt : offN true true = true := by decide +kernel

theorem offN_facts (p b : Bool) :
    (∀ en ∈ entsN p b, en.c ∉ cRoute) ∧ ∃ en ∈ entsN p b, en.c = (31, 8, 6) := by
  have h : offN p b = true := by
    cases p <;> cases b
    · exact offN_ff
    · exact offN_ft
    · exact offN_tf
    · exact offN_tt
  simp only [offN, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  refine ⟨fun en hen hr => ?_, h.2⟩
  have h1 := h.1 en hen
  have h2 : cRoute.contains en.c = true := List.contains_iff_mem.mpr hr
  rw [h1] at h2
  exact absurd h2 (by simp)

theorem memA {en : EntR} (h : en ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]) :
    en.c ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem memB {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 - 32, en.c.2) ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩))

theorem memC {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 + 32, en.c.2) ∈ cRoute :=
  List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩)

theorem sub_cRoute :
    (∀ c ∈ cT, c ∈ cRoute) ∧ (∀ f, ∀ c ∈ cS f, c ∈ cRoute ∧ (c.1 - 32, c.2) ∈ cRoute ∧
      (c.1 + 32, c.2) ∈ cRoute) ∧ (∀ c ∈ cH, c ∈ cRoute) := by
  refine ⟨fun c hc => ?_, fun f c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    exact memA (by simp [hen])
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    have h' : en ∈ eLo true ++ eLo false ++ eW := by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]
    exact ⟨memA (by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]), memB h', memC h'⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hen with h | h
    · exact memA (by simp [h])
    · exact memA (by simp at h; simp [h])

/-- **Station cells never meet route cells**: a cell of station `i < n` is
never a cell of the keyed route over `n` stations. -/
theorem station_route_disjoint (p b : Bool) (en : Tile.Section4.Round3.R5Lift1J.Ent)
    (hen : en ∈ entsN p b) (n i : ℕ) (hi : i < n) (r : Pt) (hr : r ∈ cellsR n) :
    en.c + sh32 (i : ℤ) ≠ r := by
  have G := geo
  obtain ⟨sT, sS, sH⟩ := sub_cRoute
  have hoff := (offN_facts p b).1 en hen
  obtain ⟨⟨x1, x2⟩, -, -⟩ := (allShapesN p b).slab en hen
  have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  intro he
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.T c hc
    have : en.c = c := Prod.ext (by omega) h2
    exact hoff (this ▸ sT c hc)
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -⟩ := G.S _ c hc
    obtain ⟨m0, mm, mp⟩ := sS _ c hc
    have hj0 : (0 : ℤ) ≤ j := by positivity
    rcases lt_trichotomy (i : ℤ) j with hij | hij | hij
    · have : en.c = (c.1 + 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mp)
    · have : en.c = c := Prod.ext (by omega) h2
      exact hoff (this ▸ m0)
    · have : en.c = (c.1 - 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mm)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.H c hc
    have : en.c = c := Prod.ext (by simp at h1; omega) h2
    exact hoff (this ▸ sH c hc)

/-! ### Stations of the reference driver, in the route frame -/

theorem pos_st (j : Pass) (p : Bool) (n k : ℕ) (hk : k < n) (c : Pt) :
    Position.translate ((Dref j p n).origin k) (Position.translate (vN n) (P c)) =
      P (c + sh32 ((n - 1 - k : ℕ) : ℤ)) := by
  rw [Tile.Section4.Round3.R5TdnStructJ.origin_eq]
  funext a
  fin_cases a <;> simp [P, sh32, vN, Position.translate] <;>
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show k ≤ n - 1 by omega)] <;> ring

/-- Every placement of the reference pass is a station entry at a station
cell of the route frame. -/
theorem sched_cells (j : Pass) (p b : Bool) (w : List Bool) (pl : globSys.Placement)
    (hpl : pl ∈ (Dref j p (w.length + 1)).passSchedule globSys () (b :: w)) :
    ∃ i, i < w.length + 1 ∧ ∃ b', ∃ en ∈ entsN p b',
      pl.position = P (en.c + sh32 (i : ℤ)) ∧ pl.tile = relabel (tag j p b') en.t := by
  obtain ⟨t, ht, q, hq, rfl⟩ :=
    ((Dref j p (w.length + 1)).mem_passSchedule globSys () (b :: w) pl).mp hpl
  have hlen := (Dref j p (w.length + 1)).stations_length_lt () (b :: w) t ht
  simp only [Dref, tdnDriverS, List.map_map, List.mem_map, Function.comp_apply] at hq
  obtain ⟨en, hen, rfl⟩ := hq
  refine ⟨w.length + 1 - 1 - t.2.2.length, by omega, t.2.1, en, hen, ?_, rfl⟩
  simp only [Move.toPlacement, translateMove]
  exact pos_st j p _ _ (by simpa using hlen) en.c

/-! ### The pass and its keyed route, one window run -/

theorem headE_eT : (headE eT).c = (31, 2, 0) := by decide

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Frame

/-! ## 17. The TDN pass as a chain piece, and pieces in sequence -/

section Piece

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5TdnStructJ (GLab t0Tile)
open Tile.Section4.Round3.R5OutBtermLiftJ (P)
open Tile.Section4.Round3.R5CheckedPieceJ (LF)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- The renamed route body of the pass, as placements, in the frame. -/
def routeSched (Fr : AffineFrame) (fR : PhysicalTile 3 GR → PhysicalTile 3 L') (j : Pass)
    (p : Bool) (n : ℕ) : List U.Placement :=
  ((routeBody (relabel (tagR j p)) n).map (mapMoveR Fr.ρ fR)).map (Move.toPlacement U)

/-- The next pass's LU stand-in, renamed, in the frame (the route's exit). -/
def routeExit (Fr : AffineFrame) (fR : PhysicalTile 3 GR → PhysicalTile 3 L') (j : Pass)
    (p : Bool) : PhysicalMove 3 L' :=
  mapMoveR Fr.ρ fR (mvS (relabel (tagR j p)) (sh32 0) luE)

end Piece

/-! ## 18. The native `TDN.12` keys, marker and gate, every side

The native frame of edge `e` at size `nz`: `laneFrame nz e` (block placement
and the quarter turn of `e.2`, `R5FamNativeIntake`) after the shift
`(0, -17, 7)` from the route frame to the receiver's consumer frame
(`PassDriverTdnKPass.consumerBase`: the gate `(-1,18,-7)` of the first station
is the consumer cell `(-1,1,0)`).  Tiles: spelled by the TDN source and put in
frame `e.2` by the catalog action (`R5NativeKeyParams.frameTile`); the
station stand-in `t0Tile` is renamed to the route's first tile (so `hseam`
holds by definition). -/

section Native

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame laneFrame)
open Tile.Section4.Round3.R5TdnStructJ (GLab tag entsN t0Tile spellG keyL key_ent key_tile_source
  globSys)
open Tile.Section4.Round3.R5OutBtermLiftJ (P P_injective)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)
open Tile.Section4.Round3.R5NativeKeyParams (lastPass keySource frameTile keyTile markerTile
  markerSource markerIdx nativeKP keyCell NativeKeyReceiptTransport)
open Tile.Section4.Round3.R5NativeKeyData (gateIdx gateSource tdnGate)
open Tile.Section4.Round3.R5ServiceSeam (recvCell)
open Tile.Section4.Round3.PassDriverTdnKPass (cAt slot consumerBase cAt_consumer)
open Tile.Section4.Round3.RetentionR5Home (place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice gateCell Payload)
open Tile.ATAM.R5Service (Edge Side Tile3)

/-- The route spelling of the global route labels. -/
def spellGR : GR → String
  | (j, p, l) => spellT j p l

/-- **The native route tile map** on side `s`. -/
def fRn (s : Side) (t : PhysicalTile 3 GR) : Tile3 String := frameTile s (relabel spellGR t)

open Classical in
/-- **The native station tile map** on side `s` for `TDN.12` at parity `p`:
the source spelling in frame `s`, except that the station's route stand-in is
the route's first tile. -/
noncomputable def fn (s : Side) (p : Bool) (t : PhysicalTile 3 GLab) : Tile3 String :=
  if t = t0Tile lastPass p then fRn s (relabel (tagR lastPass p) (headE eT).t)
  else frameTile s (relabel spellG t)

theorem fn_seam (s : Side) (p : Bool) :
    fn s p (t0Tile lastPass p) = fRn s (relabel (tagR lastPass p) (headE eT).t) := by
  simp [fn]

theorem fRn_tagR (s : Side) (j : Pass) (p : Bool) (t : PhysicalTile 3 LR) :
    fRn s (relabel (tagR j p) t) = frameTile s (relabel (spellT j p) t) := by
  simp only [fRn, Tile.Section4.Round3.R5Lift1J.relabel_relabel]
  rfl

/-- A non-last member of a list with a known last element. -/
theorem mem_nonlast {α : Type} (l : List α) (x g : α) (hx : x ∈ l) (hl : l.getLast? = some g)
    (hne : x ≠ g) : ∃ j : ℕ, j + 1 < l.length ∧ l[j]? = some x := by
  have hl0 : l ≠ [] := by rintro rfl; simp at hl
  have hg : l.getLast hl0 = g := by rw [List.getLast?_eq_some_getLast hl0] at hl; exact Option.some.inj hl
  have hsplit := List.dropLast_append_getLast hl0
  rw [hg] at hsplit
  rw [← hsplit] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem h
    refine ⟨i, ?_, ?_⟩
    · rw [List.length_dropLast] at hi; omega
    · rw [← hsplit, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hix]
  · simp at h; exact absurd h hne

end Native

#print axioms facesOK_true
#print axioms routeOK_true
#print axioms good_routeM
#print axioms cellsR_nodup
#print axioms routeOK_routeJ
#print axioms routeLaw_ref
#print axioms roleTileL_spell
#print axioms blocks_roles
#print axioms shearedRoleOrder_blocks
#print axioms marker_ent
#print axioms gate_ent
#print axioms routeBody_roles
#print axioms tdnLawR_ref
#print axioms routeLawR_ref
#print axioms station_route_disjoint
end Tile.Section4.Round3.R5TdnRouteJ
