/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module
public import Tile.Section4.Round3.R5Lift1JBase

@[expose] public section


/-!
# The typed LIFT_1 keyed-route generator (sections 1–3, 7, 8 of `R5Lift1RouteJ`)

The local route labels `LR`, the mirrored source route pieces, their `+7` shear, the sheared
blocks `TR`/`LoR`/`WR`/`HR`, their annotated entries (`eT`, `eLo`, `eW`, `eH`, `allE`), the
face grammar `facesOK`, the global route labels `GR` with receiving faces `dirR`, and the
route reference system.  Split out of `R5Lift1RouteJ` (same namespace and names, statements
verbatim) so that the FUP pass-`0` route checks can read it below the FUP checks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)
open Tile.Section4.Round3.R5Lift1J (Parity Pt SMove relabel relabelMove)

/-! ## 1. Local route labels and their spelling -/

/-- Context-free labels of the LIFT_1 keyed return route (key and parity are
the context). -/
inductive LR
  | resetStart
  | tailEdge (i : ℕ)
  | tailFork
  | lowerStart (first : Bool)
  | lowerEdge (first : Bool) (i : ℕ)
  | westIn
  | westEdge (i : ℕ)
  | westArrive
  | upperStart
  | headEdge (i : ℕ)
  | launch
  | shear (l : LR) (k : ℕ)
  | missing
  deriving DecidableEq

/-- Base spelling of the non-shear route labels in the context `(p, k)`. -/
def baseR (p : Parity) (k : RouteKey) : LR → String
  | .resetStart => Tile.Section4.U4.LiftLft1R5Route.resetStart p k
  | .tailEdge i => Tile.Section4.U4.LiftLft1R5Route.tailEdge p k i
  | .tailFork => Tile.Section4.U4.LiftLft1R5Route.tailFork p k
  | .lowerStart f => Tile.Section4.U4.LiftLft1R5Route.lowerStart p k f
  | .lowerEdge f i => Tile.Section4.U4.LiftLft1R5Route.lowerEdge p k f i
  | .westIn => Tile.Section4.U4.LiftLft1R5Route.westIn p k
  | .westEdge i => Tile.Section4.U4.LiftLft1R5Route.westEdge p k i
  | .westArrive => Tile.Section4.U4.LiftLft1R5Route.westArrive p k
  | .upperStart => Tile.Section4.U4.LiftLft1R5Route.upperStart p k
  | .headEdge i => Tile.Section4.U4.LiftLft1R5Route.headEdge p k i
  | .launch => Tile.Section4.U4.LiftLft1R5Route.nextLaunch p k
  | .shear _ _ => ""
  | .missing => ""

/-- Spelling with the source shear labels. -/
def spellWR (g : LR → String) : LR → String
  | .shear l k => Tile.Section4.U4.LiftLft1R5Shear.shearLabel (spellWR g l) k
  | .missing => "<missing-crossing>"
  | l => g l

/-- The source spelling of a route label in context `(p, k)`. -/
def spellR (p : Parity) (k : RouteKey) : LR → String := spellWR (baseR p k)

/-! ## 2. The source route pieces, mirrored with local labels -/

section Mirror

open Tile.Section4.U4.LiftLft1R5Route (point prior)
open Tile.Section4.U4.FanStructuralGuide (toward)
open Tile.Section4.U4.DelayStructuralRouteGeometry (tailPoints lowerPoints headPoints)

/-- Mirror of `LiftLft1R5Route.serialTile`. -/
def serialTileR (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) : PhysicalTile 3 LR :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (toward here (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPieceR (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) : List (Position 3 × PhysicalTile 3 LR) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTileR xs producer incoming edge finalPort i)

theorem serialPiece_eq (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) :
    Tile.Section4.U4.LiftLft1R5Route.serialPiece xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) =
      (serialPieceR xs producer incoming edge finalPort).map (relabelMove g) := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.serialPiece, serialPieceR, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Section4.U4.LiftLft1R5Route.serialTile, serialTileR, relabel]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

def tailPieceR (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (tailPoints x 0 false) (x, 1, 0) .resetStart .tailEdge (some (xm, .tailFork))

def tailForkTileR : PhysicalTile 3 LR := fun e =>
  if e = xp then some .tailFork
  else if e = zm then some (.lowerStart true)
  else if e = zp then some .upperStart
  else none

def lowerPieceR (first : Bool) (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (lowerPoints x 0 first) (x, 8, 5) (.lowerStart first) (.lowerEdge first)
    (some (xm, .westIn))

def westTileR (i : Fin 30) : PhysicalTile 3 LR := fun e =>
  let incoming := if i.val = 0 then LR.westIn else .westEdge (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then LR.westEdge i.val else .westArrive
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPieceR (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  (List.finRange 30).map fun i => (pos (x - 2 - (i.val : Int)) 8 5, westTileR i)

def middleForkTileR : PhysicalTile 3 LR := fun e =>
  if e = xp then some .westArrive
  else if e = zm then some (.lowerStart false)
  else if e = zp then some .upperStart
  else none

def headPieceR : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (headPoints (-1) 0) (-1, 8, 5) .upperStart .headEdge (some (zp, .launch))

def segmentPieceR (first : Bool) (j : ℕ) : List (Position 3 × PhysicalTile 3 LR) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPieceR first x ++ westPieceR x ++ [(pos (x - 32) 8 5, middleForkTileR)]

theorem tailPiece_eq (p : Parity) (k : RouteKey) (x : Int) :
    Tile.Section4.U4.LiftLft1R5Route.tailPiece p k x =
      (tailPieceR x).map (relabelMove (spellR p k)) := by
  rw [tailPieceR, ← serialPiece_eq]; rfl

theorem headPiece_eq (p : Parity) (k : RouteKey) :
    Tile.Section4.U4.LiftLft1R5Route.headPiece p k =
      headPieceR.map (relabelMove (spellR p k)) := by
  rw [headPieceR, ← serialPiece_eq]; rfl

theorem segmentPiece_eq (p : Parity) (k : RouteKey) (first : Bool) (j : ℕ) :
    Tile.Section4.U4.LiftLft1R5Route.segmentPiece p k first j =
      (segmentPieceR first j).map (relabelMove (spellR p k)) := by
  simp only [Tile.Section4.U4.LiftLft1R5Route.segmentPiece, segmentPieceR, List.map_append,
    Tile.Section4.U4.LiftLft1R5Route.lowerPiece, lowerPieceR, ← serialPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Section4.U4.LiftLft1R5Route.westPiece, westPieceR, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [Tile.Section4.U4.LiftLft1R5Route.westTile, westTileR, relabel]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [Tile.Section4.U4.LiftLft1R5Route.middleForkTile, middleForkTileR, relabel]
    split_ifs <;> rfl

theorem tailForkTile_eq (p : Parity) (k : RouteKey) :
    Tile.Section4.U4.LiftLft1R5Route.tailForkTile p k = relabel (spellR p k) tailForkTileR := by
  funext e
  simp only [Tile.Section4.U4.LiftLft1R5Route.tailForkTile, tailForkTileR, relabel]
  split_ifs <;> rfl

end Mirror

/-! ## 3. The +7 shear, mirrored on route labels -/

section Shear

/-- A local route move. -/
abbrev MoveR := Position 3 × PhysicalTile 3 LR

def setFaceR (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR) : PhysicalTile 3 LR :=
  fun e => if e = d then g else t e

def shiftedR (m : MoveR) : MoveR :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUpR (a b : MoveR) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)
def crossesDownR (a b : MoveR) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)
def crossedGlueR (a : MoveR) (up : Bool) : LR := (a.2 (if up then yp else ym)).getD .missing

def bridgeTileR (crossed : LR) (up : Bool) (k : Fin 7) : PhysicalTile 3 LR :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

def bridgeMovesR (a b : MoveR) (crossed : LR) (up : Bool) : List MoveR :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTileR crossed up k)

def beforeBridgeR (a : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (a.1, setFaceR a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeR (b : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (b.1, setFaceR (setFaceR b.2 (if up then ym else yp) none) (if up then zm else zp)
    (some (.shear crossed 7)))

/-- Mirror of `LiftLft1R5Shear.shearGo`. -/
def shearGoR (oldPrev shiftedPrev : MoveR) : List MoveR → List MoveR
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedR cur
      if crossesUpR oldPrev cur then
        let g := crossedGlueR oldPrev true
        beforeBridgeR shiftedPrev g true ::
          bridgeMovesR shiftedPrev next g true ++
          shearGoR cur (afterBridgeR next g true) rest
      else if crossesDownR oldPrev cur then
        let g := crossedGlueR oldPrev false
        beforeBridgeR shiftedPrev g false ::
          bridgeMovesR shiftedPrev next g false ++
          shearGoR cur (afterBridgeR next g false) rest
      else
        shiftedPrev :: shearGoR cur next rest

/-- Mirror of `LiftLft1R5Shear.shearMoves`. -/
def shearMovesR : List MoveR → List MoveR
  | [] => []
  | first :: rest => shearGoR first (shiftedR first) rest

variable (base : LR → String)

theorem crossedGlue_relabelR (a : MoveR) (up : Bool) :
    Tile.Section4.U4.LiftLft1R5Shear.crossedGlue (relabelMove (spellWR base) a) up =
      spellWR base (crossedGlueR a up) := by
  simp only [Tile.Section4.U4.LiftLft1R5Shear.crossedGlue, crossedGlueR, relabelMove, relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabelR (a : MoveR) (c : LR) (up : Bool) :
    Tile.Section4.U4.LiftLft1R5Shear.beforeBridge (relabelMove (spellWR base) a)
        (spellWR base c) up = relabelMove (spellWR base) (beforeBridgeR a c up) := by
  simp only [Tile.Section4.U4.LiftLft1R5Shear.beforeBridge, beforeBridgeR, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Section4.U4.LiftLft1R5Shear.setFace, setFaceR, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabelR (a : MoveR) (c : LR) (up : Bool) :
    Tile.Section4.U4.LiftLft1R5Shear.afterBridge (relabelMove (spellWR base) a)
        (spellWR base c) up = relabelMove (spellWR base) (afterBridgeR a c up) := by
  simp only [Tile.Section4.U4.LiftLft1R5Shear.afterBridge, afterBridgeR, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Section4.U4.LiftLft1R5Shear.setFace, setFaceR, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabelR (a b : MoveR) (c : LR) (up : Bool) :
    Tile.Section4.U4.LiftLft1R5Shear.bridgeMoves (relabelMove (spellWR base) a)
        (relabelMove (spellWR base) b) (spellWR base c) up =
      (bridgeMovesR a b c up).map (relabelMove (spellWR base)) := by
  simp only [Tile.Section4.U4.LiftLft1R5Shear.bridgeMoves, bridgeMovesR, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Section4.U4.LiftLft1R5Shear.bridgeTile, bridgeTileR, relabel]
  split_ifs <;> rfl

theorem shearGo_relabelR : ∀ (L : List MoveR) (o sp : MoveR),
    Tile.Section4.U4.LiftLft1R5Shear.shearGo (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) sp) (L.map (relabelMove (spellWR base))) =
      (shearGoR o sp L).map (relabelMove (spellWR base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Section4.U4.LiftLft1R5Shear.crossesUp (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) cur) = crossesUpR o cur := rfl
    have hdn : Tile.Section4.U4.LiftLft1R5Shear.crossesDown (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) cur) = crossesDownR o cur := rfl
    have hsh : Tile.Section4.U4.LiftLft1R5Shear.shifted (relabelMove (spellWR base) cur) =
        relabelMove (spellWR base) (shiftedR cur) := rfl
    simp only [List.map_cons, Tile.Section4.U4.LiftLft1R5Shear.shearGo, shearGoR, hup, hdn, hsh,
      crossedGlue_relabelR]
    split_ifs
    · rw [beforeBridge_relabelR, bridgeMoves_relabelR, afterBridge_relabelR,
        shearGo_relabelR rest cur]
      simp
    · rw [beforeBridge_relabelR, bridgeMoves_relabelR, afterBridge_relabelR,
        shearGo_relabelR rest cur]
      simp
    · rw [shearGo_relabelR rest cur]
      simp

/-- **The shear commutes with the route spelling.** -/
theorem shearMoves_relabelR (L : List MoveR) :
    Tile.Section4.U4.LiftLft1R5Shear.shearMoves (L.map (relabelMove (spellWR base))) =
      (shearMovesR L).map (relabelMove (spellWR base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Section4.U4.LiftLft1R5Shear.shearMoves, shearMovesR]
    exact shearGo_relabelR base rest first (shiftedR first)

end Shear

/-! ## 6 (part). The sheared route blocks with local labels -/

/-- The sheared tail block (frame of a one-station pass). -/
def TR : List MoveR := shearMovesR (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)])
/-- The sheared lower path of the segment of frame `x = 31`. -/
def LoR (first : Bool) : List MoveR := shearMovesR (lowerPieceR first 31)
/-- The west chain and middle fork of the segment of frame `x = 31` (below the cut). -/
def WR : List MoveR := westPieceR 31 ++ [(pos (-1) 8 5, middleForkTileR)]
/-- The sheared head path. -/
def HR : List MoveR := shearMovesR headPieceR
/-! ## 7. The local structure of the route blocks

Each block is annotated with its cells and receiving faces behind its
predecessor cell (tail: the last station's fork `(31,1,0)`; lower path: the
fork above it `(31,8,5)`; west chain: the lower path's end `(30,8,5)`; head:
the last middle fork `(-1,8,5)`).  `luE` is the stand-in of LIFT_2's first LU,
receiving the launch at `(-1,18,8)`. -/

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
def luE : EntR := ⟨(-1, 18, 8), luTileR, zm⟩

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

/-- Global route labels: the context `(p, k)` and a local label. -/
abbrev GR := Parity × RouteKey × LR

/-- Tag a local route label with its context. -/
def tagR (p : Parity) (k : RouteKey) (l : LR) : GR := (p, k, l)

def searchR (l : LR) : Option EntR := allE.find? fun en => inLabR en == l

/-- The receiver of a route label: the (tagged) entry receiving it. -/
def recvR : GR → Option (PhysicalTile 3 GR)
  | (p, k, l) => (searchR l).map fun en => relabel (tagR p k) en.t

/-- The receiving face of a route label. -/
def dirR : GR → Direction 3
  | (_, _, l) => ((searchR l).map EntR.ind).getD xp

/-- **The route reference stock**: every entry of every block in every
context `(p, k)`, and LIFT_2's LU stand-in. -/
def stockR : Finset (PhysicalTile 3 GR) :=
  (Finset.univ : Finset (Parity × RouteKey)).biUnion fun pk =>
    (allE.map fun en => relabel (tagR pk.1 pk.2) en.t).toFinset

theorem luE_mem : luE ∈ allE := by simp [allE]

theorem mem_stockR (p : Parity) (k : RouteKey) (en : EntR) (h : en ∈ allE) :
    relabel (tagR p k) en.t ∈ stockR :=
  Finset.mem_biUnion.mpr ⟨(p, k), Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

/-- Unit-strength glue on the route labels. -/
def refPhR : GluePhysics GR := ⟨fun _ => 1⟩

/-- **The route reference system** (one-tile seed; only its receivers are used). -/
def routeSys : System 3 GR :=
  Tile.Section4.U4.TravelTdnJ.oneTileSystem refPhR stockR
    (relabel (tagR .even .D) luE.t) (mem_stockR _ _ _ luE_mem)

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
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

theorem face_specR (u : PhysicalTile 3 GR) (hu : u ∈ stockR) (e : Direction 3) (γ : GR)
    (h : u e = some γ) : (recvR γ = some u ∧ e = dirR γ) ∨ e = (dirR γ).opposite := by
  obtain ⟨⟨p, k⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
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
      obtain ⟨h1, h2⟩ := recvR_in p k en hen
      exact Or.inl ⟨h1, h2.symm⟩
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      right
      rw [(recvR_in p k n hn).2]
      exact he

/-- **The receivers of a producing route face** are exactly the next entry. -/
theorem recvR_next (p : Parity) (k : RouteKey) (en n : EntR) (hn : n ∈ allE)
    (hout : en.t n.ind.opposite = some (inLabR n)) :
    incomingTiles routeSys (relabel (tagR p k) en.t) n.ind.opposite =
      {relabel (tagR p k) n.t} := by
  obtain ⟨h1, h2⟩ := recvR_in p k n hn
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, show relabel (tagR p k) en.t n.ind.opposite =
    some (tagR p k (inLabR n)) by simp [relabel, hout], bondR_pos_iff, routeSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_specR w hw _ _ hf with ⟨hr, -⟩ | h
    · rw [h1] at hr; exact (Option.some.inj hr).symm
    · rw [h2, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨mem_stockR p k n hn, ?_⟩
    rw [Direction.opposite_opposite]
    simp [relabel, inFaceR n (faces_all n hn).1]

end RouteRef

end Tile.Section4.Round3.R5Lift1RouteJ
