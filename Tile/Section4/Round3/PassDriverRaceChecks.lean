/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverRaceStock

@[expose] public section


/-!
# Kernel checks of the R5 centre-competition data

Definitions of the per-thread chain check (`chainCheckB`), the four side
routes, the demo seeds, and every kernel-evaluated fact about the generated
data that `PassDriverRace` consumes.  Kept apart so that the kernel runs are
done once.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverRace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Section4.Round3.PassDriverRaceGenerated

/-! ## Seeds as manifests -/

/-- The seed manifest of a list of entries. -/
def manifestOf (L : List Entry) : Manifest 3 Label :=
  L.map fun e => ⟨cellPos e.cell, inventoryTileAt e.row⟩

/-- The spanning-tree certificate of a seed (entries in discovery order). -/
def treeOf (L : List Entry) (parents : List (ParentStep 3)) : SpanningTreeCert 3 :=
  ⟨L.map fun e => cellPos e.cell, parents⟩

/-! ## The per-thread chain check

A thread is a seed (a list of entries, all inside the start cells `occ`) and
a route (its placements in order).  `chainCheckB` inspects every face of every
seed and route tile against the stock's receiver index:

* a seed face looks at a start cell, has no receiver, or looks at the first
  route cell and is received exactly by the first route tile;
* the face of route tile `k` looks at a start cell, at an earlier route cell,
  has no receiver, or looks at route cell `k + 1` and is received exactly by
  route tile `k + 1`;
* the first route tile is received by some seed face, and route tile `k + 1`
  by some face of route tile `k`.

`exposure_of_chainCheck` turns this into the exact solo exposure of the thread
at every cell outside the start cells. -/

/-- The receiver rows of a face of an entry's tile. -/
def recvOf (e : Entry) (d : Direction 3) : Array Nat :=
  receiverIndices (inventoryTileAt e.row) d

/-- One face of one tile passes: see the section comment. -/
def faceOK (occ placed : List Cell) (next : Option Entry) (e : Entry) (d : Direction 3) : Bool :=
  decide (cellNbr e.cell d ∈ occ) || decide (cellNbr e.cell d ∈ placed) ||
    decide (recvOf e d = #[]) ||
    (match next with
     | some f => decide (cellNbr e.cell d = f.cell) && decide (recvOf e d = #[f.row])
     | none => false)

/-- Some face of `e` looks at `f`'s cell and is received exactly by `f`. -/
def linkOK (e f : Entry) : Bool :=
  (directions 3).any fun d => decide (cellNbr e.cell d = f.cell) && decide (recvOf e d = #[f.row])

/-- The check of route tile `k`. -/
def stepOK (occ : List Cell) (route : List Entry) (k : ℕ) : Bool :=
  match route[k]? with
  | none => true
  | some e =>
      (directions 3).all (faceOK occ ((route.take k).map Entry.cell) route[k + 1]? e) &&
        (match route[k + 1]? with
         | some f => linkOK e f
         | none => true)

/-- **The kernel check of one thread.** -/
def chainCheckB (occ : List Cell) (seedE route : List Entry) : Bool :=
  decide ((route.map Entry.cell).Nodup) &&
    route.all (fun e => decide (e.cell ∉ occ) && decide (e.row < stockCount)) &&
    seedE.all (fun e => decide (e.cell ∈ occ)) &&
    seedE.all (fun e => (directions 3).all (faceOK occ [] route[0]? e)) &&
    (match route[0]? with
     | none => true
     | some f => seedE.any fun e => linkOK e f) &&
    (List.range route.length).all (stepOK occ route)

/-! ## The four sides -/

/-- The route of a side: its bridge, its claim, its return. -/
def route (j : Fin 4) (b : Bool) : List Entry :=
  PassDriverRaceGenerated.bridge j b ++
    PassDriverRaceGenerated.claim j b :: PassDriverRaceGenerated.ret j b

/-- The centre cell. -/
def centreCell : Cell := (0, 0, -14)

/-- The seed part of side `j` with terminal parity `b` (side `0` owns the hub). -/
def seedPart (j : Fin 4) (b : Bool) : List Entry :=
  if j = 0 then hub :: PassDriverRaceGenerated.seed j b else PassDriverRaceGenerated.seed j b

/-- The demo seed of a parity assignment, in spanning-tree order. -/
def seedList (par : Fin 4 → Bool) : List Entry :=
  hub :: (PassDriverRaceGenerated.seed 0 (par 0) ++ PassDriverRaceGenerated.seed 1 (par 1) ++
    PassDriverRaceGenerated.seed 2 (par 2) ++ PassDriverRaceGenerated.seed 3 (par 3))

/-- The cells of every demo seed. -/
def startCells : List Cell := (seedList fun _ => false).map Entry.cell

/-- Every cell a side can occupy other than the centre, and the cells it
occupies while losing. -/
def footCells (j : Fin 4) : List Cell :=
  (seedPart j false).map Entry.cell ++ (PassDriverRaceGenerated.bridge j false).map Entry.cell ++
    (PassDriverRaceGenerated.ret j false).map Entry.cell

def loserCells (j : Fin 4) : List Cell :=
  (seedPart j false).map Entry.cell ++ (PassDriverRaceGenerated.bridge j false).map Entry.cell

/-! The kernel checks of the generated data (`seed_cells` .. `route_last`, the eight
`chain_*` runs and `tree_all`, 40 GiB in one module) were removed on 2026-11-07: no
declaration on any root's path and no other module uses them (`reached-consts.tsv`: only
`centreCell` of this module is reached). See `docs/refactor/FUP-STRUCTURAL.md`. -/

/-- The winner's return launch of side `j`: its first `RET_START` tile. -/
def launch (j : Fin 4) : Entry := (PassDriverRaceGenerated.ret j false).getD 0 default

/-- The route-A entry of side `j`: the last tile of its return. -/
def handoff (j : Fin 4) : Entry := (PassDriverRaceGenerated.ret j false).getD 92 default

end Tile.Section4.Round3.PassDriverRace
